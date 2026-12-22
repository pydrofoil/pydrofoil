""" A small RPython JSON parser, used to read the configuration files of Sail
models. The classes that represent the values come from Pycket
(https://github.com/pycket/pycket, pycket/pycket_json.py), which is
Copyright (c) 2013 Sam Tobin-Hochstadt, Jeremy Siek, Carl Friedrich Bolz
and distributed under the MIT license.

Differences to standard JSON, both because of how Sail uses it:
- // and /* */ comments are allowed
- an object can't contain the same key twice, that's most likely a mistake
"""

from rpython.rlib import rfloat
from rpython.rlib.rarithmetic import r_uint
from rpython.rlib.rbigint import rbigint
from rpython.rlib.rstring import StringBuilder
from rpython.rlib.rutf8 import unichr_as_utf8


class JsonError(Exception):
    def __init__(self, msg, line=-1, column=-1):
        self.msg = msg
        self.line = line # both start at 1
        self.column = column

    def __str__(self):
        return self.tostring()

    def tostring(self):
        if self.line == -1:
            return self.msg
        return "line %d, column %d: %s" % (self.line, self.column, self.msg)


class JsonBase(object):
    """ Abstract base class of all JSON values. The value_* methods raise a
    JsonError if the value has a different type. """
    _attrs_ = []

    typename = "value"

    is_string = is_int = is_float = is_bool = is_object = is_array = is_null = False

    def tostring(self):
        raise NotImplementedError("abstract base class")

    def _unpack_deep(self):
        "NOT_RPYTHON"
        raise NotImplementedError("abstract base class")

    def _wrong_type(self, expected):
        return JsonError("expected %s, got %s" % (expected, self.typename))

    def __repr__(self):
        "NOT_RPYTHON"
        return "<%s %s>" % (self.__class__.__name__, self.tostring())

    def get_dict_value(self, key):
        """ return the value of key, or None if it doesn't exist """
        return self.value_object().get(key, None)

    def value_array(self):
        raise self._wrong_type("an array")

    def value_object(self):
        raise self._wrong_type("an object")

    def value_string(self):
        raise self._wrong_type("a string")

    def value_float(self):
        raise self._wrong_type("a float")

    def value_int(self):
        raise self._wrong_type("an integer")

    def value_bool(self):
        raise self._wrong_type("a boolean")


class JsonNull(JsonBase):
    _attrs_ = []
    typename = "null"
    is_null = True

    def tostring(self):
        return "null"

    def _unpack_deep(self):
        return None


class JsonBool(JsonBase):
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "a boolean"
    is_bool = True

    def __init__(self, value):
        self.value = value

    def tostring(self):
        return "true" if self.value else "false"

    def _unpack_deep(self):
        return self.value

    def value_bool(self):
        return self.value


class JsonInt(JsonBase):
    """ An integer of arbitrary size, value is an rbigint. """
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "an integer"
    is_int = True

    def __init__(self, value):
        self.value = value

    def tostring(self):
        return self.value.str()

    def _unpack_deep(self):
        return int(self.value.tolong())

    def value_int(self):
        return self.value


class JsonFloat(JsonBase):
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "a float"
    is_float = True

    def __init__(self, value):
        self.value = value

    def tostring(self):
        # the shortest string that gives the same float again
        return rfloat.formatd(self.value, "r", 0, rfloat.DTSF_ADD_DOT_0)

    def _unpack_deep(self):
        return self.value

    def value_float(self):
        return self.value


class JsonString(JsonBase):
    """ A string, value is utf-8 encoded. """
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "a string"
    is_string = True

    def __init__(self, value):
        self.value = value

    def tostring(self):
        return _escape(self.value)

    def _unpack_deep(self):
        return self.value

    def value_string(self):
        return self.value


class JsonObject(JsonBase):
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "an object"
    is_object = True

    def __init__(self, dct):
        self.value = dct

    def tostring(self):
        return "{%s}" % ", ".join(
            [
                "%s: %s" % (_escape(key), value.tostring())
                for key, value in self.value.iteritems()
            ]
        )

    def _unpack_deep(self):
        return {key: value._unpack_deep() for key, value in self.value.iteritems()}

    def value_object(self):
        return self.value


class JsonArray(JsonBase):
    _attrs_ = _immutable_fields_ = ["value"]
    typename = "an array"
    is_array = True

    def __init__(self, lst):
        self.value = lst

    def tostring(self):
        return "[%s]" % ", ".join([e.tostring() for e in self.value])

    def _unpack_deep(self):
        return [e._unpack_deep() for e in self.value]

    def value_array(self):
        return self.value


json_null = JsonNull()
json_true = JsonBool(True)
json_false = JsonBool(False)


def _escape(s):
    res = StringBuilder(len(s) + 2)
    res.append('"')
    for c in s:
        if c == '"' or c == "\\":
            res.append("\\")
            res.append(c)
        elif c == "\n":
            res.append("\\n")
        elif c == "\r":
            res.append("\\r")
        elif c == "\t":
            res.append("\\t")
        elif ord(c) < 0x20:
            res.append("\\u00")
            res.append("0123456789abcdef"[ord(c) >> 4])
            res.append("0123456789abcdef"[ord(c) & 0xF])
        else:
            res.append(c)
    res.append('"')
    return res.build()


# ____________________________________________________________
# parser

MAX_NESTING = 200


def _is_digit(c):
    return "0" <= c <= "9"


class Parser(object):
    def __init__(self, s):
        self.s = s
        self.pos = 0
        self.nesting = 0

    def error(self, msg, pos=-1):
        if pos < 0:
            pos = self.pos
        line = 1
        column = 1
        for i in range(min(pos, len(self.s))):
            if self.s[i] == "\n":
                line += 1
                column = 1
            else:
                column += 1
        return JsonError(msg, line, column)

    def peek(self):
        """ return the current character, or \\x00 at the end """
        pos = self.pos
        assert pos >= 0
        if pos >= len(self.s):
            return "\x00"
        return self.s[pos]

    def at_end(self):
        return self.pos >= len(self.s)

    def slice(self, start, stop):
        assert 0 <= start <= stop
        return self.s[start:stop]

    def starts_with(self, what):
        stop = self.pos + len(what)
        return stop <= len(self.s) and self.slice(self.pos, stop) == what

    def skip_whitespace(self):
        while True:
            c = self.peek()
            if c == " " or c == "\n" or c == "\t" or c == "\r":
                self.pos += 1
            elif self.starts_with("//"):
                while not self.at_end() and self.peek() != "\n":
                    self.pos += 1
            elif self.starts_with("/*"):
                start = self.pos
                self.pos += 2
                while not self.starts_with("*/"):
                    if self.at_end():
                        raise self.error("unterminated comment", start)
                    self.pos += 1
                self.pos += 2
            else:
                return

    def unexpected(self, expected):
        if self.at_end():
            return self.error("expected %s, got the end of the input" % expected)
        return self.error("expected %s, got %s" % (expected, _escape(self.peek())))

    def parse_all(self):
        res = self.parse_value()
        self.skip_whitespace()
        if not self.at_end():
            raise self.unexpected("the end of the input")
        return res

    def parse_value(self):
        self.skip_whitespace()
        c = self.peek()
        if c == "{" or c == "[":
            if self.nesting >= MAX_NESTING:
                raise self.error("too many nested values")
            self.nesting += 1
            self.pos += 1
            if c == "{":
                res = self.parse_object()
            else:
                res = self.parse_array()
            self.nesting -= 1
            return res
        if c == '"':
            return JsonString(self.parse_string())
        if c == "-" or _is_digit(c):
            return self.parse_number()
        if self.accept_word("true"):
            return json_true
        if self.accept_word("false"):
            return json_false
        if self.accept_word("null"):
            return json_null
        raise self.unexpected("a value")

    def accept_word(self, word):
        if not self.starts_with(word):
            return False
        stop = self.pos + len(word)
        if stop < len(self.s) and (self.s[stop].isalnum() or self.s[stop] == "_"):
            return False
        self.pos = stop
        return True

    def parse_object(self):
        dct = {}
        self.skip_whitespace()
        if self.peek() == "}":
            self.pos += 1
            return JsonObject(dct)
        while True:
            self.skip_whitespace()
            start = self.pos
            if self.peek() != '"':
                raise self.unexpected("a key")
            key = self.parse_string()
            if key in dct:
                raise self.error("duplicate key %s" % _escape(key), start)
            self.skip_whitespace()
            if self.peek() != ":":
                raise self.unexpected("':'")
            self.pos += 1
            dct[key] = self.parse_value()
            self.skip_whitespace()
            c = self.peek()
            if c != "," and c != "}":
                raise self.unexpected("',' or '}'")
            self.pos += 1
            if c == "}":
                return JsonObject(dct)

    def parse_array(self):
        lst = []
        self.skip_whitespace()
        if self.peek() == "]":
            self.pos += 1
            return JsonArray(lst)
        while True:
            lst.append(self.parse_value())
            self.skip_whitespace()
            c = self.peek()
            if c != "," and c != "]":
                raise self.unexpected("',' or ']'")
            self.pos += 1
            if c == "]":
                return JsonArray(lst[:])

    def skip_digits(self):
        if not _is_digit(self.peek()):
            raise self.unexpected("a digit")
        while _is_digit(self.peek()):
            self.pos += 1

    def parse_number(self):
        start = self.pos
        if self.peek() == "-":
            self.pos += 1
        if self.peek() == "0":
            self.pos += 1
            if _is_digit(self.peek()):
                raise self.error("numbers can't start with 0", start)
        else:
            self.skip_digits()
        is_float = False
        if self.peek() == ".":
            is_float = True
            self.pos += 1
            self.skip_digits()
        c = self.peek()
        if c == "e" or c == "E":
            is_float = True
            self.pos += 1
            c = self.peek()
            if c == "+" or c == "-":
                self.pos += 1
            self.skip_digits()
        digits = self.slice(start, self.pos)
        if is_float:
            return JsonFloat(float(digits))
        return JsonInt(rbigint.fromdecimalstr(digits))

    def parse_string(self):
        start = self.pos
        self.pos += 1
        res = StringBuilder()
        while True:
            if self.at_end():
                raise self.error("unterminated string", start)
            c = self.peek()
            if ord(c) < 0x20:
                raise self.error("control character in string")
            if c == "\\":
                self.parse_escape(res)
                continue
            self.pos += 1
            if c == '"':
                return res.build()
            res.append(c)

    def parse_escape(self, res):
        start = self.pos
        self.pos += 1
        c = self.peek()
        self.pos += 1
        if c == '"' or c == "\\" or c == "/":
            res.append(c)
        elif c == "b":
            res.append("\b")
        elif c == "f":
            res.append("\f")
        elif c == "n":
            res.append("\n")
        elif c == "r":
            res.append("\r")
        elif c == "t":
            res.append("\t")
        elif c == "u":
            code = self.parse_hex4()
            if 0xD800 <= code < 0xDC00 and self.starts_with("\\u"):
                self.pos += 2
                low = self.parse_hex4()
                if not 0xDC00 <= low < 0xE000:
                    raise self.error("invalid surrogate pair", start)
                code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)
            if 0xD800 <= code < 0xE000:
                raise self.error("invalid surrogate pair", start)
            # unsigned, like PyPy calls it (the plugin is part of PyPy)
            res.append(unichr_as_utf8(r_uint(code)))
        else:
            raise self.error("invalid escape sequence", start)

    def parse_hex4(self):
        res = 0
        for i in range(4):
            c = self.peek()
            if _is_digit(c):
                digit = ord(c) - ord("0")
            elif "a" <= c <= "f":
                digit = ord(c) - ord("a") + 10
            elif "A" <= c <= "F":
                digit = ord(c) - ord("A") + 10
            else:
                raise self.unexpected("a hexadecimal digit")
            res = res * 16 + digit
            self.pos += 1
        return res


def loads(s):
    """ Parse the string s and return an instance of JsonBase. Raises JsonError
    if s isn't valid. """
    return Parser(s).parse_all()
