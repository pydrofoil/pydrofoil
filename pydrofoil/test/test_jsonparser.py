# -*- coding: utf-8 -*-
import json as pyjson

import pytest
from hypothesis import given, strategies as st

from pydrofoil.jsonparser import loads, JsonError


def check(string, expected):
    val = loads(string)._unpack_deep()
    assert val == expected
    assert type(val) is type(expected)


def check_error(string, line, column, msg):
    with pytest.raises(JsonError) as info:
        loads(string)
    e = info.value
    assert (e.line, e.column) == (line, column)
    assert msg in e.msg
    assert str(e) == "line %s, column %s: %s" % (line, column, e.msg)


def test_simple():
    check("1", 1)
    check("-12", -12)
    check("0", 0)
    check('"abc"', "abc")
    check("1.2", 1.2)
    check("-1.5e3", -1500.0)
    check("1E2", 100.0)
    check("true", True)
    check("false", False)
    check("null", None)


def test_bigint():
    check("340282366920938463463374607431768211456", 2 ** 128)
    check("-340282366920938463463374607431768211456", -(2 ** 128))


def test_array():
    check("[]", [])
    check("[1]", [1])
    check('[1, 2.0, 3.0, "abc", [10.0, "def"]]', [1, 2.0, 3.0, "abc", [10.0, "def"]])


def test_object():
    check("{}", {})
    check('{"a": 1}', {"a": 1})
    check(
        '{"a": 1, "123": "ab", "subobj": {"d": 12.0}, "subarr": [1]}',
        {"a": 1, "123": "ab", "subobj": {"d": 12.0}, "subarr": [1]},
    )


def test_escaped_string():
    check('"\\n"', "\n")
    check('"\\n\\t\\b\\f\\r\\\\\\/"', "\n\t\b\f\r\\/")
    check('["\\\\\\\\"]', ["\\\\"])
    check('"\\""', '"')
    check(r'[{"a": {"b": "\\"}}, {"a": "Hi"}]', [{"a": {"b": "\\"}}, {"a": "Hi"}])


def test_unicode():
    check('"\xc3\xa4"', "\xc3\xa4")
    check('"\\u00e4\\u00E4"', "\xc3\xa4\xc3\xa4")
    check('"\\ud83d\\ude00"', u"\U0001F600".encode("utf-8"))
    check_error('"\\ud83d"', 1, 2, "invalid surrogate pair")
    check_error('"\\ud83d\\u0041"', 1, 2, "invalid surrogate pair")
    check_error('"\\u00g0"', 1, 6, "expected a hexadecimal digit")


def test_comments():
    check(
        """// comment at the start
        {
            // "a": 12,
            "a": 1, /* "b": 2,
            */ "c" /**/ : // http://example.org
               "// not a comment /* */"
        } // at the end""",
        {"a": 1, "c": "// not a comment /* */"},
    )
    check_error("1 /* abc", 1, 3, "unterminated comment")
    check_error("1 / 2", 1, 3, "expected the end of the input")


def test_errors():
    check_error("", 1, 1, "expected a value, got the end of the input")
    check_error("[1,\n  ]", 2, 3, 'expected a value, got "]"')
    check_error('{"a": 1\n "b": 2}', 2, 2, "expected ',' or '}', got")
    check_error('{"a": 1,\n}', 2, 1, "expected a key")
    check_error('{"a" 1}', 1, 6, "expected ':'")
    check_error("[1 2]", 1, 4, "expected ',' or ']'")
    check_error("1 2", 1, 3, "expected the end of the input")
    check_error('"abc', 1, 1, "unterminated string")
    check_error('"a\nb"', 1, 3, "control character")
    check_error('"\\x"', 1, 2, "invalid escape sequence")
    check_error("truex", 1, 1, "expected a value")
    check_error("012", 1, 1, "numbers can't start with 0")
    check_error("-", 1, 2, "expected a digit")
    check_error("1.", 1, 3, "expected a digit")
    check_error("@XLEN@", 1, 1, "expected a value")
    check_error("[" * 1000, 1, 201, "too many nested values")


def test_duplicate_key():
    check_error('{"a": 1,\n "a": 2}', 2, 2, 'duplicate key "a"')


def test_float_tostring():
    for s in ["1.0", "2.2204460492503135e-06", "0.1", "1e+300"]:
        assert loads(s).tostring() == s


def test_get_dict_value():
    val = loads('{"a": {"b": 12}}')
    assert val.get_dict_value("a").get_dict_value("b").value_int().toint() == 12
    assert val.get_dict_value("c") is None
    with pytest.raises(JsonError):
        loads("[1]").get_dict_value("a")


def test_value_wrong_type():
    with pytest.raises(JsonError) as info:
        loads('"abc"').value_int()
    assert str(info.value) == "expected an integer, got a string"
    with pytest.raises(JsonError) as info:
        loads("1").value_bool()
    assert str(info.value) == "expected a boolean, got an integer"


json_values = st.recursive(
    st.none() | st.booleans() | st.integers() | st.floats(-1e10, 1e10) | st.text(),
    lambda x: st.lists(x) | st.dictionaries(st.text(), x),
)


def encode(val):
    if isinstance(val, type(u"")):
        return val.encode("utf-8")
    if isinstance(val, list):
        return [encode(x) for x in val]
    if isinstance(val, dict):
        return {encode(key): encode(value) for key, value in val.items()}
    return val


@given(json_values, st.booleans())
def test_random(val, ascii):
    s = pyjson.dumps(val, ensure_ascii=ascii)
    if isinstance(s, type(u"")):
        s = s.encode("utf-8")
    # go through Python's parser too, to get the same floats
    expected = encode(pyjson.loads(s))
    res = loads(s)
    assert res._unpack_deep() == expected
    assert encode(pyjson.loads(res.tostring())) == encode(pyjson.loads(s))


def test_rpython():
    from rpython.rtyper.test.test_llinterp import interpret

    good = r'{"a": [1, -2, 3.5, "\u00e4\n", true, null], /* */ "b": {"c": 12}}'

    def f(which):
        try:
            res = loads(good if which else "[1, \n 2}")
            if len(res.tostring()) < 10:
                return -1
            return res.value_object()["b"].value_object()["c"].value_int().toint()
        except JsonError as e:
            assert len(e.tostring()) > 10
            return e.line * 100 + e.column

    assert f(1) == 12 and f(0) == 203
    assert interpret(f, [1]) == 12
    assert interpret(f, [0]) == 203
