""" Check the configuration of a Sail model against the JSON schema that Sail
generates for it (with --output-schema).

Only the parts of JSON schema that Sail uses are supported. check_schema needs
to be called before translation to make sure that there is nothing else in the
schema, the rest is RPython. """

from rpython.rlib.rbigint import rbigint
from rpython.rlib.listsort import make_timsort_class

StringSort = make_timsort_class()


# the only patterns that Sail generates, all of them for bitvector values
PATTERNS = {
    "^0x[0-9a-fA-F_]+$": ("0x", "0123456789abcdefABCDEF_"),
    "^0b[0-1_]+$": ("0b", "01_"),
    "^[0-9_]+$": ("", "0123456789_"),
}

KEYWORDS = [
    "$schema", "description",
    "type", "const", "enum",
    "minimum", "maximum", "exclusiveMinimum", "exclusiveMaximum",
    "pattern",
    "properties", "required", "additionalProperties", "minProperties", "maxProperties",
    "items", "minItems", "maxItems",
    "allOf", "anyOf", "oneOf", "not",
]

TYPES = ["object", "array", "string", "integer", "boolean", "null"]


def check_schema(schema):
    """ NOT_RPYTHON. Raise ValueError if the schema uses something that isn't
    supported. """
    for key, value in schema.value_object().iteritems():
        if key not in KEYWORDS:
            raise ValueError("unsupported keyword in schema: %s" % key)
        if key == "type" and value.value_string() not in TYPES:
            raise ValueError("unsupported type in schema: %s" % value.value_string())
        if key == "pattern" and value.value_string() not in PATTERNS:
            raise ValueError("unsupported pattern in schema: %s" % value.value_string())
        if key == "additionalProperties" and value.value_bool():
            raise ValueError("additionalProperties can only be false")
        if key == "properties":
            for prop in value.value_object().itervalues():
                check_schema(prop)
        elif key in ("items", "not"):
            check_schema(value)
        elif key in ("allOf", "anyOf", "oneOf"):
            for subschema in value.value_array():
                check_schema(subschema)


def json_equal(a, b):
    if a.is_int:
        return b.is_int and a.value_int().eq(b.value_int())
    if a.is_string:
        return b.is_string and a.value_string() == b.value_string()
    if a.is_bool:
        return b.is_bool and a.value_bool() == b.value_bool()
    if a.is_null:
        return b.is_null
    if a.is_float:
        return b.is_float and a.value_float() == b.value_float()
    if a.is_array:
        if not b.is_array or len(a.value_array()) != len(b.value_array()):
            return False
        for i in range(len(a.value_array())):
            if not json_equal(a.value_array()[i], b.value_array()[i]):
                return False
        return True
    assert a.is_object
    if not b.is_object or len(a.value_object()) != len(b.value_object()):
        return False
    for key, value in a.value_object().iteritems():
        other = b.get_dict_value(key)
        if other is None or not json_equal(value, other):
            return False
    return True


def _has_type(value, typ):
    if typ == "object":
        return value.is_object
    if typ == "array":
        return value.is_array
    if typ == "string":
        return value.is_string
    if typ == "integer":
        return value.is_int
    if typ == "boolean":
        return value.is_bool
    assert typ == "null"
    return value.is_null


def _matches_pattern(s, prefix, chars):
    if not s.startswith(prefix) or len(s) == len(prefix):
        return False
    for i in range(len(prefix), len(s)):
        if s[i] not in chars:
            return False
    return True


def _subpath(path, key):
    if not path:
        return key
    return path + "." + key


def _sorted_keys(dct):
    keys = dct.keys()
    StringSort(keys).sort()
    return keys


class Validator(object):
    """ Collects all the problems as strings in self.errors. """

    def __init__(self):
        self.errors = []

    def error(self, path, msg):
        msg = "%s: %s" % (path or "configuration", msg)
        # the same setting is often checked by several identical schemas
        if msg not in self.errors:
            self.errors.append(msg)

    def validate(self, schema, value, path=""):
        w_type = schema.get_dict_value("type")
        if w_type is not None:
            typ = w_type.value_string()
            if not _has_type(value, typ):
                self.error(path, "expected %s, got %s" % (_describe_type(typ), value.typename))
                return
        self.validate_scalar(schema, value, path)
        if value.is_object:
            self.validate_object(schema, value, path)
        elif value.is_array:
            self.validate_array(schema, value, path)
        self.validate_combined(schema, value, path)

    def validate_scalar(self, schema, value, path):
        const = schema.get_dict_value("const")
        if const is not None and not json_equal(const, value):
            self.error(path, "must be %s, not %s" % (const.tostring(), value.tostring()))
        enum = schema.get_dict_value("enum")
        if enum is not None:
            for option in enum.value_array():
                if json_equal(option, value):
                    break
            else:
                self.error(path, "must be one of %s, not %s" % (
                    ", ".join([option.tostring() for option in enum.value_array()]),
                    value.tostring()))
        if value.is_int:
            num = value.value_int()
            limit = schema.get_dict_value("minimum")
            if limit is not None and num.lt(limit.value_int()):
                self.error(path, "must be at least %s, not %s" % (limit.tostring(), value.tostring()))
            limit = schema.get_dict_value("exclusiveMinimum")
            if limit is not None and num.le(limit.value_int()):
                self.error(path, "must be more than %s, not %s" % (limit.tostring(), value.tostring()))
            limit = schema.get_dict_value("maximum")
            if limit is not None and num.gt(limit.value_int()):
                self.error(path, "must be at most %s, not %s" % (limit.tostring(), value.tostring()))
            limit = schema.get_dict_value("exclusiveMaximum")
            if limit is not None and num.ge(limit.value_int()):
                self.error(path, "must be less than %s, not %s" % (limit.tostring(), value.tostring()))
        elif value.is_string:
            pattern = schema.get_dict_value("pattern")
            if pattern is not None:
                prefix, chars = PATTERNS[pattern.value_string()]
                if not _matches_pattern(value.value_string(), prefix, chars):
                    self.error(path, "invalid number %s" % value.tostring())

    def validate_object(self, schema, value, path):
        dct = value.value_object()
        self.validate_length(schema, "minProperties", "maxProperties", "keys", len(dct), path)
        required = schema.get_dict_value("required")
        if required is not None:
            for key in required.value_array():
                if key.value_string() not in dct:
                    self.error(_subpath(path, key.value_string()), "missing")
        properties = schema.get_dict_value("properties")
        if properties is None:
            return
        additional = schema.get_dict_value("additionalProperties")
        no_others = (
            additional is not None
            and additional.is_bool
            and not additional.value_bool()
        )
        for key in _sorted_keys(dct):
            subschema = properties.get_dict_value(key)
            if subschema is not None:
                self.validate(subschema, dct[key], _subpath(path, key))
            elif no_others:
                self.error(_subpath(path, key), "unknown key")

    def validate_array(self, schema, value, path):
        lst = value.value_array()
        self.validate_length(schema, "minItems", "maxItems", "elements", len(lst), path)
        items = schema.get_dict_value("items")
        if items is not None:
            for i in range(len(lst)):
                self.validate(items, lst[i], "%s[%d]" % (path, i))

    def validate_length(self, schema, min_keyword, max_keyword, what, length, path):
        num = rbigint.fromint(length)
        limit = schema.get_dict_value(min_keyword)
        if limit is not None and num.lt(limit.value_int()):
            self.error(path, "must have at least %s %s, not %d" % (limit.tostring(), what, length))
        limit = schema.get_dict_value(max_keyword)
        if limit is not None and num.gt(limit.value_int()):
            self.error(path, "must have at most %s %s, not %d" % (limit.tostring(), what, length))

    def validate_combined(self, schema, value, path):
        subschemas = schema.get_dict_value("allOf")
        if subschemas is not None:
            for subschema in subschemas.value_array():
                self.validate(subschema, value, path)
        subschemas = schema.get_dict_value("anyOf")
        if subschemas is not None:
            self.validate_alternatives(subschemas.value_array(), value, path, False)
        subschemas = schema.get_dict_value("oneOf")
        if subschemas is not None:
            self.validate_alternatives(subschemas.value_array(), value, path, True)
        subschema = schema.get_dict_value("not")
        if subschema is not None and is_valid(subschema, value):
            self.error(path, "%s is not allowed" % value.tostring())

    def validate_alternatives(self, subschemas, value, path, exactly_one):
        matching = 0
        right_type = []
        for subschema in subschemas:
            if is_valid(subschema, value):
                matching += 1
            w_type = subschema.get_dict_value("type")
            if w_type is None or _has_type(value, w_type.value_string()):
                right_type.append(subschema)
        if matching == 1 or (matching > 1 and not exactly_one):
            return
        if matching > 1:
            self.error(path, "ambiguous value %s" % value.tostring())
            return
        if len(right_type) == 1:
            # that's most likely the one that was meant, so its errors are useful
            self.validate(right_type[0], value, path)
            return
        # a common case: a choice between several constants
        options = []
        for subschema in subschemas:
            const = subschema.get_dict_value("const")
            if const is None:
                self.error(path, "invalid value %s" % value.tostring())
                return
            options.append(const.tostring())
        self.error(path, "must be one of %s, not %s" % (", ".join(options), value.tostring()))

    def validate_fixed(self, fixed, value, path=""):
        """ Check that the configuration has the same values for all the
        settings that were already chosen when generating the IR. Missing ones
        are fine here, validate reports them if they are needed. """
        if fixed.is_object:
            if not value.is_object:
                return # validate reports that too
            dct = fixed.value_object()
            for key in _sorted_keys(dct):
                other = value.get_dict_value(key)
                if other is not None:
                    self.validate_fixed(dct[key], other, _subpath(path, key))
        elif not json_equal(fixed, value):
            self.error(path, "this version of the simulator only supports %s, not %s" % (
                fixed.tostring(), value.tostring()))


def _describe_type(typ):
    if typ == "null":
        return "null"
    if typ[0] in "aeiou":
        return "an " + typ
    return "a " + typ


def is_valid(schema, value):
    validator = Validator()
    validator.validate(schema, value)
    return len(validator.errors) == 0


def validate(schema, fixed, value):
    """ Return a list of the problems of the configuration value, as strings.
    fixed is a partial configuration with the settings that can't be changed. """
    validator = Validator()
    validator.validate_fixed(fixed, value)
    validator.validate(schema, value)
    return validator.errors


def find_unknown_keys(schema, value):
    """ Return the paths of the keys of objects in value that the schema
    doesn't know. Most objects of sail-riscv's schema allow any keys, so
    validate doesn't report a misspelled setting. """
    res = []
    _find_unknown_keys(schema, value, "", res)
    return res


def _applicable_schemas(schema, value, res):
    """ Collect the schema and the parts of it that apply to value: all of
    allOf, the alternatives of anyOf and oneOf that value matches. """
    res.append(schema)
    subschemas = schema.get_dict_value("allOf")
    if subschemas is not None:
        for subschema in subschemas.value_array():
            _applicable_schemas(subschema, value, res)
    _applicable_alternatives(schema.get_dict_value("anyOf"), value, res)
    _applicable_alternatives(schema.get_dict_value("oneOf"), value, res)


def _applicable_alternatives(subschemas, value, res):
    if subschemas is None:
        return
    for subschema in subschemas.value_array():
        if is_valid(subschema, value):
            _applicable_schemas(subschema, value, res)


def _find_unknown_keys(schema, value, path, res):
    schemas = []
    _applicable_schemas(schema, value, schemas)
    if value.is_object:
        has_properties = False
        schemas_by_key = {}
        for subschema in schemas:
            properties = subschema.get_dict_value("properties")
            if properties is None:
                continue
            has_properties = True
            dct = properties.value_object()
            for key in dct:
                schemas_by_key.setdefault(key, []).append(dct[key])
        dct = value.value_object()
        for key in _sorted_keys(dct):
            keypath = _subpath(path, key)
            if key in schemas_by_key:
                for subschema in schemas_by_key[key]:
                    _find_unknown_keys(subschema, dct[key], keypath, res)
            elif has_properties and keypath not in res:
                res.append(keypath)
    elif value.is_array:
        for subschema in schemas:
            items = subschema.get_dict_value("items")
            if items is None:
                continue
            for index, item in enumerate(value.value_array()):
                _find_unknown_keys(items, item, "%s[%d]" % (path, index), res)


# ____________________________________________________________
# finding limits, used when generating code


def find_schema(schema, key):
    """ NOT_RPYTHON. Return the schema of a setting, for example "memory.pmp.grain" """
    for part in key.split("."):
        schema = schema.get_dict_value("properties").get_dict_value(part)
        if schema is None:
            raise KeyError(key)
    return schema


def get_limits(schema):
    """ NOT_RPYTHON. Return the smallest and the largest allowed value of an
    integer setting. None means that there is no limit. """

    def lower(a, b):
        return None if a is None or b is None else min(a, b)

    def upper(a, b):
        return None if a is None or b is None else max(a, b)

    limits = [None, None]

    def restrict(newlow, newhigh):
        if newlow is not None and (limits[0] is None or newlow > limits[0]):
            limits[0] = newlow
        if newhigh is not None and (limits[1] is None or newhigh < limits[1]):
            limits[1] = newhigh

    def number(keyword):
        value = schema.get_dict_value(keyword)
        if value is None or not value.is_int:
            return None
        return int(value.value_int().tolong())

    restrict(number("const"), number("const"))
    restrict(number("minimum"), number("maximum"))
    if number("exclusiveMinimum") is not None:
        restrict(number("exclusiveMinimum") + 1, None)
    if number("exclusiveMaximum") is not None:
        restrict(None, number("exclusiveMaximum") - 1)
    if schema.get_dict_value("allOf") is not None:
        for subschema in schema.get_dict_value("allOf").value_array():
            restrict(*get_limits(subschema))
    for keyword in ("anyOf", "oneOf"):
        if schema.get_dict_value(keyword) is not None:
            sublimits = [get_limits(s) for s in schema.get_dict_value(keyword).value_array()]
            restrict(
                reduce(lower, [l for l, h in sublimits]),
                reduce(upper, [h for l, h in sublimits]),
            )
    return tuple(limits)
