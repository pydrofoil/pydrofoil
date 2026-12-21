""" Runtime support for models with a configuration, used by the code that
configcode.py generates. """

from rpython.rlib.rarithmetic import r_uint
from rpython.rlib.rbigint import rbigint, ONERBIGINT
from rpython.rlib.rstring import replace

from pydrofoil import bitvector, configschema, jsonparser
from pydrofoil.bitvector import Integer


class ConfigError(Exception):
    """ errors is a list of all the problems that were found """

    def __init__(self, errors):
        self.errors = errors

    def __str__(self):
        return "\n".join(self.errors)


class ConfigBase(object):
    """ Base class of the generated classes that store the settings of a model
    and the lets that depend on them. """

    _attrs_ = []


def load(source, schema, fixed):
    """ Parse and check the configuration source, return it as JSON. """
    json = parse(source)
    check(json, schema, fixed)
    return json


def parse(source):
    try:
        return jsonparser.loads(source)
    except jsonparser.JsonError as e:
        raise ConfigError([e.tostring()])


def check(json, schema, fixed):
    errors = configschema.validate(schema, fixed, json)
    if errors:
        raise ConfigError(errors)


def unknown_settings(json, schema):
    """ The paths of the settings in json that the schema doesn't know, most
    likely misspelled. """
    return configschema.find_unknown_keys(schema, json)


def merge(base, override, path=""):
    """ Return base with the settings of override replacing those in base,
    like --config-override of the C++ emulator of sail-riscv: objects are
    merged recursively, an override can't add new keys. If both objects have
    a single, different key they are the variants of a union, and the override
    replaces it. """
    if base.is_object and override.is_object:
        basedict = base.value_object()
        overridedict = override.value_object()
        if len(basedict) == 1 and len(overridedict) == 1:
            if basedict.keys()[0] != overridedict.keys()[0]:
                return override
        res = basedict.copy()
        for key, value in overridedict.iteritems():
            keypath = path + "." + key if path else key
            if key not in basedict:
                raise ConfigError(
                    ["can't override '%s': config overrides can't add new "
                     "settings" % keypath])
            res[key] = merge(basedict[key], value, keypath)
        return jsonparser.JsonObject(res)
    if base.typename != override.typename:
        raise ConfigError(
            ["can't override '%s', which is %s, with %s" % (
                path, base.typename, override.typename)])
    return override


def lookup(json, path):
    """ Return the value of a setting. It must exist, load checks that. """
    for part in path:
        json = json.get_dict_value(part)
        assert json is not None
    return json


# conversion functions


def to_bool(json):
    return json.value_bool()


def to_unit(json):
    return ()


def to_string(json):
    return json.value_string()


def to_int(json):
    return Integer.from_bigint(json.value_int())


def to_machineint(json):
    num = json.value_int()
    try:
        return num.toint()
    except OverflowError:
        raise ConfigError(["the value %s is too big" % num.str()])


def _bits(json):
    """ Return the width and the value of a bitvector. The width is -1 if it is
    the name of a type. """
    if json.is_array:
        bits = json.value_array()
        res = rbigint.fromint(0)
        for bit in bits:
            res = res.lshift(1)
            if bit.value_bool():
                res = res.or_(ONERBIGINT)
        return len(bits), res
    w_width = json.get_dict_value("len")
    width = w_width.value_int().toint() if w_width.is_int else -1
    s = replace(json.get_dict_value("value").value_string(), "_", "")
    if s.startswith("0x"):
        return width, rbigint.fromstr(s[2:], 16)
    if s.startswith("0b"):
        return width, rbigint.fromstr(s[2:], 2)
    return width, rbigint.fromstr(s, 10)


def _truncate(val, width):
    # the runtime of Sail does the same, without an error
    return val.and_(ONERBIGINT.lshift(width).int_sub(1))


def to_smallfixedbitvector(json, width):
    _, val = _bits(json)
    return _truncate(val, width).touint()


def to_bigfixedbitvector(json, width):
    _, val = _bits(json)
    return bitvector.from_bigint(width, _truncate(val, width))


def to_genericbitvector(json):
    width, val = _bits(json)
    if width < 0:
        raise ConfigError(["bitvectors that depend on an open type are not supported"])
    return bitvector.from_bigint(width, _truncate(val, width))


def variant(json):
    """ Unions are stored as an object with one key, the name of the variant. """
    for key in json.value_object():
        return key
    raise ConfigError(["expected the name of a variant"])
