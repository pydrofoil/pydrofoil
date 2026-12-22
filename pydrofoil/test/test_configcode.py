import os

import pytest

from rpython.rlib.rarithmetic import r_uint, intmask

from pydrofoil import absinterp, parse
from pydrofoil.configcode import find_dependent_names, uses_config
from pydrofoil.configsupport import ConfigError
from pydrofoil.makecode import parse_and_make_code

thisdir = os.path.join(os.path.dirname(__file__), "config")


def read(name):
    with open(os.path.join(thisdir, name)) as f:
        return f.read()


IR = read("conf.ir")

GOOD = read("good.json")

OTHER = (
    GOOD.replace('"vlen_exp": 8', '"vlen_exp": 5')
    .replace('"grain": 10', '"grain": 1')
    .replace('{"Some": {"len": 32, "value": "77"}}', '{"None": null}')
    .replace('"supported": true', '"supported": false')
    .replace('"small_offset": -7', '"small_offset": 10000000000000000000000000')
)


def make_code():
    return parse_and_make_code(
        IR,
        "from pydrofoil import supportcode",
        entrypoints=[
            "zstep", "zget_default", "zget_grain_plus_one", "zregion_level",
            "zvr1_length", "zget_count", "zinitializze_registers",
            "zget_offset_sign",
        ],
        config_schema=read("schema.json"),
        fixed_config=read("fixed.json"),
    )


@pytest.fixture(scope="module")
def out():
    d = {"__name__": "outconf"}
    exec make_code() in d

    class Out(object):
        pass

    res = Out()
    res.__dict__.update(d)
    return res


def test_uses_config():
    source = 'val zf : (%unit) ->  %unit\n'
    assert not uses_config(source, parse.parser.parse(parse.lexer.lex(source)))
    assert uses_config(IR, parse.parser.parse(parse.lexer.lex(IR)))


def test_find_dependent_names():
    ast = parse.parser.parse(parse.lexer.lex(IR))
    names = find_dependent_names(ast)
    for name in ["zvlen", "zindirect", "zadd_offset", "zstep", "zcount", "zregions"]:
        assert name in names
    for name in ["zfixed_value", "zfind_region", "zPC"]:
        assert name not in names


def test_config_fields(out):
    config = out.load_config(GOOD)
    machine = out.Machine(config)
    assert machine.g.config is config
    assert config.zvlen_exp == 8
    assert config.zvlen == 256
    assert config.zsupport == out.Enum_zlevel.zFull
    assert config.zgrain == 10
    assert config.zname == "test"
    # goes through a function
    assert config.zindirect.toint() == 93
    # doesn't depend on the configuration
    assert not hasattr(config, "zfixed_value")


def test_functions(out):
    machine = out.Machine(out.load_config(GOOD))
    assert out.func_zget_default(machine, ()) == r_uint(77)
    assert out.func_zget_grain_plus_one(machine, ()).toint() == 11
    assert out.func_zvr1_length(machine, ()).toint() == 256
    # the initial value of the register depends on the configuration
    assert out.func_zget_count(machine, ()).toint() == 93

    def level(addr):
        return out.func_zregion_level(machine, r_uint(addr)).toint()

    assert level(4095) == -1
    assert level(4096) == 1
    assert level(0x4000) == 0  # the second region isn't writable
    assert level(0x4002) == -1


def test_let_with_several_blocks(out):
    # the code that computes the let has a branch
    machine = out.Machine(out.load_config(GOOD))
    assert out.func_zget_offset_sign(machine, ()) == r_uint(0xFF)
    machine = out.Machine(out.load_config(OTHER))
    assert out.func_zget_offset_sign(machine, ()) == r_uint(0x01)


def test_step(out):
    machine = out.Machine(out.load_config(GOOD))
    assert machine._reg_zPC == 0
    assert out.func_zstep(machine, ()) == True
    assert machine._reg_zPC == r_uint(0xFFFF0004)
    machine._reg_zPC = r_uint(-0xFFFF0000 + 4)
    assert out.func_zstep(machine, ()) == False  # PC == reset
    assert machine._reg_zPC == 8


def test_two_machines(out):
    machine1 = out.Machine(out.load_config(GOOD))
    machine2 = out.Machine(out.load_config(OTHER))
    for i in range(2):
        assert out.func_zvr1_length(machine1, ()).toint() == 256
        assert out.func_zvr1_length(machine2, ()).toint() == 32
        assert out.func_zget_default(machine1, ()) == r_uint(77)
        assert out.func_zget_default(machine2, ()) == r_uint(0x1234)
        assert out.func_zstep(machine1, ()) == True
        assert out.func_zstep(machine2, ()) == False
    assert machine2._reg_zPC == 8
    assert machine2.g.config.zindirect.tolong() == 10 ** 25 + 100


def test_errors(out):
    with pytest.raises(ConfigError) as info:
        out.load_config(GOOD.replace('"grain": 10', '"grain": 64').replace('"Full", "v', '"full", "v'))
    assert info.value.errors == [
        'ext.V.support_level: must be one of "Disabled", "Full", "Integer", not "full"',
        "memory.grain: must be at most 63, not 64",
    ]
    with pytest.raises(ConfigError) as info:
        out.load_config(GOOD.replace("{", "", 1))
    assert "line 2, column 11" in str(info.value)


def test_schema_is_needed():
    with pytest.raises(ValueError):
        parse_and_make_code(IR, "from pydrofoil import supportcode")


def test_limits_used_by_range_analysis(monkeypatch):
    ranges = {}
    orig = absinterp.AbstractInterpreter.analyze_GlobalRead

    def analyze_GlobalRead(self, op):
        res = ranges[op.name] = orig(self, op)
        return res

    monkeypatch.setattr(
        absinterp.AbstractInterpreter, "analyze_GlobalRead", analyze_GlobalRead
    )
    make_code()
    assert absinterp.Range(3, 16) in ranges.values()


def test_rpython(out):
    from rpython.rtyper.test.test_llinterp import interpret

    def f(which):
        try:
            config = out.load_config(GOOD if which == 1 else OTHER if which == 2 else GOOD[:-3])
        except ConfigError as e:
            return -len(e.errors)
        machine = out.Machine(config)
        out.func_zstep(machine, ())
        return (
            out.func_zvr1_length(machine, ()).toint() * 10000
            + out.func_zregion_level(machine, r_uint(5000)).toint() * 1000
            + intmask(out.func_zget_default(machine, ()) & 0xFF)
        )

    for which, expected in [(0, -1), (1, 2561077), (2, 321052)]:
        assert f(which) == expected
        assert interpret(f, [which]) == expected
