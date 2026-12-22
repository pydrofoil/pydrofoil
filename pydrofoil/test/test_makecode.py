from rpython.rlib.rarithmetic import r_uint
import pytest
from pydrofoil.makecode import *

from rpython.rlib import rarithmetic
from rpython.rlib.rbigint import rbigint

import os
import py

from pydrofoil import bitvector

thisdir = os.path.dirname(__file__)
cir = os.path.join(thisdir, "nand2tetris/generated/nand2tetris.jib")
excir = os.path.join(thisdir, "exc/exc.ir")
outpy = os.path.join(thisdir, "nand2tetris/generated/nand_rpython.py")

addrom = os.path.join(os.path.dirname(os.path.dirname(__file__)), "test", "nand2tetris", "input", "Add.hack.bin")
sumrom = os.path.join(os.path.dirname(os.path.dirname(__file__)), "test", "nand2tetris", "input", "sum.hack.bin")

def test_enum():
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code("""
enum zjump {
  zJDONT,
  zJGT,
  zJEQ,
  zJGE,
  zJLT,
  zJNE,
  zJLE,
  zJMP
}
""", support_code)
    assert "class Enum_zjump" in res
    assert """\
    zJDONT = 0
    zJGT = 1
    zJEQ = 2
    zJGE = 3
    zJLT = 4
    zJNE = 5
    zJLE = 6
    zJMP = 7
""" in res

def test_full_nand():
    import py
    from pydrofoil.test.nand2tetris import supportcodenand
    from rpython.translator.interactive import Translation
    with open(cir, "rb") as f:
        s = f.read()
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    with open(outpy, "w") as f:
        f.write(res)

    # bit of a hack
    from pydrofoil.test.nand2tetris.generated import nand_rpython as out
    supportcodenand.load_rom(addrom)
    zmymain = out.func_zmymain
    machine = out.Machine()
    zmymain(machine, rarithmetic.r_uint(10), True)
    assert machine._reg_zD == 5
    assert machine._reg_zA == 0
    assert machine._reg_zPC == 11
    supportcodenand.load_rom(sumrom)
    zmymain(out.Machine(), rarithmetic.r_uint(2000), True)
    assert supportcodenand.my_read_mem(machine, 17) == 5050

    def main():
        supportcodenand.load_rom(addrom)
        zmymain(out.Machine(), 10, False)
    t = Translation(main, [])
    t.rtype() # check that it's rpython

def test_real(capsys):
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code('''
        val zz5i64zDzKz5i = "%i64->%i" : (%i64) ->  %i

val zz5stringzDzKz5real = "%string->%real" : (%string) ->  %real

union zexception {
  z__dummy_exnz3: %unit
}

val zprint_int = "print_int" : (%string, %i) ->  %unit

val zneg_real = "neg_real" : (%real) ->  %real

val zmult_real = "mult_real" : (%real, %real) ->  %real

val zsub_real = "sub_real" : (%real, %real) ->  %real

val zadd_real = "add_real" : (%real, %real) ->  %real

val zdiv_real = "div_real" : (%real, %real) ->  %real

val zsqrt = "sqrt_real" : (%real) ->  %real

val zabs_real = "abs_real" : (%real) ->  %real

val zfloor = "round_down" : (%real) ->  %i

val zceil = "round_up" : (%real) ->  %i

val zto_real = "to_real" : (%i) ->  %real

val zeq_real = "eq_real" : (%real, %real) ->  %bool

val zlt_real = "lt_real" : (%real, %real) ->  %bool

val zgt_real = "gt_real" : (%real, %real) ->  %bool

val zlteq_real = "lteq_real" : (%real, %real) ->  %bool

val zgteq_real = "gteq_real" : (%real, %real) ->  %bool

val zpow_real = "real_power" : (%real, %i) ->  %real

val zprint_real = "print_real" : (%string, %real) ->  %unit

val ztest : (%real, %i) ->  %unit

fn ztest(zx, zn) {
  zz455 : %unit `0 9:2-9:24;
  zz455 = zprint_int("test: ", zn) `0 9:2-9:24;
  zz454 : %unit `0 10:2-10:25;
  zz454 = zprint_real("show: ", zx) `0 10:2-10:25;
  zz452 : %real `0 11:2-11:34;
  zz452 = zneg_real(zx) `0 11:22-11:33;
  zz453 : %unit `0 11:2-11:34;
  zz453 = zprint_real("neg: ", zz452) `0 11:2-11:34;
  zz450 : %real `0 12:2-12:29;
  zz450 = zmult_real(zx, zx) `0 12:23-12:28;
  zz451 : %unit `0 12:2-12:29;
  zz451 = zprint_real("mult: ", zz450) `0 12:2-12:29;
  zz447 : %real `0 13:2-13:30;
  zz449 : %real `0 13:22-13:29;
  zz449 = zz5stringzDzKz5real("1.0") `0 13:22-13:29;
  zz447 = zsub_real(zx, zz449) `0 13:22-13:29;
  zz448 : %unit `0 13:2-13:30;
  zz448 = zprint_real("sub: ", zz447) `0 13:2-13:30;
  zz444 : %real `0 14:2-14:30;
  zz446 : %real `0 14:22-14:29;
  zz446 = zz5stringzDzKz5real("1.0") `0 14:22-14:29;
  zz444 = zadd_real(zx, zz446) `0 14:22-14:29;
  zz445 : %unit `0 14:2-14:30;
  zz445 = zprint_real("add: ", zz444) `0 14:2-14:30;
  zz441 : %real `0 15:2-15:30;
  zz443 : %real `0 15:22-15:29;
  zz443 = zz5stringzDzKz5real("2.0") `0 15:22-15:29;
  zz441 = zdiv_real(zx, zz443) `0 15:22-15:29;
  zz442 : %unit `0 15:2-15:30;
  zz442 = zprint_real("div: ", zz441) `0 15:2-15:30;
  zz439 : %real `0 16:2-16:31;
  zz439 = zsqrt(zx) `0 16:23-16:30;
  zz440 : %unit `0 16:2-16:31;
  zz440 = zprint_real("sqrt: ", zz439) `0 16:2-16:31;
  zz437 : %real `0 17:2-17:35;
  zz437 = zabs_real(zx) `0 17:23-17:34;
  zz438 : %unit `0 17:2-17:35;
  zz438 = zprint_real("abs1: ", zz437) `0 17:2-17:35;
  zz434 : %real `0 18:2-18:45;
  zz436 : %real `0 18:23-18:44;
  zz436 = zneg_real(zx) `0 18:32-18:43;
  zz434 = zabs_real(zz436) `0 18:23-18:44;
  zz435 : %unit `0 18:2-18:45;
  zz435 = zprint_real("abs2: ", zz434) `0 18:2-18:45;
  zz432 : %i `0 19:2-19:32;
  zz432 = zfloor(zx) `0 19:23-19:31;
  zz433 : %unit `0 19:2-19:32;
  zz433 = zprint_int("floor: ", zz432) `0 19:2-19:32;
  zz430 : %i `0 20:2-20:30;
  zz430 = zceil(zx) `0 20:22-20:29;
  zz431 : %unit `0 20:2-20:30;
  zz431 = zprint_int("ceil: ", zz430) `0 20:2-20:30;
  zz427 : %real `0 21:2-21:44;
  zz429 : %i `0 21:26-21:43;
  zz429 = zfloor(zx) `0 21:34-21:42;
  zz427 = zto_real(zz429) `0 21:26-21:43;
  zz428 : %unit `0 21:2-21:44;
  zz428 = zprint_real("to_real: ", zz427) `0 21:2-21:44;
  zz422 : %bool `0 22:2-26:3;
  zz426 : %real `0 22:6-22:15;
  zz426 = zz5stringzDzKz5real("16.0") `0 22:6-22:15;
  zz422 = zeq_real(zx, zz426) `0 22:6-22:15;
  zz423 : %unit `0 22:2-26:3;
  jump zz422 goto 68 `0 22:2-26:3;
  zz425 : %i `0 25:4-25:27;
  zz425 = zz5i64zDzKz5i(0) `0 25:4-25:27;
  zz423 = zprint_int("equal: ", zz425) `0 25:4-25:27;
  goto 71;
  zz424 : %i `0 23:8-23:31;
  zz424 = zz5i64zDzKz5i(1) `0 23:8-23:31;
  zz423 = zprint_int("equal: ", zz424) `0 23:8-23:31;
  zz417 : %bool `0 28:2-33:3;
  zz421 : %real `0 28:6-28:14;
  zz421 = zz5stringzDzKz5real("17.0") `0 28:6-28:14;
  zz417 = zlt_real(zx, zz421) `0 28:6-28:14;
  zz418 : %unit `0 28:2-33:3;
  jump zz417 goto 81 `0 28:2-33:3;
  zz420 : %i `0 32:4-32:24;
  zz420 = zz5i64zDzKz5i(0) `0 32:4-32:24;
  zz418 = zprint_int("lt: ", zz420) `0 32:4-32:24;
  goto 84;
  zz419 : %i `0 29:4-29:24;
  zz419 = zz5i64zDzKz5i(1) `0 29:4-29:24;
  zz418 = zprint_int("lt: ", zz419) `0 29:4-29:24;
  zz412 : %bool `0 34:2-39:3;
  zz416 : %real `0 34:5-34:13;
  zz416 = zz5stringzDzKz5real("18.0") `0 34:5-34:13;
  zz412 = zgt_real(zx, zz416) `0 34:5-34:13;
  zz413 : %unit `0 34:2-39:3;
  jump zz412 goto 94 `0 34:2-39:3;
  zz415 : %i `0 38:4-38:24;
  zz415 = zz5i64zDzKz5i(0) `0 38:4-38:24;
  zz413 = zprint_int("gt: ", zz415) `0 38:4-38:24;
  goto 97;
  zz414 : %i `0 35:4-35:24;
  zz414 = zz5i64zDzKz5i(1) `0 35:4-35:24;
  zz413 = zprint_int("gt: ", zz414) `0 35:4-35:24;
  zz47 : %bool `0 40:2-45:3;
  zz411 : %real `0 40:5-40:14;
  zz411 = zz5stringzDzKz5real("17.0") `0 40:5-40:14;
  zz47 = zlteq_real(zx, zz411) `0 40:5-40:14;
  zz48 : %unit `0 40:2-45:3;
  jump zz47 goto 107 `0 40:2-45:3;
  zz410 : %i `0 44:4-44:26;
  zz410 = zz5i64zDzKz5i(0) `0 44:4-44:26;
  zz48 = zprint_int("lteq: ", zz410) `0 44:4-44:26;
  goto 110;
  zz49 : %i `0 41:4-41:26;
  zz49 = zz5i64zDzKz5i(1) `0 41:4-41:26;
  zz48 = zprint_int("lteq: ", zz49) `0 41:4-41:26;
  zz42 : %bool `0 46:2-51:3;
  zz46 : %real `0 46:5-46:15;
  zz46 = zz5stringzDzKz5real("18.49") `0 46:5-46:15;
  zz42 = zgteq_real(zx, zz46) `0 46:5-46:15;
  zz43 : %unit `0 46:2-51:3;
  jump zz42 goto 120 `0 46:2-51:3;
  zz45 : %i `0 50:4-50:26;
  zz45 = zz5i64zDzKz5i(0) `0 50:4-50:26;
  zz43 = zprint_int("gteq: ", zz45) `0 50:4-50:26;
  goto 123;
  zz44 : %i `0 47:4-47:26;
  zz44 = zz5i64zDzKz5i(1) `0 47:4-47:26;
  zz43 = zprint_int("gteq: ", zz44) `0 47:4-47:26;
  zz40 : %real `0 52:2-52:39;
  zz41 : %i `0 52:24-52:38;
  zz41 = zz5i64zDzKz5i(2) `0 52:24-52:38;
  zz40 = zpow_real(zx, zz41) `0 52:24-52:38;
  return = zprint_real("power: ", zz40) `0 52:2-52:39;
  end;
}

val zmain : (%unit) ->  %unit

fn zmain(zgsz337) {
  zz48 : %real `0 80:2-80:15;
  zz48 = zz5stringzDzKz5real("16.0") `0 80:2-80:15;
  zz49 : %i `0 80:2-80:15;
  zz49 = zz5i64zDzKz5i(0) `0 80:2-80:15;
  zz410 : %unit `0 80:2-80:15;
  zz410 = ztest(zz48, zz49) `0 80:2-80:15;
  zz45 : %real `0 81:2-81:15;
  zz45 = zz5stringzDzKz5real("17.0") `0 81:2-81:15;
  zz46 : %i `0 81:2-81:15;
  zz46 = zz5i64zDzKz5i(1) `0 81:2-81:15;
  zz47 : %unit `0 81:2-81:15;
  zz47 = ztest(zz45, zz46) `0 81:2-81:15;
  zz42 : %real `0 82:2-82:16;
  zz42 = zz5stringzDzKz5real("18.49") `0 82:2-82:16;
  zz43 : %i `0 82:2-82:16;
  zz43 = zz5i64zDzKz5i(2) `0 82:2-82:16;
  zz44 : %unit `0 82:2-82:16;
  zz44 = ztest(zz42, zz43) `0 82:2-82:16;
  zz40 : %real `0 83:2-83:16;
  zz40 = zz5stringzDzKz5real("28.09") `0 83:2-83:16;
  zz41 : %i `0 83:2-83:16;
  zz41 = zz5i64zDzKz5i(3) `0 83:2-83:16;
  return = ztest(zz40, zz41) `0 83:2-83:16;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz349) {
  return = () `1;
  end;
}

files "../../test/c/real.sail"                      ''', support_code)
    import py
    d = {}
    res = py.code.Source(res)
    exec res.compile() in d
    machine = d['Machine']()
    d['func_zmain'](machine, ())
    out, err = capsys.readouterr()


def test_packed_registers():
    s = """
union zoptionzIbzK {
  zNonezIbzK: %unit,
  zSomezIbzK: %bv
}

register zgeneric : %bv

register zbig : %bv128

register zint : %i

register zpromoted : %i

register zsmall : %bv16

register zopt : %union zoptionzIbzK

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0;
  end;
}

files "x.sail"

"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code, {"zpromoted"})
    d = {}
    exec(py.code.Source(res).compile(), d)
    Machine = d["Machine"]
    # the defaults are in the fields that are really used, the plain name doesn't
    # exist, to make code that uses it by accident fail
    for name, fields in [
        ("zgeneric", ["width", "val", "data"]),
        ("zbig", ["val", "data"]),
        ("zint", ["val_or_sign", "data"]),
        ("zopt", ["width", "val", "data"]),
    ]:
        assert not hasattr(Machine, "_reg_" + name)
        for field in fields:
            assert hasattr(Machine, "_reg_%s_%s" % (name, field))
    # these aren't packed
    assert hasattr(Machine, "_reg_zsmall")
    assert hasattr(Machine, "_reg_zpromoted")

    machine = Machine()
    access = {info[2]: info[:2] for info in Machine._all_register_names}
    for read, write in access.values():
        read(machine) # the default can be read
    some = d["Union_zoptionzIbzK_zSomezIbzK"]
    none = d["Union_zoptionzIbzK_zNonezIbzK"]
    assert none.check_variant(access["opt"][0](machine))

    bv = lambda size, value: bitvector.from_bigint(size, rbigint.fromlong(value))
    for name, value in [
        ("generic", bv(16, 12)),
        ("generic", bv(100, 2 ** 99)),
        ("big", bv(128, 2 ** 127 + 1)),
        ("int", bitvector.Integer.fromint(-5)),
        ("int", bitvector.Integer.fromlong(-2 ** 100)),
        ("promoted", bitvector.Integer.fromint(7)),
    ]:
        read, write = access[name]
        write(machine, value)
        assert read(machine).eq(value)
    assert not hasattr(machine, "_reg_zbig")
    assert machine._reg_zbig_val is not None
    read, write = access["opt"]
    write(machine, some(bv(32, 17)))
    assert machine._reg_zopt_width == 32
    assert some.convert(read(machine)).eq(bv(32, 17))


def test_register_init():
    s = """
val zz5i64zDzKz5i = "%i64->%i" : (%i64) ->  %i

val zundefined_bitvector = "undefined_bitvector" : (%i) ->  %bv

val zappend_64 = "append_64" : (%bv, %bv64) ->  %bv

register zPC : %bv16 {
  zPC = 0xCAFE `0 5:25-5:31;
}

register zA : %bv16

val zmain : (%unit) ->  %unit

fn zmain(zgsz30) {
  zPC = 0x0000 `0 11:9-11:15;
  zz40 : %unit `0 11:4-11:15;
  zz40 = () `0 11:4-11:15;
  zA = 0x0000 `0 12:8-12:14;
  return = () `0 12:4-12:14;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  zz40 : %i `1;
  zz40 = zz5i64zDzKz5i(16) `2;
  zz41 : %bv `3;
  zz41 = zundefined_bitvector(zz40) `4;
  zA = zz41 `5;
  return = () `6;
  end;
}

files "x.sail"

"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    assert "machine._reg_zPC = r_uint(0xcafeL)" in res


def test_new_sail_wide_literal_and_assert():
    # newer Sail versions initialize > 64 bit literals with an expression
    # instead of UINT64_C, and mark asserts as extern calls
    s = """
val zappend_64 = "append_64" : (%bv, %bv64) ->  %bv

val zeq_bits = "eq_bits" : (%bv, %bv) ->  %bool

val zmain : (%bv80) ->  %bv80

fn zmain(zx) {
  zz40 : %bv = 0xFFFF `0 1:1-1:2;
  zz40 = zappend_64(zz40, 0xC000000000000000) `0 1:1-1:2;
  zz41 : %bv `0 2:1-2:2;
  zz41 = zx `0 2:1-2:2;
  zz42 : %bool `0 2:1-2:2;
  zz42 = zeq_bits(zz41, zz40) `0 2:1-2:2;
  zz43 : %unit `0 2:1-2:2;
  zz43 = $zsail_assert(zz42, "wrong value") `0 2:1-2:2;
  return = zz40 `0 3:1-3:2;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    d = {}
    res = py.code.Source(res)
    exec res.compile() in d
    machine = d['Machine']()
    value = 0xffffc000000000000000
    arg = bitvector.from_bigint(80, rbigint.fromlong(value))
    assert d['func_zmain'](machine, arg).tobigint().tolong() == value
    wrong = bitvector.from_bigint(80, rbigint.fromlong(value + 1))
    with pytest.raises(supportcode.SailError):
        d['func_zmain'](machine, wrong)


def test_entrypoints_list_not_changed():
    # several models can be made with the same list of entry points, the
    # codegen must not add its extra entry points to it
    entrypoints = ["zmain"]
    c = Codegen(set(), entrypoints=entrypoints)
    c.add_extra_entrypoint("zmain_part")
    assert entrypoints == ["zmain"]
    assert c.program_entrypoints == ["zmain", "zmain_part"]


def test_enum_name_conversion():
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code("""
enum zzzvk_funct {
  zzzero,
  zJGT
}
""", support_code)
    d = {}
    exec py.code.Source(res).compile() in d
    cls = d['Enum_zzzvk_funct']
    # the names are demangled, not just stripped of all leading z
    assert cls.convert_name_to_value('zero') == cls.zzzero
    assert cls.convert_name_to_value('JGT') == cls.zJGT
    assert cls.convert_value_to_name(cls.zzzero) == 'zero'
    assert cls.convert_value_to_name(cls.zJGT) == 'JGT'
    with pytest.raises(ValueError):
        cls.convert_name_to_value('JLT')
    with pytest.raises(ValueError):
        cls.convert_value_to_name(cls.zJGT + 1)


def test_single_field_struct_packed_conversion():
    s = """
struct zpc {
  zbits: %bv128
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    # the field is packed into two attributes, the conversions must unpack
    # and pack it
    assert "def __init__(self, zbits):\n        (self.zbits_val, self.zbits_data) = zbits" in res
    assert "._convert_to(space, bitvector.BitVector.unpack(128, *(self.zbits_val, self.zbits_data)))" in res
    assert "._convert_from(space, w_value).pack()[1:])" in res


def test_new_sail_struct_result_constructed_in_place():
    s = """
struct ztup {
  ztup0: %bv64,
  ztup1: %bv16
}

val zmain : (%bv64, %bv16) ->  %struct ztup

fn zmain(zx, zy) {
  return.ztup0 = zx `0 1:1-1:2;
  return.ztup1 = zy `0 1:1-1:2;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    d = {}
    res = py.code.Source(res)
    exec res.compile() in d
    machine = d['Machine']()
    res = d['func_zmain'](machine, r_uint(0x1234), r_uint(0x42))
    assert res.ztup0 == 0x1234
    assert res.ztup1 == 0x42


@pytest.mark.parametrize("argtyp,restyp,expr,expected", [
    ("%bv64", "%bv8", "@slice::<8>(zx, 4)", 0x78),
    ("%bv64", "%bv64", "@slice::<64>(zx, 0)", 0xfedcba9876543789),
    ("%bv64", "%bv1", "@slice::<1>(@slice::<8>(zx, 4), 3)", 1),
    ("%bv80", "%bv8", "@slice::<8>(zx, 60)", 0x1f),
    ("%bv80", "%bv70", "@slice::<70>(zx, 4)", 0x1fedcba987654378),
    ("%bv80", "%bv80", "@slice::<80>(zx, 0)", 0x1fedcba9876543789),
    ("%bv", "%bv8", "@slice::<8>(zx, 60)", 0x1f),
    ("%bv", "%bv70", "@slice::<70>(zx, 4)", 0x1fedcba987654378),
])
def test_slice(argtyp, restyp, expr, expected):
    s = """
val zmain : (%s) ->  %s

fn zmain(zx) {
  return = %s `0 1:1-1:2;
  end;
}

val zinitializze_registers : (%%unit) ->  %%unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
""" % (argtyp, restyp, expr)
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    d = {}
    res = py.code.Source(res)
    exec res.compile() in d
    machine = d['Machine']()
    value = 0x1fedcba9876543789
    if argtyp == "%bv64":
        arg = r_uint(value & (2 ** 64 - 1))
    else:
        arg = bitvector.from_bigint(80, rbigint.fromlong(value))
    res = d['func_zmain'](machine, arg)
    width = int(restyp[3:])
    if width > 64:
        assert res.size() == width
        res = res.tobigint().tolong()
    assert res == expected


def test_bvor():
    s = """
val zmain : (%bv1) ->  %bv1

fn zmain(zx) {
  zz40 : %bv1 `0 1:1-1:2;
  zz40 = zx `0 1:1-1:2;
  zz40 = @bvor(zz40, 0x0000000000000001) `0 1:1-1:2;
  return = zz40 `0 1:1-1:2;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    d = {}
    res = py.code.Source(res)
    exec res.compile() in d
    machine = d['Machine']()
    assert d['func_zmain'](machine, r_uint(0)) == 1
    assert d['func_zmain'](machine, r_uint(1)) == 1


def test_exception_in_function_is_an_error(monkeypatch):
    # used to be ignored on CI
    s = """
val zmain : (%bv1) ->  %bv1

fn zmain(zx) {
  return = zx `0 1:1-1:2;
  end;
}
"""
    def broken(*args):
        raise ValueError("broken")
    monkeypatch.setenv("GITHUB_ACTIONS", "true")
    monkeypatch.setattr("pydrofoil.ir.construct_ir", broken)
    with pytest.raises(Exception) as info:
        parse_and_make_code(s, "")
    assert "couldn't generate code for 1 declarations" in str(info.value)


def test_extern_returning_tuple():
    s = """
#tuplestruct ztuplez3z5bv64_z5bool ztuplez3z5bv64_z5bool0 ztuplez3z5bv64_z5bool1

struct ztuplez3z5bv64_z5bool {
  ztuplez3z5bv64_z5bool0: %bv64,
  ztuplez3z5bv64_z5bool1: %bool
}

val zext = "tuple_extern_for_test" : (%bv64, %bv64) ->  %struct ztuplez3z5bv64_z5bool

val zmain : (%bv64, %bv64) ->  %bool

fn zmain(zx, zy) {
  zz40 : %struct ztuplez3z5bv64_z5bool `0 1:1-1:2;
  zz40 = zext(zx, zy) `0 1:1-1:2;
  zz41 : %bv64 `0 1:1-1:2;
  zz41 = zz40.ztuplez3z5bv64_z5bool0 `0 1:1-1:2;
  zz42 : %bool `0 1:1-1:2;
  zz42 = @eq(zz41, 0x0000000000000004) `0 1:1-1:2;
  jump zz42 goto 9 `0 1:1-1:2;
  return = false `0 1:1-1:2;
  end;
  return = zz40.ztuplez3z5bv64_z5bool1 `0 1:1-1:2;
  end;
}

val zinitializze_registers : (%unit) ->  %unit

fn zinitializze_registers(zgsz32) {
  return = () `0 4:1-4:2;
  end;
}
"""
    support_code = "from pydrofoil.test.nand2tetris import supportcodenand as supportcode"
    res = parse_and_make_code(s, support_code)
    decorator = res.index("@objectmodel.try_inline")
    assert res.index("def extern_zext(machine, a0, a1):") > decorator
    d = {}
    exec py.code.Source(res).compile() in d
    machine = d['Machine']()
    # the sum is 4 and the arguments are equal
    assert d['func_zmain'](machine, r_uint(2), r_uint(2)) is True
    assert d['func_zmain'](machine, r_uint(1), r_uint(3)) is False
    assert d['func_zmain'](machine, r_uint(1), r_uint(1)) is False
    res = d['extern_zext'](machine, r_uint(2), r_uint(2))
    assert res.ztuplez3z5bv64_z5bool0 == 4
    assert res.ztuplez3z5bv64_z5bool1 is True
