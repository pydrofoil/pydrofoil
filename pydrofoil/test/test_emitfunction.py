import pytest

from rpython.rlib.rarithmetic import r_uint

from pydrofoil import supportcode, types
from pydrofoil.emitfunction import emit_function_code
from pydrofoil.ir import *
from pydrofoil.makecode import Codegen
from pydrofoil.types import *

BV64 = SmallFixedBitVector(64)
GPR = FVec(4, BV64)


class FakeMachine(object):
    pass


def emit_and_run(graph, gpr):
    """ generate Python code for graph and run it on a machine with the list gpr
    in a register """
    codegen = Codegen()
    codegen.add_global("zGPR", "machine._reg_zGPR", GPR, None, "machine._reg_zGPR")
    with codegen.emit_indent("def f(machine):"):
        emit_function_code(graph, None, codegen)
    d = {"supportcode": supportcode, "r_uint": r_uint}
    exec "\n".join(codegen.code) in d
    machine = FakeMachine()
    machine._reg_zGPR = gpr
    return d["f"](machine)


def update_inplace(block, index, value):
    lst = block.emit(GlobalRead, "zGPR", [], GPR)
    lst = block.emit(Cast, "$cast", [lst], Vec(BV64))
    block.emit(
        Operation, "@helper_vector_update_inplace_o_i_o",
        [lst, MachineIntConstant(index), value], Unit())


def read(block, index):
    lst = block.emit(GlobalRead, "zGPR", [], GPR)
    lst = block.emit(Cast, "$cast", [lst], Vec(BV64))
    return block.emit(
        Operation, "@vector_access_o_i", [lst, MachineIntConstant(index)], BV64)


def test_vector_read_stays_before_inplace_update():
    # let old = GPR[2]; GPR[2] = 17; return old
    block = Block()
    old = read(block, 2)
    update_inplace(block, 2, SmallBitVectorConstant(17, BV64))
    block.next = Return(old)
    gpr = [r_uint(i) for i in range(4)]
    assert emit_and_run(Graph("f", [], block), gpr) == 2
    assert gpr == [0, 1, 17, 3]


def test_vector_read_restore():
    # save an element, change it, restore it
    block = Block()
    old = read(block, 2)
    update_inplace(block, 2, SmallBitVectorConstant(17, BV64))
    update_inplace(block, 2, old)
    block.next = Return(UnitConstant.UNIT)
    gpr = [r_uint(i) for i in range(4)]
    emit_and_run(Graph("f", [], block), gpr)
    assert gpr == [0, 1, 2, 3]


def test_fallback_to_call_with_single_use_argument():
    # the bounds aren't constant, so the call to supportcode is generated. its
    # argument is an expression that is used only once
    block = Block()
    n = block.emit(Operation, "@vector_access_bv_i",
                   [SmallBitVectorConstant(2, BV64), MachineIntConstant(1)],
                   SmallFixedBitVector(1))
    high = block.emit(Operation, "@unsigned_bv", [n, MachineIntConstant(1)],
                      MachineInt())
    inner = block.emit(
        Operation, "@xor_vec_bv_bv",
        [SmallBitVectorConstant(0xf0, BV64), SmallBitVectorConstant(0x3, BV64)],
        BV64)
    res = block.emit(Operation, "@vector_subrange_fixed_bv_i_i",
                     [inner, high, MachineIntConstant(0)], BV64)
    block.next = Return(res)
    assert emit_and_run(Graph("f", [], block), [r_uint(0)] * 4) == 0x3


def test_sail_errors_are_prebuilt():
    s = Argument("s", String())
    x = Argument("x", MachineInt())
    codegen = Codegen()

    def emit(graph, *args):
        with codegen.emit_indent("def %s(%s):" % (graph.name, ", ".join(args))):
            emit_function_code(graph, None, codegen)

    for name in ["f", "g"]:
        block = Block()
        block.operations.append(RangeCheck(x, 0, 10, "wrong 'x'"))
        block.next = Raise(StringConstant("end"))
        emit(Graph(name, [x], block), "x")
    block = Block()
    block.next = Raise(s)
    emit(Graph("h", [s], block), "s")
    d = {"supportcode": supportcode}
    exec "\n".join(codegen.declarations + codegen.code) in d

    def error(name, arg):
        with pytest.raises(supportcode.SailError) as info:
            d[name](arg)
        return info.value

    assert error("f", 11).msg == "wrong 'x'"
    assert error("f", 1).msg == "end"
    assert error("f", 11) is error("g", 11)
    assert error("f", 1) is error("g", 1)
    # not a constant message
    assert error("h", "abc").msg == "abc"
