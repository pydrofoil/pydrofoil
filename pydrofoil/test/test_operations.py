import pytest
from hypothesis import given, strategies

from rpython.rlib.rarithmetic import r_uint

from pydrofoil import supportcode, types, operations

MASK = 2 ** 64 - 1
bits = strategies.integers(0, MASK)


def check(name, *args):
    """The generated expression must do the same as the supportcode function.
    ints are constant arguments, r_uints are passed as variables."""
    typ = types.SmallFixedBitVector(64)
    meth = getattr(typ, "make_op_code_special_" + name)
    d = {"r_uint": r_uint}
    sargs = []
    for i, arg in enumerate(args):
        if isinstance(arg, r_uint):
            d["a%s" % i] = arg
            sargs.append("a%s" % i)
        else:
            sargs.append(str(arg))
    code = meth(None, sargs, None, None)
    assert "supportcode" not in code
    res = eval(code, d)
    expected = getattr(supportcode, name)(None, *args)
    assert type(res) is type(expected)
    assert res == expected


@given(bits, bits)
def test_binary(a, b):
    for x, y in [(a, b), (a, a)]:
        for name in "eq_bits neq_bits and_vec or_vec xor_vec".split():
            check(name + "_bv_bv", r_uint(x), r_uint(y))


@given(bits, strategies.data())
def test_subrange(a, data):
    low = data.draw(strategies.integers(0, 63))
    high = data.draw(strategies.integers(low, 63))
    width = high - low + 1
    check("vector_subrange_fixed_bv_i_i", r_uint(a), high, low)
    check("slice_fixed_bv_i_i", r_uint(a), low, width)
    new = data.draw(strategies.integers(0, 2 ** width - 1))
    check(
        "vector_update_subrange_fixed_bv_i_i_bv",
        r_uint(a), high, low, r_uint(new),
    )


@given(bits, strategies.integers(0, 63), strategies.data())
def test_concat(a, width, data):
    b = data.draw(strategies.integers(0, 2 ** width - 1))
    check(
        "bitvector_concat_bv_bv",
        r_uint(a & (MASK >> width)), width, r_uint(b),
    )


def test_fallback():
    typ = types.SmallFixedBitVector(64)
    for sargs in [("a", "b", "0"), ("a", "64", "0"), ("a", "2", "x"), ("a", "2", "3")]:
        assert (
            typ.make_op_code_special_vector_subrange_fixed_bv_i_i(
                None, sargs, None, None
            )
            is None
        )
    for sargs in [("a", "1", "b"), ("a", "0", "0"), ("a", "0", "65"), ("a", "64", "1")]:
        assert (
            typ.make_op_code_special_slice_fixed_bv_i_i(None, sargs, None, None)
            is None
        )
