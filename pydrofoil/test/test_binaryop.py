from rpython.tool.pairtype import pair

from pydrofoil import binaryop, types


def test_convert_fvec():
    generic = types.FVec(4, types.GenericBitVector())
    small = types.FVec(4, types.SmallFixedBitVector(32))
    res = pair(generic, small).convert("a", None)
    assert res == "[x.touint(32) for x in a]"
    res = pair(small, generic).convert("a", None)
    assert res == "[bitvector.from_ruint(32, x) for x in a]"
    assert pair(small, small).convert("a", None) == "a"
