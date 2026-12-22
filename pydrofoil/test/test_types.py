from pydrofoil import types

def test_unique():
    assert types.SmallFixedBitVector(6).width == 6
    assert types.SmallFixedBitVector(6) is types.SmallFixedBitVector(6)

def test_sail_repr():
    assert types.SmallFixedBitVector(6).sail_repr() == "bits(6)"
    assert types.BigFixedBitVector(100).sail_repr() == "bits(100)"


def test_uninitialized_value_vectors():
    from pydrofoil.types import Vec, FVec, List, Int
    # a string would make the annotator unify a list with a string
    assert Vec(Int()).uninitialized_value == "None"
    assert FVec(4, Int()).uninitialized_value == "None"
    assert List(Int()).uninitialized_value == "None"
