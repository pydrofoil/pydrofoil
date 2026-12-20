from arm.merge_bit_patterns import rewrite


def test_rewrite():
    assert rewrite("f(pc, [_, bitzero, bitone, _, _])") == (
        "f(pc, ((_ : bits(1)) @ 0b01 @ (_ : bits(2))))")
    assert rewrite("[bitone, _ ,_] @ 0x0 @ _") == (
        "(0b1 @ (_ : bits(2))) @ 0x0 @ _")
    assert rewrite("[bitone, bitzero]") == "0b10"


def test_rewrite_leaves_other_code_alone():
    for code in ["[x, bitone]", "x[_]", "[bitone]", "R[0]", "(_, _)"]:
        assert rewrite(code) == code
