from rpython.rlib.rarithmetic import r_uint

from riscvnew import supportcoderiscvnew as supportcode


class FakeMachine(object):
    def __init__(self):
        self.g = supportcode.Globals()


def test_softfloat_tuples():
    m = FakeMachine()
    one, half = r_uint(0b0011110000000000), r_uint(0b0011100000000000)
    assert supportcode.softfloat_f16add(m, r_uint(0), one, half) == (
        0, 0b0011111000000000)
    assert supportcode.softfloat_f16eq(m, half, half) == (0, True)
    assert supportcode.softfloat_f16lt(m, one, half) == (0, False)
    # 1 / 3 is inexact
    flags, res = supportcode.softfloat_f64div(
        m, r_uint(0), r_uint(0x3FF0000000000000), r_uint(0x4008000000000000))
    assert flags == 1
    assert res == 0x3FD5555555555555
    flags, res = supportcode.softfloat_i64tof64(m, r_uint(0), r_uint(3))
    assert (flags, res) == (0, 0x4008000000000000)


def test_softfloat_roundtoint():
    m = FakeMachine()
    two_and_a_half = r_uint(0x40200000)
    # round to nearest even, exact: inexact flag
    assert supportcode.softfloat_f32roundToInt(
        m, r_uint(0), two_and_a_half, True) == (1, 0x40000000)
    assert supportcode.softfloat_f32roundToInt(
        m, r_uint(0), two_and_a_half, False) == (0, 0x40000000)
    # round up
    assert supportcode.softfloat_f32roundToInt(
        m, r_uint(3), two_and_a_half, False) == (0, 0x40400000)


def test_softfloat_bf16():
    m = FakeMachine()
    assert supportcode.softfloat_f32tobf16(m, r_uint(0), r_uint(0x3F800000)) == (
        0, 0x3F80)
    flags, res = supportcode.softfloat_f32tobf16(
        m, r_uint(0), r_uint(0x3F800001))
    assert (flags, res) == (1, 0x3F80)


def test_reservations():
    m = FakeMachine()
    g = m.g
    assert not supportcode.valid_reservation(m, ())
    supportcode.load_reservation(m, r_uint(0x1004), 4)
    assert supportcode.valid_reservation(m, ())
    # the reservation set is 8 bytes by default
    assert supportcode.match_reservation(m, r_uint(0x1000))
    assert not supportcode.match_reservation(m, r_uint(0x1008))
    g.reservation_require_exact_addr = True
    assert not supportcode.match_reservation(m, r_uint(0x1000))
    assert supportcode.match_reservation(m, r_uint(0x1004))
    supportcode.cancel_reservation(m, ())
    assert not supportcode.match_reservation(m, r_uint(0x1004))
