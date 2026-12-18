import os
import pytest

from rpython.rlib.rarithmetic import r_uint

from x86 import supportcodex86
from x86.supportcodex86 import (RAX, RCX, RDX, RBX, RSP, RUN_LIMIT, RUN_HALTED,
        RUN_FAULTED)

CODE = r_uint(0x10000)
M64 = 2 ** 64 - 1


@pytest.fixture(scope='session')
def x86main():
    from x86.targetx86 import make_code
    # regenerating takes more than a minute
    return make_code(regen=not os.getenv("PYDROFOIL_NO_X86_REGEN"))


@pytest.fixture
def machine(x86main):
    machine = x86main._machinecls()
    machine.init_long_mode()
    return machine


def run(machine, code, limit=1000, **regs):
    for name, value in regs.items():
        index = supportcodex86.REGISTER_NAMES.index(name)
        machine._reg_zGPR[index] = r_uint(value)
    machine.load_code(CODE, code)
    machine._reg_zRIP = CODE
    return machine.run(limit)


# memory, does not need the generated code

class FakeMachine(object):
    def __init__(self):
        self.g = supportcodex86.Globals()


@pytest.mark.parametrize("numbytes", [1, 2, 3, 4, 8, 10, 16, 32, 64, 108])
@pytest.mark.parametrize("addr", [0x1000, 0x1003, 0xffffd])
def test_memory_roundtrip(numbytes, addr):
    from rpython.rlib.rbigint import rbigint
    from pydrofoil import bitvector
    m = FakeMachine()
    value = int("".join("%02x" % (i + 1) for i in range(numbytes)), 16)
    bits = numbytes * 8
    n = bitvector.Integer.fromint(bits)
    data = bitvector.from_bigint(bits, rbigint.fromlong(value))
    supportcodex86.x86_write_mem(m, r_uint(addr), n, data)
    # little endian: the last byte of the number is at the lowest address
    assert supportcodex86.phys_read(m, r_uint(addr), 1) == numbytes
    res = supportcodex86.x86_read_mem(m, r_uint(addr), n)
    assert res.size() == bits
    assert res.tobigint().tolong() == value


def test_memory_outside_of_ram():
    m = FakeMachine()
    end = m.g.ram_size
    supportcodex86.phys_write(m, end - 2, 4, r_uint(0x11223344))
    assert supportcodex86.phys_read(m, end - 2, 4) == 0xffff3344
    assert supportcodex86.phys_read(m, end, 8) == M64
    assert supportcodex86.phys_read(m, r_uint(M64 - 3), 8) == 0x00000000ffffffff


# instructions

def test_hlt(machine):
    assert run(machine, "\xf4") == RUN_HALTED
    assert machine._reg_zRIP == CODE + 1


def test_mov_add(machine):
    # mov rax, 0x1122334455667788; mov ebx, 1; add rax, rbx; hlt
    code = "\x48\xb8\x88\x77\x66\x55\x44\x33\x22\x11\xbb\x01\x00\x00\x00\x48\x01\xd8\xf4"
    assert run(machine, code) == RUN_HALTED
    assert machine._reg_zGPR[RAX] == 0x1122334455667789
    assert machine.instruction_count == 4


def test_loop(machine):
    # mov ecx, 100; xor eax, eax; l: add rax, rcx; dec rcx; jnz l; hlt
    code = "\xb9\x64\x00\x00\x00\x31\xc0\x48\x01\xc8\x48\xff\xc9\x75\xf8\xf4"
    assert run(machine, code) == RUN_HALTED
    assert machine._reg_zGPR[RAX] == 5050
    assert machine._reg_zGPR[RCX] == 0
    assert machine.instruction_count == 303


def test_limit(machine):
    assert run(machine, "\xeb\xfe", limit=10) == RUN_LIMIT # jmp to self
    assert machine.instruction_count == 10


def test_push_pop_memory(machine):
    # push rax; pop rbx; mov [0x20000], rbx; mov rdx, [0x20000]; hlt
    code = ("\x50\x5b\x48\x89\x1c\x25\x00\x00\x02\x00"
            "\x48\x8b\x14\x25\x00\x00\x02\x00\xf4")
    assert run(machine, code, rax=0xdeadbeefcafebabe) == RUN_HALTED
    assert machine._reg_zGPR[RDX] == 0xdeadbeefcafebabe
    assert machine._reg_zGPR[RSP] == 0x80000
    assert supportcodex86.phys_read(machine, r_uint(0x20000), 8) == 0xdeadbeefcafebabe


def test_page_crossing(machine):
    # mov [0x20ffd], rax; mov rbx, [0x20ffd]; hlt
    code = "\x48\x89\x04\x25\xfd\x0f\x02\x00\x48\x8b\x1c\x25\xfd\x0f\x02\x00\xf4"
    assert run(machine, code, rax=0x0123456789abcdef) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 0x0123456789abcdef


def test_page_fault(machine):
    # mov rax, [0x40000000], which is not mapped
    assert run(machine, "\x48\x8b\x04\x25\x00\x00\x00\x40\xf4") == RUN_FAULTED
    assert machine._reg_zfault_vector == 14
    assert machine._reg_zCR2 == 0x40000000
    assert machine._reg_zRIP == CODE


def test_undefined_instruction(machine):
    assert run(machine, "\x0f\x0b") == RUN_FAULTED # ud2
    assert machine._reg_zfault_vector == 6


@pytest.mark.parametrize("high, low, divisor", [
    # from test-basic.cpp in sail-x86
    (0xafe1f3ed928c2ab1, 0x08d23fba8f3254e1, 0xb0a526350a0b27ea),
    (0xfffffffffffffffe, 0xffffffffffffffff, 0xffffffffffffffff),
    (0x8000000000000000, 0, 0xffffffffffffffff),
    (0, 0xffffffffffffffff, 1),
    (1, 0, 3),
    (0xffffffffffffffff, 0xffffffffffffffff, 1),
    (0x7fffffffffffffff, 0, 1),
    (1, 0, 0),
])
def test_div64(machine, high, low, divisor):
    res = run(machine, "\x48\xf7\xf1\xf4", rax=low, rcx=divisor, rdx=high)
    if divisor == 0 or high >= divisor:
        assert res == RUN_FAULTED
        assert machine._reg_zfault_vector == 0
        assert machine._reg_zRIP == CODE
        assert machine._reg_zGPR[RAX] == low
        assert machine._reg_zGPR[RDX] == high
    else:
        assert res == RUN_HALTED
        dividend = (high << 64) | low
        assert machine._reg_zGPR[RAX] == dividend // divisor
        assert machine._reg_zGPR[RDX] == dividend % divisor


def test_sse_integer(machine):
    # movq xmm0, rax; movq xmm1, rbx; paddq xmm0, xmm1; punpcklqdq xmm0, xmm0;
    # movups [0x20000], xmm0; hlt
    code = ("\x66\x48\x0f\x6e\xc0\x66\x48\x0f\x6e\xcb\x66\x0f\xd4\xc1"
            "\x66\x0f\x6c\xc0\x0f\x11\x04\x25\x00\x00\x02\x00\xf4")
    assert run(machine, code, rax=M64, rbx=6) == RUN_HALTED
    assert supportcodex86.phys_read(machine, r_uint(0x20000), 8) == 5
    assert supportcodex86.phys_read(machine, r_uint(0x20008), 8) == 5


def test_main(x86main, tmpdir, capsys):
    f = tmpdir.join("code.bin")
    f.write("\xb8\x2a\x00\x00\x00\xf4", mode="wb") # mov eax, 42; hlt
    assert x86main(["pydrofoil-x86", str(f)]) == 0
    out, _ = capsys.readouterr()
    assert "HALTED" in out
    assert "rax 0x2a" in out
