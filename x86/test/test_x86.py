import math
import os
import struct
import pytest

from rpython.rlib.rarithmetic import r_uint

from x86 import supportcodex86
from x86.supportcodex86 import (RAX, RCX, RDX, RBX, RSP, RUN_LIMIT, RUN_HALTED,
        RUN_FAULTED)

CODE = r_uint(0x10000)
M64 = 2 ** 64 - 1
RAM_SIZE = 16 * 1024 * 1024 # small, because the tests create many machines


@pytest.fixture(scope='session')
def x86main():
    from x86.targetx86 import make_code
    # regenerating takes more than a minute
    return make_code(regen=not os.getenv("PYDROFOIL_NO_X86_REGEN"))


@pytest.fixture
def machine(x86main):
    machine = x86main._machinecls(RAM_SIZE)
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
        self.g = supportcodex86.Globals(RAM_SIZE)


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
    supportcodex86.phys_write(m, end, 4, r_uint(0x11223344))
    assert supportcodex86.phys_read(m, end, 8) == M64


def test_tlb(x86main):
    from x86.generated import outx86
    m = FakeMachine()
    none = outx86.Union_zoptionzIbzK_zNonezIbzK.singleton
    addr = r_uint(0xffff800000123456)
    lookup = supportcodex86.x86_tlb_lookup
    assert lookup(m, addr, False) is none
    supportcodex86.x86_tlb_insert(m, addr, r_uint(0x42456), False)
    assert lookup(m, addr + 1, False).a.touint() == 0x42457
    assert lookup(m, addr, True) is none # only valid for reads
    assert lookup(m, addr + 0x1000, False) is none
    assert lookup(m, addr + 0x400000, False) is none # same index
    supportcodex86.x86_tlb_insert(m, addr, r_uint(0x42456), True)
    assert lookup(m, addr, True).a.touint() == 0x42456
    assert lookup(m, addr, False).a.touint() == 0x42456
    supportcodex86.x86_tlb_flush(m, ())
    assert lookup(m, addr, False) is none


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


def test_page_fault_restores_rsp(machine):
    # pop [rax] changes rsp before the write that faults
    machine._reg_zGPR[RSP] = r_uint(0x20000)
    assert run(machine, "\x8f\x00", rax=0x40000000) == RUN_FAULTED
    assert machine._reg_zfault_vector == 14
    assert machine._reg_zGPR[RSP] == 0x20000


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


def test_rdrand_rdseed(machine):
    # the externs return a tuple (value, carry flag)
    # rdrand rax; setc bl; rdseed rcx; setc dl; hlt
    code = ("\x48\x0f\xc7\xf0\x0f\x92\xc3"
            "\x48\x0f\xc7\xf9\x0f\x92\xc2\xf4")
    assert run(machine, code, rbx=0, rdx=0) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 1
    assert machine._reg_zGPR[RDX] == 1


def test_sse_integer(machine):
    # movq xmm0, rax; movq xmm1, rbx; paddq xmm0, xmm1; punpcklqdq xmm0, xmm0;
    # movups [0x20000], xmm0; hlt
    code = ("\x66\x48\x0f\x6e\xc0\x66\x48\x0f\x6e\xcb\x66\x0f\xd4\xc1"
            "\x66\x0f\x6c\xc0\x0f\x11\x04\x25\x00\x00\x02\x00\xf4")
    assert run(machine, code, rax=M64, rbx=6) == RUN_HALTED
    assert supportcodex86.phys_read(machine, r_uint(0x20000), 8) == 5
    assert supportcodex86.phys_read(machine, r_uint(0x20008), 8) == 5


def test_sse_double(machine):
    # movq xmm0, rax; movq xmm1, rbx; addsd xmm0, xmm1; movq rcx, xmm0; hlt
    code = ("\x66\x48\x0f\x6e\xc0\x66\x48\x0f\x6e\xcb\xf2\x0f\x58\xc1"
            "\x66\x48\x0f\x7e\xc1\xf4")
    assert run(machine, code, rax=0x3ff8000000000000, # 1.5
               rbx=0x4002000000000000) == RUN_HALTED # 2.25
    assert machine._reg_zGPR[RCX] == 0x400e000000000000 # 3.75


@pytest.mark.parametrize("a, b, zf, cf", [
    (0x3ff0000000000000, 0x4000000000000000, 0, 1), # 1.0 < 2.0
    (0x4000000000000000, 0x3ff0000000000000, 0, 0),
    (0x3ff0000000000000, 0x3ff0000000000000, 1, 0),
    (0x7ff8000000000000, 0x3ff0000000000000, 1, 1), # nan
])
def test_sse_compare(machine, a, b, zf, cf):
    # movq xmm0, rax; movq xmm1, rbx; ucomisd xmm0, xmm1; setz cl; setc dl; hlt
    code = ("\x66\x48\x0f\x6e\xc0\x66\x48\x0f\x6e\xcb\x66\x0f\x2e\xc1"
            "\x0f\x94\xc1\x0f\x92\xc2\xf4")
    assert run(machine, code, rax=a, rbx=b) == RUN_HALTED
    assert machine._reg_zGPR[RCX] == zf
    assert machine._reg_zGPR[RDX] == cf


def test_x87(machine):
    # fninit; fldpi; fld1; faddp; fstp qword [0x20000]; hlt
    code = "\xdb\xe3\xd9\xeb\xd9\xe8\xde\xc1\xdd\x1c\x25\x00\x00\x02\x00\xf4"
    assert run(machine, code) == RUN_HALTED
    res = supportcodex86.phys_read(machine, r_uint(0x20000), 8)
    assert struct.unpack("d", struct.pack("Q", res))[0] == math.pi + 1


# real mode, devices

def test_reset_vector(x86main):
    machine = x86main._machinecls(RAM_SIZE)
    rom = ["\xf4"] * 0x10000
    # at f000:0000: mov ax, 0x1234; mov [0x600], ax; hlt
    rom[:7] = "\xb8\x34\x12\xa3\x00\x06\xf4"
    rom[0xfff0:0xfff5] = "\xea\x00\x00\x00\xf0" # jmp 0xf000:0
    machine.load_bios("".join(rom))
    machine.init_bios()
    assert machine.run(100) == RUN_HALTED
    assert supportcodex86.phys_read(machine, r_uint(0x600), 2) == 0x1234
    assert machine._reg_zSegCache[supportcodex86.SEG_CS].zseg_base == 0xf0000
    assert machine.instruction_count == 4


def test_real_mode_far_call(x86main):
    machine = x86main._machinecls(RAM_SIZE)
    rom = ["\xf4"] * 0x10000
    # push 0xf000; push 0x100; lcall [esp]; hlt
    code = "\x68\x00\xf0\x68\x00\x01\x67\xff\x1c\x24\xf4"
    rom[:len(code)] = code
    rom[0x100:0x104] = "\xb3\x42\xcb\xf4" # mov bl, 0x42; lret
    rom[0xfff0:0xfff5] = "\xea\x00\x00\x00\xf0" # jmp 0xf000:0
    machine.load_bios("".join(rom))
    machine.init_bios()
    machine._reg_zGPR[RSP] = r_uint(0x7000)
    assert machine.run(100) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 0x42
    assert machine._reg_zRIP == len(code)


def test_timer_interrupt(x86main):
    machine = x86main._machinecls(RAM_SIZE)
    rom = ["\xf4"] * 0x10000
    code = (
        "\x31\xc0\x8e\xd8\x8e\xd0\xbc\x00\x70" # ax = ds = ss = 0, sp = 0x7000
        "\xc7\x06\x20\x00\x00\x01" # mov word [0x20], 0x100
        "\xc7\x06\x22\x00\x00\xf0" # mov word [0x22], 0xf000
        "\xb0\x11\xe6\x20\xb0\x08\xe6\x21" # PIC: ICW1, ICW2 (vector 8)
        "\xb0\x04\xe6\x21\xb0\x01\xe6\x21" # ICW3, ICW4
        "\xb0\xfe\xe6\x21" # only enable IRQ 0
        "\xb0\x34\xe6\x43\xb0\x00\xe6\x40\xb0\x10\xe6\x40" # PIT: 0x1000
        "\xfb\xf4" # sti; hlt
        "\xfa\xf4" # cli; hlt
    )
    rom[:len(code)] = code
    rom[0x100:0x106] = "\xbb\x42\x00\xcf\xf4\xf4" # mov bx, 0x42; iret
    rom[0xfff0:0xfff5] = "\xea\x00\x00\x00\xf0" # jmp 0xf000:0
    machine.load_bios("".join(rom))
    machine.init_bios()
    assert machine.run(1000) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 0x42
    assert machine._reg_zRIP == len(code)


def test_main(x86main, tmpdir, capsys):
    f = tmpdir.join("code.bin")
    f.write("\xb8\x2a\x00\x00\x00\xf4", mode="wb") # mov eax, 42; hlt
    assert x86main(["pydrofoil-x86", str(f)]) == 0
    out, _ = capsys.readouterr()
    assert "HALTED" in out
    assert "rax 0x2a" in out


# keeping track of code in memory

def test_fetch_marks_code(machine, monkeypatch):
    # only the JIT needs to know which words contain code
    monkeypatch.setattr(supportcodex86.jit, "we_are_jitted", lambda: True)
    from pydrofoil import mem
    ram = machine.g.ram
    version = ram.version
    # mov [0x20000], rax; hlt
    code = "\x48\xa3\x00\x00\x02\x00\x00\x00\x00\x00\xf4"
    assert run(machine, code, rax=1) == RUN_HALTED
    assert ram.status[0x10000 >> 3] == mem.MEM_STATUS_IMMUTABLE
    assert ram.status[0x10008 >> 3] == mem.MEM_STATUS_IMMUTABLE
    assert ram.status[0x10010 >> 3] == mem.MEM_STATUS_NORMAL
    assert ram.status[0x20000 >> 3] == mem.MEM_STATUS_NORMAL
    assert ram.version is version


def test_write_to_code(machine, monkeypatch):
    # only the JIT needs to know which words contain code
    monkeypatch.setattr(supportcodex86.jit, "we_are_jitted", lambda: True)
    from pydrofoil import mem
    ram = machine.g.ram
    assert run(machine, "\x90" * 23 + "\xf4") == RUN_HALTED
    version = ram.version
    # the same value again
    supportcodex86.phys_write(machine, CODE + 8, 4, r_uint(0x90909090))
    assert ram.version is version
    # a write that is not aligned, to two words
    supportcodex86.phys_write(machine, CODE + 6, 4, r_uint(0x90909091))
    assert ram.version is not version
    assert ram.status[0x10000 >> 3] == mem.MEM_STATUS_MUTABLE
    assert ram.status[0x10008 >> 3] == mem.MEM_STATUS_MUTABLE
    assert ram.status[0x10010 >> 3] == mem.MEM_STATUS_IMMUTABLE


def test_self_modifying_code(machine):
    # l: mov eax, 1; add ebx, eax; mov byte [rip+l+1], 2; dec ecx; jnz l; hlt
    code = ("\xb8\x01\x00\x00\x00\x01\xc3\xc6\x05\xf3\xff\xff\xff\x02"
            "\xff\xc9\x75\xee\xf4")
    assert run(machine, code, rbx=0, rcx=3) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 1 + 2 + 2


def test_tsc_is_exact(machine):
    # rdtsc; mov ebx, eax; nop; nop; rdtsc; hlt
    assert run(machine, "\x0f\x31\x89\xc3\x90\x90\x0f\x31\xf4") == RUN_HALTED
    # 1000 cycles per instruction
    assert machine._reg_zGPR[RAX] - machine._reg_zGPR[RBX] == 4000

def test_eval_cc(machine):
    # compare our version with the one from the model
    model_eval_cc, = [t[2] for t in machine._all_functions
                      if t[0] == "func_zeval_cc"]
    assert supportcodex86.outx86.func_zeval_cc is supportcodex86.eval_cc
    assert model_eval_cc is not supportcodex86.eval_cc
    for flags in range(32):
        machine._reg_zCF = r_uint(flags & 1)
        machine._reg_zPF = r_uint((flags >> 1) & 1)
        machine._reg_zZF = r_uint((flags >> 2) & 1)
        machine._reg_zSF = r_uint((flags >> 3) & 1)
        machine._reg_zOF = r_uint((flags >> 4) & 1)
        for cc in range(16):
            assert supportcodex86.eval_cc(machine, cc) == model_eval_cc(machine, cc)


def test_init_linux(x86main):
    machine = x86main._machinecls(RAM_SIZE)
    kernel = ["\x00"] * 0x600
    kernel[0x1f1] = "\x01" # setup_sects
    # cs:0 is at 0x200: jmp to 0x270; the header; code
    kernel[0x200:0x206] = "\xeb\x6eHdrS"
    kernel[0x206:0x208] = "\x0f\x02"
    kernel[0x211] = "\x01" # LOAD_HIGH
    code = (
        "\xcd\x10" # int 0x10, returns immediately
        "\x66\xa1\x18\x02" # mov eax, [0x218] (initrd address)
        "\x66\x8b\x1e\x1c\x02" # mov ebx, [0x21c] (initrd size)
        "\x66\x8b\x0e\x28\x02" # mov ecx, [0x228] (command line)
        "\xfa\xf4" # cli; hlt
    )
    kernel[0x270:0x270 + len(code)] = code
    kernel[0x400:0x404] = "ABCD"
    machine.init_linux("".join(kernel), "a=b", "initrd")
    assert machine.run(1000) == RUN_HALTED
    gpr = machine._reg_zGPR
    assert gpr[RAX] & 0xfff == 0
    assert RAM_SIZE - 0x2000 < gpr[RAX] < RAM_SIZE
    assert gpr[RBX] == 6
    assert supportcodex86.phys_read(machine, gpr[RAX], 4) == struct.unpack("<I", "init")[0]
    assert supportcodex86.phys_read(machine, gpr[RCX], 4) == struct.unpack("<I", "a=b\x00")[0]
    assert supportcodex86.phys_read(machine, r_uint(0x100000), 4) == struct.unpack("<I", "ABCD")[0]
    with pytest.raises(ValueError):
        machine.init_linux("\x00" * 0x600, "", "")
    with pytest.raises(ValueError):
        machine.init_linux("".join(kernel), "", "a" * RAM_SIZE)


@pytest.mark.parametrize("value", [1, 2, 8, 12, 0x80000000, 2**63, 2**64 - 1])
def test_bsr_bsf(machine, value):
    # bsr rcx, rdx; bsf rbx, rdx; hlt
    code = "\x48\x0f\xbd\xca\x48\x0f\xbc\xda\xf4"
    assert run(machine, code, rcx=99, rbx=99, rdx=value) == RUN_HALTED
    assert machine._reg_zGPR[RCX] == value.bit_length() - 1
    assert machine._reg_zGPR[RBX] == (value & -value).bit_length() - 1


def test_bsr_bsf_zero(machine):
    # the destination is unchanged if the source is zero
    code = "\x48\x0f\xbd\xca\x48\x0f\xbc\xda\xf4"
    assert run(machine, code, rcx=98, rbx=99, rdx=0) == RUN_HALTED
    assert machine._reg_zGPR[RCX] == 98
    assert machine._reg_zGPR[RBX] == 99


@pytest.mark.parametrize("prefix", ["\x66", "\xf3"]) # movdqa, movdqu
def test_page_fault_128_bit_read(machine, prefix):
    # movdqa/movdqu xmm0, [rbx]
    run(machine, prefix + "\x0f\x6f\x03", limit=1, rbx=0x40000000)
    assert machine._reg_zCR2 == 0x40000000


@pytest.mark.parametrize("vector_length", [0, 1, 2])
@pytest.mark.parametrize("elem_bytes, p1", [
    (1, "\x7f"), (2, "\xff"), (4, "\x7e"), (8, "\xfe")])
def test_avx512_masked_store(machine, elem_bytes, p1, vector_length):
    from rpython.rlib.rbigint import rbigint
    from pydrofoil import bitvector
    numbytes = 16 << vector_length
    addr = 0x20000
    machine._reg_zCR4 |= r_uint(1 << 18) # OSXSAVE
    machine._reg_zXCR0 = r_uint(0xe7) # x87, SSE, AVX, AVX-512
    old = "\xcc" * 64
    new = "".join([chr(i + 1) for i in range(64)])
    machine.load_code(addr, old)
    machine._reg_zZMM[0] = bitvector.from_bigint(
        512, rbigint.fromlong(int(new[::-1].encode("hex"), 16)))
    mask = 0x5555555555555555 # every second element
    machine._reg_zKREG[1] = r_uint(mask)
    # vmovdqu8/16/32/64 [rbx] {k1}, xmm0/ymm0/zmm0; hlt
    # p1 is the W bit and the mandatory prefix (F2 for bytes and words, F3 else)
    p2 = chr(0x08 | (vector_length << 5) | 1)
    code = "\x62\xf1" + p1 + p2 + "\x7f\x03\xf4"
    assert run(machine, code, rbx=addr) == RUN_HALTED
    expected = "".join([
        new[i] if i < numbytes and (mask >> (i // elem_bytes)) & 1 else old[i]
        for i in range(64)])
    result = "".join([
        chr(int(supportcodex86.phys_read(machine, r_uint(addr + i), 1)))
        for i in range(64)])
    assert result == expected


@pytest.mark.parametrize("code", [
    "\xf3\xa4", "\xa4", "\xf3\x48\xa5", # rep movsb, movsb, rep movsq
    "\xf3\xaa", "\xaa", "\xf3\x48\xab", # rep stosb, stosb, rep stosq
])
def test_page_fault_string_instruction(machine, code):
    # the registers have to be unchanged if the write faults, the OS restarts
    # the instruction
    run(machine, code + "\xf4", rcx=8, rsi=0x20000, rdi=0x40000000)
    assert machine._reg_zfault_vector == 14
    assert machine._reg_zCR2 == 0x40000000
    for name, value in [("rcx", 8), ("rsi", 0x20000), ("rdi", 0x40000000)]:
        index = supportcodex86.REGISTER_NAMES.index(name)
        assert machine._reg_zGPR[index] == value


def test_option_register_is_packed(machine):
    # registers of type option(%bv) are stored in three fields
    from rpython.rlib.rbigint import rbigint
    from pydrofoil import bitvector
    option = supportcodex86.outx86.Union_zoptionzIbzK
    some = supportcodex86.outx86.Union_zoptionzIbzK_zSomezIbzK
    none = supportcodex86.outx86.Union_zoptionzIbzK_zNonezIbzK
    for size, value in [(64, 5), (64, 2**64 - 1), (80, 3), (80, 2**79)]:
        res = option.unpack_option(
            *some(bitvector.from_bigint(size, rbigint.fromlong(value))).pack_option())
        assert some.convert(res).size() == size
        assert some.convert(res).tolong() == value
    assert none.check_variant(option.unpack_option(*none.singleton.pack_option()))
    run(machine, "\xeb\x10", limit=1) # jmp +0x10
    assert machine._reg_znext_rip_width == 64
    assert machine._reg_znext_rip_val == machine._reg_zRIP == CODE + 0x12
    run(machine, "\x90", limit=1) # nop
    assert machine._reg_znext_rip_width == -1
    assert machine._reg_zRIP == CODE + 1


def test_fetch_after_remapping(machine):
    # the code changes the mapping of the page that it is on. that has an effect
    # after the invlpg
    page = 0x600000
    entry = 0x3000 + (page >> 21) * 8
    old = supportcodex86.phys_read(machine, r_uint(entry), 8)
    # mov [0x3018], rax; invlpg [rdi]; inc/dec ebx; hlt
    assert entry == 0x3018
    prefix = "\x48\x89\x04\x25\x18\x30\x00\x00\x0f\x01\x3f"
    machine.load_code(r_uint(page), prefix + "\xff\xc3\xf4")
    machine.load_code(r_uint(page + 0x200000), prefix + "\xff\xcb\xf4")
    # jmp rdi
    assert run(machine, "\xff\xe7", rax=int(old) + 0x200000, rbx=10,
               rdi=page) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 9


def test_fetch_page_is_forgotten(machine):
    g = machine.g
    run(machine, "\x90\x90", limit=2)
    page = CODE >> 12
    assert g.fetch_page == page
    assert g.fetch_base == CODE
    # another page with the same index
    other = (page + supportcodex86.TLB_SIZE) << 12
    supportcodex86.x86_tlb_insert(machine, other + 0x1000, other, False)
    assert g.fetch_page == page
    supportcodex86.x86_tlb_insert(machine, other, other, False)
    assert g.fetch_page == supportcodex86.NO_PAGE
    run(machine, "\x90\x90", limit=2)
    assert g.fetch_page == page
    supportcodex86.x86_tlb_flush(machine, ())
    assert g.fetch_page == supportcodex86.NO_PAGE


def test_self_modifying_code(machine):
    # mov byte [rip+1], 0x42; mov bl, 0; hlt
    code = "\xc6\x05\x01\x00\x00\x00\x42\xb3\x00\xf4"
    assert run(machine, code) == RUN_HALTED
    assert machine._reg_zGPR[RBX] == 0x42


def test_instruction_too_long(machine):
    run(machine, "\x66" * 14 + "\x90\xf4", limit=1)
    assert machine._reg_zRIP == CODE + 15
    run(machine, "\x66" * 15 + "\x90\xf4", limit=1)
    assert machine._reg_zfault_vector == 13


# vector functions that replace those of the model

def random_vector(rnd, size, bytes=None):
    from rpython.rlib.rbigint import rbigint
    from pydrofoil import bitvector
    value = 0
    for i in range(size // 8):
        byte = rnd.choice(bytes) if bytes else rnd.randrange(256)
        value = value << 8 | byte
    return bitvector.from_bigint(size, rbigint.fromlong(value))


@pytest.mark.parametrize("size", [128, 256, 512])
@pytest.mark.parametrize("element_size", [8, 16, 32, 64])
def test_apply_writemask(machine, size, element_size):
    import random
    from pydrofoil import bitvector
    rnd = random.Random(size + element_size)
    outx86 = supportcodex86.outx86
    names = [name for name in dir(outx86)
             if name.startswith("func_zapply_writemask")]
    assert names
    num = size // element_size
    masks = [0, 1, 2 ** num - 1, 2 ** (num - 1)]
    masks += [rnd.randrange(2 ** num) for i in range(10)]
    for name in names:
        func = getattr(outx86, name)
        for mask in masks:
            for zeroing in [0, 1]:
                wm = outx86.Struct_zWritemask(
                    bitvector.from_ruint(num, r_uint(mask)).pack(), r_uint(zeroing))
                result = random_vector(rnd, size)
                old = random_vector(rnd, size)
                res = func(machine, wm, result, old)
                expected = func.model_function(machine, wm, result, old)
                assert res.size() == size
                assert res.tolong() == expected.tolong()


def test_pcmpxstrx(machine):
    import random
    rnd = random.Random(42)
    func = supportcodex86.outx86.func_zpcmpxstrx_core
    fields = [name for name in dir(func(
        machine, random_vector(rnd, 128), 1, random_vector(rnd, 128), 1, r_uint(0)))
        if name.startswith("ztuple")]
    assert len(fields) == 5
    different = set()
    for imm8 in range(64):
        for i in range(25):
            # few different bytes, to get matches
            bytes = rnd.choice([[0, 1], [1, 2, 3], [0x7f, 0x80, 0xff, 0], None])
            a = random_vector(rnd, 128, bytes)
            b = random_vector(rnd, 128, bytes)
            if i % 5 == 0:
                b = a
            maxlen = 8 if imm8 & 1 else 16
            la = rnd.choice([0, 1, 2, 3, maxlen, rnd.randrange(maxlen + 1)])
            lb = rnd.choice([maxlen, rnd.randrange(maxlen + 1)])
            res = func(machine, a, la, b, lb, r_uint(imm8))
            expected = func.model_function(machine, a, la, b, lb, r_uint(imm8))
            for field in fields:
                assert getattr(res, field) == getattr(expected, field)
            different.add(res.ztuplez3z5bv16_z5bv1_z5bv1_z5bv1_z5bv10)
    assert len(different) > 100
