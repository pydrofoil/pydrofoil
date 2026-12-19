# Tests of the translated emulator, build it with 'make pydrofoil-x86' or
# 'make pydrofoil-x86-nojit'. They boot SeaBIOS, which takes too long untranslated.
#
# They are skipped if the binary or SeaBIOS are missing, unless PYDROFOIL_X86 is
# set to the path of the binary (so that the CI can't skip them by accident).

import os
import subprocess

import pytest

THISDIR = os.path.dirname(os.path.abspath(__file__))
BINARY = os.getenv("PYDROFOIL_X86") or os.path.join(
    THISDIR, "..", "..", "pydrofoil-x86")
HAS_JIT = not BINARY.endswith("-nojit")
# that's where Debian and Ubuntu put it
SEABIOS_DIR = os.getenv("SEABIOS_DIR", "/usr/share/seabios")
BIOS = os.path.join(SEABIOS_DIR, "bios.bin")
VGABIOS = os.path.join(SEABIOS_DIR, "vgabios-stdvga.bin")


def skip_without(*files):
    missing = [f for f in files if not os.path.exists(f)]
    return pytest.mark.skipif(
        bool(missing) and not os.getenv("PYDROFOIL_X86"),
        reason="missing: " + ", ".join(missing))


pytestmark = skip_without(BINARY)
needs_seabios = skip_without(BIOS, VGABIOS)


@pytest.fixture(params=["jit", "nojit"] if HAS_JIT else ["nojit"])
def jitargs(request):
    return ["--jit", "off"] if request.param == "nojit" else []


def run(args, **env):
    with open(os.devnull) as devnull:
        process = subprocess.Popen(
            [BINARY] + args, stdin=devnull, stdout=subprocess.PIPE,
            stderr=subprocess.PIPE, env=dict(os.environ, **env))
        out, err = process.communicate()
    assert process.returncode == 0
    return out, err


def run_bios(*args):
    return run(["-b", BIOS, "--vga-rom", VGABIOS, "--print-screen"] + list(args))


def test_loop(jitargs, tmpdir):
    n = 1000000
    code = tmpdir.join("sum.bin")
    code.write(
        "\xb9\x40\x42\x0f\x00" # mov ecx, 1000000
        "\x31\xc0" # xor eax, eax
        "\x48\x01\xc8" # l: add rax, rcx
        "\x48\xff\xc9" # dec rcx
        "\x75\xf8" # jnz l
        "\xf4", # hlt
        mode="wb")
    log = tmpdir.join("log")
    out, err = run(jitargs + [str(code)], PYPYLOG="jit-summary:%s" % log)
    assert "HALTED" in out
    assert "rax 0x%x\n" % (n * (n + 1) // 2) in out
    assert "instructions: %s\n" % (3 * n + 3) in out
    if not jitargs:
        # check that the loop was really compiled
        loops, = [line for line in log.readlines()
                  if line.startswith("Total # of loops:")]
        assert int(loops.split(":")[1]) >= 1


@needs_seabios
def test_no_disk(jitargs):
    out, err = run_bios("--time-limit", "30", *jitargs)
    assert "SeaBIOS (version" in out
    assert "No bootable device." in out
    assert "reboot" not in err


@needs_seabios
def test_boot_sector(jitargs, tmpdir):
    code = (
        "\x31\xc0\x8e\xd8\xfc" # xor ax, ax; mov ds, ax; cld
        "\xbe\x22\x7c" # mov si, msg
        "\xac\x84\xc0\x74\x0d" # l: lodsb; test al, al; jz done
        "\xb4\x0e\xbb\x07\x00\xcd\x10" # mov ah, 0xe; mov bx, 7; int 0x10
        "\xba\xf8\x03\xee" # mov dx, 0x3f8; out dx, al
        "\xeb\xee" # jmp l
        # done: turn the machine off with the ACPI power management register
        "\xba\x04\xb0\xb8\x00\x20\xef" # mov dx, 0xb004; mov ax, 0x2000; out dx, ax
        "\xf4" # hlt
    )
    assert len(code) == 0x22
    code += "hello from the boot sector\0"
    image = code + "\x00" * (510 - len(code)) + "\x55\xaa"
    disk = tmpdir.join("disk.img")
    disk.write(image + "\x00" * (1024 * 1024 - 512), mode="wb")

    out, err = run_bios("--hda", str(disk), "--time-limit", "60", *jitargs)
    assert "Booting from Hard Disk..." in out
    # once on the serial port, once on the screen
    assert out.count("hello from the boot sector") == 2
    assert "guest turned the machine off" in out
