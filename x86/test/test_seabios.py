# Boots SeaBIOS in the translated emulator (it takes too long untranslated).
# Build it with 'make pydrofoil-x86-nojit'.

import os
import subprocess

import pytest

THISDIR = os.path.dirname(os.path.abspath(__file__))
BINARY = os.path.join(THISDIR, "..", "..", "pydrofoil-x86-nojit")
# that's where Debian and Ubuntu put it
SEABIOS_DIR = os.getenv("SEABIOS_DIR", "/usr/share/seabios")
BIOS = os.path.join(SEABIOS_DIR, "bios.bin")
VGABIOS = os.path.join(SEABIOS_DIR, "vgabios-stdvga.bin")

pytestmark = pytest.mark.skipif(
    not os.path.exists(BINARY) or not os.path.exists(BIOS) or
    not os.path.exists(VGABIOS),
    reason="needs a translated pydrofoil-x86-nojit and SeaBIOS")


def run_bios(*args):
    with open(os.devnull) as devnull:
        process = subprocess.Popen(
            [BINARY, "-b", BIOS, "--vga-rom", VGABIOS, "--print-screen"] +
            list(args),
            stdin=devnull, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        out, err = process.communicate()
    assert process.returncode == 0
    return out, err


def test_no_disk():
    out, err = run_bios("--time-limit", "30")
    assert "SeaBIOS (version" in out
    assert "No bootable device." in out
    assert "reboot" not in err


def test_boot_sector(tmpdir):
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

    out, err = run_bios("--hda", str(disk), "--time-limit", "60")
    assert "Booting from Hard Disk..." in out
    # once on the serial port, once on the screen
    assert out.count("hello from the boot sector") == 2
    assert "guest turned the machine off" in out
