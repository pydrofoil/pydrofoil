from gdb_pydrofoil import start_gdb_server, stop_gdb_server
import os
import threading
import time
import subprocess

import pytest

PORT = 12345
# entry point 0x80000000, the first instruction is a jal to 0x8000004c
EXECUTABLE = os.path.join(os.path.dirname(__file__), "../../../input/rv64ui-p-addi.elf")
GDB = "/opt/riscv/bin/riscv64-unknown-elf-gdb"

def start_server():
    start_gdb_server(EXECUTABLE, PORT)

def test_real_gdb():
    try:
        subprocess.run([GDB, "--version"], check=True, stdout=subprocess.PIPE,
                       stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError):
        pytest.skip("needs a RISC-V gdb at " + GDB)
    server = threading.Thread(target=start_server)
    server.start()

    # wait for server to start
    time.sleep(0.25)

    gdb = subprocess.run([GDB, 
        "-batch",
        "-ex", "target remote :" + str(PORT),
        "-ex", "info registers pc",
        "-ex", "si",
        "-ex", "info registers pc"], 
        stdout=subprocess.PIPE)
    
    assert b"0x80000000" in gdb.stdout
    assert b"0x8000004c" in gdb.stdout

    stop_gdb_server()
    server.join()
    