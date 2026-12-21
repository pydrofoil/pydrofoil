RPYTHON_DIR ?= pypy2/rpython

ALL: pydrofoil-riscv

## RISC-V targets:

.PHONY: pydrofoil-riscv
pydrofoil-riscv: pypy_binary/bin/python pypy2/rpython/bin/rpython pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o ## Build the pydrofoil RISC-V emulator
	pkg-config libffi # if this fails, libffi development headers aren't installed
	PYTHONPATH=. pypy_binary/bin/python ${RPYTHON_DIR}/bin/rpython -Ojit --output=pydrofoil-riscv riscv/targetriscv.py

pydrofoil-test: pypy_binary/bin/python pypy2/rpython/bin/rpython pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o ## Run the pydrofoil implementation-level unit tests
	./pypy_binary/bin/python pypy2/pytest.py -v pydrofoil/ riscv/

.PHONY: pypy-c-pydrofoil-riscv

.PHONY: riscv-tests
riscv-tests: pypy_binary/bin/python pydrofoil-riscv  ## Run risc-v test suite, needs env variable RISCVMODELCHECKOUT set
ifndef RISCVMODELCHECKOUT
	$(error RISCVMODELCHECKOUT not set)
endif
	./pypy_binary/bin/python run_riscv_tests.py

.PHONY: regen-sail-ir-files
regen-sail-ir-files: jibplugin/plugin.cmxs ## Regenerate the JIB IR files from a RISC-V Sail model, needs env variable RISCVMODELCHECKOUT set
ifndef RISCVMODELCHECKOUT
	$(error RISCVMODELCHECKOUT not set)
endif
	@# this is not great. ideally the sail model Makefile would have a
	@# target that generates the JIB files
	PATH="${realpath jibplugin/}:${PATH}" && export PATH && eval `opam config env --switch=sail/ --set-switch` && cd $(RISCVMODELCHECKOUT) && \
		isla-sail -dno_cast -O -Oconstant_fold -memo_z3 -c_include riscv_prelude.h -c_include riscv_platform.h -c_no_main \
		--isla-preserve encdec_forwards \
		model/prelude.sail \
		model/riscv_xlen64.sail \
		model/riscv_xlen.sail \
		model/riscv_flen_D.sail \
		model/riscv_vlen.sail \
		model/prelude_mem_metadata.sail \
		model/prelude_mem.sail \
		model/riscv_types_common.sail \
		model/riscv_types_ext.sail \
		model/riscv_types.sail \
		model/riscv_vmem_types.sail \
		model/riscv_reg_type.sail \
		model/riscv_freg_type.sail \
		model/riscv_regs.sail \
		model/riscv_pc_access.sail \
		model/riscv_sys_regs.sail \
		model/riscv_pmp_regs.sail \
		model/riscv_pmp_control.sail \
		model/riscv_ext_regs.sail \
		model/riscv_addr_checks_common.sail \
		model/riscv_addr_checks.sail \
		model/riscv_misa_ext.sail \
		model/riscv_vreg_type.sail \
		model/riscv_vext_regs.sail \
		model/riscv_csr_begin.sail \
		model/riscv_vext_control.sail \
		model/riscv_next_regs.sail \
		model/riscv_sys_exceptions.sail \
		model/riscv_sync_exception.sail \
		model/riscv_next_control.sail \
		model/riscv_softfloat_interface.sail \
		model/riscv_fdext_regs.sail \
		model/riscv_fdext_control.sail \
		model/riscv_sys_control.sail \
		model/riscv_platform.sail \
		model/riscv_mem.sail \
		model/riscv_vmem_common.sail \
		model/riscv_vmem_pte.sail \
		model/riscv_vmem_ptw.sail \
		model/riscv_vmem_tlb.sail \
		model/riscv_vmem.sail \
		model/riscv_types_kext.sail \
		model/riscv_insts_begin.sail \
		model/riscv_insts_base.sail \
		model/riscv_insts_aext.sail \
		model/riscv_insts_zca.sail \
		model/riscv_insts_mext.sail \
		model/riscv_insts_zicsr.sail \
		model/riscv_insts_next.sail \
		model/riscv_insts_hints.sail \
		model/riscv_insts_fext.sail \
		model/riscv_insts_zcf.sail \
		model/riscv_insts_dext.sail \
		model/riscv_insts_zcd.sail \
		model/riscv_insts_svinval.sail \
		model/riscv_insts_zba.sail \
		model/riscv_insts_zbb.sail \
		model/riscv_insts_zbc.sail \
		model/riscv_insts_zbs.sail \
		model/riscv_insts_zcb.sail \
		model/riscv_insts_zfh.sail \
		model/riscv_insts_zfa.sail \
		model/riscv_insts_zkn.sail \
		model/riscv_insts_zks.sail \
		model/riscv_insts_zbkb.sail \
		model/riscv_insts_zbkx.sail \
		model/riscv_insts_zicond.sail \
		model/riscv_insts_vext_utils.sail \
		model/riscv_insts_vext_fp_utils.sail \
		model/riscv_insts_vext_vset.sail \
		model/riscv_insts_vext_arith.sail \
		model/riscv_insts_vext_fp.sail \
		model/riscv_insts_vext_mem.sail \
		model/riscv_insts_vext_mask.sail \
		model/riscv_insts_vext_vm.sail \
		model/riscv_insts_vext_fp_vm.sail \
		model/riscv_insts_vext_red.sail \
		model/riscv_insts_vext_fp_red.sail \
		model/riscv_insts_zicbom.sail \
		model/riscv_insts_zicboz.sail \
		model/riscv_jalr_seq.sail \
		model/riscv_insts_end.sail \
		model/riscv_csr_end.sail \
		model/riscv_step_common.sail \
		model/riscv_step_ext.sail \
		model/riscv_decode_ext.sail \
		model/riscv_fetch.sail \
		model/riscv_step.sail \
		model/main.sail \
		-o ${PWD}/riscv/riscv_model_RV64 \
		&& \
		${PWD}/jibplugin/isla-sail -dno_cast -O -Oconstant_fold -memo_z3 -c_include riscv_prelude.h -c_include riscv_platform.h -c_no_main \
		--isla-preserve encdec_forwards \
		model/prelude.sail \
		model/riscv_xlen32.sail \
		model/riscv_xlen.sail \
		model/riscv_flen_D.sail \
		model/riscv_vlen.sail \
		model/prelude_mem_metadata.sail \
		model/prelude_mem.sail \
		model/riscv_types_common.sail \
		model/riscv_types_ext.sail \
		model/riscv_types.sail \
		model/riscv_vmem_types.sail \
		model/riscv_reg_type.sail \
		model/riscv_freg_type.sail \
		model/riscv_regs.sail \
		model/riscv_pc_access.sail \
		model/riscv_sys_regs.sail \
		model/riscv_pmp_regs.sail \
		model/riscv_pmp_control.sail \
		model/riscv_ext_regs.sail \
		model/riscv_addr_checks_common.sail \
		model/riscv_addr_checks.sail \
		model/riscv_misa_ext.sail \
		model/riscv_vreg_type.sail \
		model/riscv_vext_regs.sail \
		model/riscv_csr_begin.sail \
		model/riscv_vext_control.sail \
		model/riscv_next_regs.sail \
		model/riscv_sys_exceptions.sail \
		model/riscv_sync_exception.sail \
		model/riscv_next_control.sail \
		model/riscv_softfloat_interface.sail \
		model/riscv_fdext_regs.sail \
		model/riscv_fdext_control.sail \
		model/riscv_sys_control.sail \
		model/riscv_platform.sail \
		model/riscv_mem.sail \
		model/riscv_vmem_common.sail \
		model/riscv_vmem_pte.sail \
		model/riscv_vmem_ptw.sail \
		model/riscv_vmem_tlb.sail \
		model/riscv_vmem.sail \
		model/riscv_types_kext.sail \
		model/riscv_insts_begin.sail \
		model/riscv_insts_base.sail \
		model/riscv_insts_aext.sail \
		model/riscv_insts_zca.sail \
		model/riscv_insts_mext.sail \
		model/riscv_insts_zicsr.sail \
		model/riscv_insts_next.sail \
		model/riscv_insts_hints.sail \
		model/riscv_insts_fext.sail \
		model/riscv_insts_zcf.sail \
		model/riscv_insts_dext.sail \
		model/riscv_insts_zcd.sail \
		model/riscv_insts_svinval.sail \
		model/riscv_insts_zba.sail \
		model/riscv_insts_zbb.sail \
		model/riscv_insts_zbc.sail \
		model/riscv_insts_zbs.sail \
		model/riscv_insts_zcb.sail \
		model/riscv_insts_zfh.sail \
		model/riscv_insts_zfa.sail \
		model/riscv_insts_zkn.sail \
		model/riscv_insts_zks.sail \
		model/riscv_insts_zbkb.sail \
		model/riscv_insts_zbkx.sail \
		model/riscv_insts_zicond.sail \
		model/riscv_insts_vext_utils.sail \
		model/riscv_insts_vext_fp_utils.sail \
		model/riscv_insts_vext_vset.sail \
		model/riscv_insts_vext_arith.sail \
		model/riscv_insts_vext_fp.sail \
		model/riscv_insts_vext_mem.sail \
		model/riscv_insts_vext_mask.sail \
		model/riscv_insts_vext_vm.sail \
		model/riscv_insts_vext_fp_vm.sail \
		model/riscv_insts_vext_red.sail \
		model/riscv_insts_vext_fp_red.sail \
		model/riscv_insts_zicbom.sail \
		model/riscv_insts_zicboz.sail \
		model/riscv_jalr_seq.sail \
		model/riscv_insts_end.sail \
		model/riscv_csr_end.sail \
		model/riscv_step_common.sail \
		model/riscv_step_ext.sail \
		model/riscv_decode_ext.sail \
		model/riscv_fetch.sail \
		model/riscv_step.sail \
		model/main.sail \
		-o ${PWD}/riscv/riscv_model_RV32 && \
		git describe --long --dirty --abbrev=10 --always --tags --first-parent > ${PWD}/riscv/riscv_model_version

pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o:
	make -C pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/ softfloat.o

## PyPy Pydrofoil RISC-V plugin targets:

.PHONY: pypy-c-pydrofoil-riscv
pypy-c-pydrofoil-riscv: pypy_binary/bin/python pypy2/rpython/bin/rpython pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o ## Build PyPy with Pydrofoil RISC-V plugin
	pkg-config libffi # if this fails, libffi development headers arent installed
	rm -f pypy-c-pydrofoil-riscv
	cd pypy2/pypy/goal && \
	PYTHONPATH=../../../ ../../../pypy_binary/bin/python ../../rpython/bin/rpython -Ojit targetpypystandalone.py --ext=riscv.pypymodule && \
	mv pypy3.12-c pypy-c-pydrofoil-riscv && \
	./pypy-c-pydrofoil-riscv ../../lib_pypy/pypy_tools/build_cffi_imports.py && \
	cd -
	ln -s pypy2/pypy/goal/pypy-c-pydrofoil-riscv pypy-c-pydrofoil-riscv


pypy-c-pydrofoil-riscv-package: ## Package PyPy with Pydrofoil RISC-V plugin
	cd pypy2/pypy/goal && \
	../../../pypy_binary/bin/python ../tool/release/package.py --override_pypy_c=pypy-c-pydrofoil-riscv --make-portable --archive-name=pypy-pydrofoil-scripting-experimental --targetdir=../../../

pypy2/lib/pypy3.12/site-packages/pytest/__init__.py:
	./pypy-c-pydrofoil-riscv -m ensurepip
	./pypy-c-pydrofoil-riscv -m pip install pytest pdbpp

.PHONY: plugin-riscv-tests
plugin-riscv-tests: pypy2/lib/pypy3.12/site-packages/pytest/__init__.py ## Run the tests for the PyPy Pydrofoil RISC-V plugin
	./pypy-c-pydrofoil-riscv -m pytest riscv/pypymodule/test/apptest_plugin.py
	#./pypy-c-pydrofoil-riscv -m pytest riscv/plugin/


## PyPy Pydrofoil plugin targets for the new RISC-V model:

.PHONY: pypy-c-pydrofoil-riscvnew
pypy-c-pydrofoil-riscvnew: pypy_binary/bin/python pypy2/rpython/bin/rpython pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o riscvnew/riscv_model_RV64.ir riscvnew/riscv_model_RV32.ir ## Build PyPy with the Pydrofoil plugin for the new RISC-V model
	pkg-config libffi # if this fails, libffi development headers arent installed
	rm -f pypy-c-pydrofoil-riscvnew
	cd pypy2/pypy/goal && \
	PYTHONPATH=../../../ ../../../pypy_binary/bin/python ../../rpython/bin/rpython -Ojit targetpypystandalone.py --ext=riscvnew.pypymodule && \
	mv pypy3.12-c pypy-c-pydrofoil-riscvnew && \
	./pypy-c-pydrofoil-riscvnew ../../lib_pypy/pypy_tools/build_cffi_imports.py && \
	cd -
	ln -s pypy2/pypy/goal/pypy-c-pydrofoil-riscvnew pypy-c-pydrofoil-riscvnew

.PHONY: plugin-riscvnew-tests
plugin-riscvnew-tests: ## Run the tests of the Pydrofoil plugin for the new RISC-V model with the translated PyPy
	./pypy-c-pydrofoil-riscvnew -m ensurepip
	./pypy-c-pydrofoil-riscvnew -m pip install pytest
	./pypy-c-pydrofoil-riscvnew -m pytest riscvnew/pypymodule/test/apptest_plugin.py

.PHONY: plugin-riscvnew-tests-untranslated
plugin-riscvnew-tests-untranslated: pypy_binary/bin/python riscvnew/riscv_model_RV64.ir riscvnew/riscv_model_RV32.ir ## Run the tests of the Pydrofoil plugin for the new RISC-V model untranslated
	PYTHONPATH=.:pypy2 ./pypy_binary/bin/python pypy2/pytest.py riscvnew/pypymodule/test/apptest_plugin.py


## ARM model targets

.PHONY: pydrofoil-arm-test
pydrofoil-test-arm: pypy2/rpython/bin/rpython pypy_binary/bin/python pypy2/rpython/bin/rpython arm/armv9.ir ## Run the ARM emulator unit tests
	PYTHONPATH=. ./pypy_binary/bin/python pypy2/pytest.py -v arm/

.PHONY: pydrofoil-arm
pydrofoil-arm: pypy_binary/bin/python pypy2/rpython/bin/rpython arm/armv9.ir ## Build the Pydrofoil ARM emulator
	PYTHONPATH=. pypy_binary/bin/python ${RPYTHON_DIR}/bin/rpython -Ojit --translation-withsmallfuncsets=0 --output=pydrofoil-arm arm/targetarm.py

sail-arm/arm-v9.4-a/src/v8_base.sail: ## Clone the sail-arm submodule
	git submodule update --init --depth 1

.PHONY: regen-arm-ir-files
regen-arm-ir-files: sail-arm/arm-v9.4-a/src/v8_base.sail jibplugin/plugin.cmxs pypy_binary/bin/python ## Build ARM IR
	mkdir -p arm/build
	cp -r sail-arm/arm-v9.4-a/* arm/build
	pypy_binary/bin/python arm/merge_bit_patterns.py arm/build/src/*.sail
	PATH=${realpath jibplugin/}:${PATH} && export PATH && eval `opam config env --switch=sail/ --set-switch` && make -C arm/build gen_ir ISLA_SPLICE=${PWD}/arm/no_splice.sail
	mv arm/build/ir/armv9.ir arm/

## CHERIoT targets

.PHONY: pydrofoil-cheriot-test
pydrofoil-cheriot-test: pypy2/rpython/bin/rpython pypy_binary/bin/python pypy2/rpython/bin/rpython cheriot/cheriot_model_rv32.ir ## Run the CHERIoT emulator unit tests
	PYTHONPATH=. ./pypy_binary/bin/python pypy2/pytest.py -v cheriot/

.PHONY: pydrofoil-cheriot
pydrofoil-cheriot: pypy_binary/bin/python pypy2/rpython/bin/rpython cheriot/cheriot_model_rv32.ir ## Build the Pydrofoil CHERIoT emulator
	PYTHONPATH=. ./pypy_binary/bin/python  ${RPYTHON_DIR}/bin/rpython -Ojit --output=pydrofoil-cheriot cheriot/targetcheriot.py

sail-cheriot/src/cheri_cap_common.sail: ## Clone the sail-cheriot submodule
	git submodule update --init --depth 1

.PHONY: regen-cheriot-ir-files
regen-cheriot-ir-files: sail-cheriot/src/cheri_cap_common.sail jibplugin/plugin.cmxs ## Build CHERIoT IR
	PATH=${realpath jibplugin/}:${PATH} && export PATH && eval `opam config env --switch=sail/ --set-switch` && \
	cd sail-cheriot && \
	isla-sail  -c_preserve _set_Misa_C -O -Oconstant_fold -memo_z3  -c_include riscv_prelude.h -c_include riscv_platform.h -c_no_main \
		sail-riscv/model/prelude.sail \
		sail-riscv/model/riscv_xlen32.sail \
		sail-riscv/model/riscv_flen_D.sail \
		sail-riscv/model/riscv_vlen.sail \
		src/cheri_prelude.sail src/cheri_types.sail \
		src/cheri_cap_common.sail \
		src/cheri_mem_metadata.sail \
		sail-riscv/model/prelude_mem.sail \
		sail-riscv/model/riscv_types_common.sail \
		src/cheri_riscv_types.sail \
		sail-riscv/model/riscv_types.sail \
		src/cheri_reg_type.sail \
		sail-riscv/model/riscv_csr_map.sail \
		src/cheri_scr_map.sail \
		src/cheri_vmem_types.sail \
		sail-riscv/model/riscv_regs.sail \
		sail-riscv/model/riscv_sys_regs.sail \
		sail-riscv/model/riscv_pmp_regs.sail \
		sail-riscv/model/riscv_pmp_control.sail \
		src/cheri_sys_regs.sail \
		src/cheri_regs.sail \
		src/cheri_pc_access.sail \
		sail-riscv/model/riscv_vreg_type.sail \
		sail-riscv/model/riscv_vext_regs.sail \
		sail-riscv/model/riscv_next_regs.sail \
		src/cheri_sys_exceptions.sail \
		sail-riscv/model/riscv_sync_exception.sail \
		sail-riscv/model/riscv_next_control.sail \
		sail-riscv/model/riscv_csr_ext.sail \
		sail-riscv/model/riscv_sys_control.sail \
		sail-riscv/model/riscv_addr_checks_common.sail \
		src/cheri_addr_checks.sail \
		src/cheri_misa_ext.sail \
		sail-riscv/model/riscv_platform.sail \
		sail-riscv/model/riscv_mem.sail \
		src/cheri_mem.sail \
		src/cheri_pte.sail \
		src/cheri_ptw.sail \
		sail-riscv/model/riscv_vmem_common.sail \
		sail-riscv/model/riscv_vmem_tlb.sail \
		sail-riscv/model/riscv_vmem_sv32.sail \
		sail-riscv/model/riscv_vmem_rv32.sail \
		sail-riscv/model/riscv_insts_begin.sail \
		sail-riscv/model/riscv_insts_base.sail \
		sail-riscv/model/riscv_insts_cext.sail \
		sail-riscv/model/riscv_insts_mext.sail \
		sail-riscv/model/riscv_insts_zicsr.sail \
		sail-riscv/model/riscv_insts_hints.sail \
		src/cheri_insts_begin.sail \
		src/cheri_insts.sail \
		src/cheri_insts_cext.sail \
		src/cheri_insts_end.sail \
		sail-riscv/model/riscv_jalr_seq.sail \
		sail-riscv/model/riscv_insts_end.sail \
		sail-riscv/model/riscv_step_common.sail \
		src/cheri_step_ext.sail \
		src/cheri_decode_ext.sail \
		sail-riscv/model/riscv_fetch.sail \
		sail-riscv/model/riscv_step.sail \
		sail-riscv/model/main.sail \
		-o ${PWD}/cheriot/cheriot_model_rv32


## Housekeeping targets:

pypy_binary/bin/python:  ## Download a PyPy binary
	mkdir -p pypy_binary
	python3 get_pypy_to_download.py 7.3.20
	tar -C pypy_binary --strip-components=1 -xf pypy.tar.bz2
	rm pypy.tar.bz2
	./pypy_binary/bin/python -m ensurepip
	./pypy_binary/bin/python -mpip install rply "hypothesis<4.40" junit_xml coverage==5.5 typing

.PHONY: pypy_binary_nightly
pypy_binary_nightly:  ## Download a nightly PyPy binary (instead of stable)
	rm -rf pypy_binary
	mkdir pypy_binary
	python3 get_pypy_to_download.py --nightly
	tar -C pypy_binary --strip-components=1 -xf pypy.tar.bz2
	rm pypy.tar.bz2
	./pypy_binary/bin/python -m ensurepip
	./pypy_binary/bin/python -mpip install rply "hypothesis<4.40" junit_xml coverage==5.5 typing

pypy2/rpython/bin/rpython: ## Clone the PyPy submodule
	git submodule update --init --depth 1

sail/libsail.opam: ## Clone the sail submodule
	git submodule update --init --depth 1

sail/_opam/bin/sail: sail/libsail.opam ## Build sail switch
	opam switch import opam-state.export --switch sail/ -y

regen-config-test: jibplugin/plugin.cmxs ## Build the IR of the test model with a runtime configuration
	PATH=${realpath jibplugin/}:${PATH} && export PATH && eval `opam config env --switch=sail/ --set-switch` && \
	cd pydrofoil/test/config && isla-sail --strict-var -O --Oconstant-fold \
		--isla-preserve step --isla-preserve get_default --isla-preserve get_grain_plus_one \
		--isla-preserve region_level --isla-preserve vr1_length --isla-preserve get_count \
		--isla-preserve get_offset_sign \
		--config fixed.json --output-schema schema.json conf.sail -o conf && rm -f sail_smt_cache

jibplugin/plugin.cmxs: sail/_opam/bin/sail $(wildcard jibplugin/*.ml) ## Build the Sail plugin that generates JIB IR
	eval `opam config env --switch=sail/ --set-switch` && cd jibplugin && $(MAKE)


## new RISC-V model (sail-riscv 0.17 and later, configured at runtime)

RISCVNEW_TESTS_VERSION = 2026-08-20 # sail-riscv/test/sail_riscv_tests_version.txt

pydrofoil-riscvnew: pypy_binary/bin/python pypy2/rpython/bin/rpython pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/softfloat.o riscvnew/riscv_model_RV64.ir riscvnew/riscv_model_RV32.ir ## Build the pydrofoil emulator of the new RISC-V model
	pkg-config libffi # if this fails, libffi development headers aren't installed
	PYTHONPATH=. pypy_binary/bin/python ${RPYTHON_DIR}/bin/rpython -Ojit --output=pydrofoil-riscvnew riscvnew/targetriscvnew.py

riscvnew/riscv-tests/rv64ui-p-addi: ## Download the riscv-tests that sail-riscv uses
	mkdir -p riscvnew/riscv-tests
	curl -fL https://github.com/riscv-software-src/sail-riscv-tests/releases/download/$(strip $(RISCVNEW_TESTS_VERSION))/riscv-tests.tar.gz | tar xz -C riscvnew/riscv-tests

.PHONY: riscvnew-tests
riscvnew-tests: pypy_binary/bin/python pydrofoil-riscvnew riscvnew/riscv-tests/rv64ui-p-addi ## Run the riscv-tests with the new RISC-V model
	./pypy_binary/bin/python riscvnew/run_tests.py

sail-riscv/model/riscv.sail_project: ## Clone the sail-riscv submodule
	git submodule update --init --depth 1 sail-riscv

# the IR and the schema are not checked in. this makes them if they are
# missing, after changes to Sail, the plugin or the model use
# regen-riscvnew-ir-files. RV32 and RV64 are separate models, because xlen and
# a few other widths are fixed when making the IR (config/fixed_RV*.json)
riscvnew/riscv_model_RV64.ir riscvnew/riscv_model_RV32.ir:
	$(MAKE) regen-riscvnew-ir-files

.PHONY: regen-riscvnew-ir-files
regen-riscvnew-ir-files: sail-riscv/model/riscv.sail_project jibplugin/plugin.cmxs ## Build the IR and the configuration schema of the new RISC-V model
	PATH=${realpath jibplugin/}:${PATH} && export PATH && eval `opam config env --switch=sail/ --set-switch` && \
	cd sail-riscv/model && \
	for width in RV32 RV64; do \
	isla-sail --strict-var --strict-bitvector --strict-exponentials -O --Oconstant-fold \
		--memo-z3 --memo-z3-path ${PWD}/riscvnew/z3_cache \
		--isla-preserve init_model --isla-preserve init_boot_requirements \
		--isla-preserve try_step --isla-preserve tick_clock \
		--isla-preserve config_is_valid --isla-preserve ext_decode \
		--isla-preserve ext_decode_compressed --isla-preserve set_pc_reset_address \
		--isla-preserve enable_htif --isla-preserve generate_dts \
		--isla-preserve assembly_forwards \
		--config ${PWD}/riscvnew/config/fixed_$$width.json \
		--output-schema ${PWD}/riscvnew/config/schema_$$width.json \
		--all-modules riscv.sail_project -o ${PWD}/riscvnew/riscv_model_$$width \
		|| exit 1; \
	done


## x86 targets

# pydrofoil-x86-translated-test needs SeaBIOS (package seabios), use
# X86_BINARY=pydrofoil-x86-nojit to test the version without a JIT.
# regen-x86-ir-files takes about 10 minutes.

.PHONY: pydrofoil-x86-test
pydrofoil-x86-test: pypy_binary/bin/python pypy2/rpython/bin/rpython x86/x86_model.ir x86/platform/platform.o ## Run the x86 emulator unit tests
	PYTHONPATH=. ./pypy_binary/bin/python pypy2/pytest.py -v x86/

.PHONY: pydrofoil-x86
pydrofoil-x86: pypy_binary/bin/python pypy2/rpython/bin/rpython x86/x86_model.ir x86/platform/platform.o ## Build the Pydrofoil x86 emulator
	PYTHONPATH=. ./pypy_binary/bin/python ${RPYTHON_DIR}/bin/rpython -Ojit --output=pydrofoil-x86 x86/targetx86.py

X86_BINARY ?= pydrofoil-x86

.PHONY: pydrofoil-x86-translated-test
pydrofoil-x86-translated-test: pypy_binary/bin/python ## Test the x86 emulator binary, needs SeaBIOS
	PYDROFOIL_X86=${PWD}/${X86_BINARY} ./pypy_binary/bin/python pypy2/pytest.py -v x86/test/test_translated.py

.PHONY: pydrofoil-x86-nojit
pydrofoil-x86-nojit: pypy_binary/bin/python pypy2/rpython/bin/rpython x86/x86_model.ir x86/platform/platform.o ## Build the Pydrofoil x86 emulator without a JIT
	PYTHONPATH=. ./pypy_binary/bin/python ${RPYTHON_DIR}/bin/rpython -O2 --output=pydrofoil-x86-nojit x86/targetx86.py

x86/platform/platform.o: $(wildcard x86/platform/*.cpp x86/platform/*.h) sail-x86/system-emu/devices.h
	$(MAKE) -C x86/platform

sail-x86/system-emu/devices.h:
	git submodule update --init sail-x86

x86/x86_model.ir:
	$(MAKE) regen-x86-ir-files

.PHONY: regen-x86-ir-files
regen-x86-ir-files: jibplugin/plugin.cmxs sail-x86/system-emu/devices.h ## Build x86 IR
	PATH=${realpath jibplugin/}:${PATH} && export PATH && eval `opam config env --switch=sail/ --set-switch` && \
	cd sail-x86/model && \
	isla-sail -O --Oconstant-fold --memo-z3 --memo-z3-path ${PWD}/x86/z3_cache \
		--isla-preserve step --isla-preserve run \
		--isla-preserve enable_features_v1 --isla-preserve enable_features_v2 \
		--isla-preserve enable_features_v3 --isla-preserve enable_features_v4 \
		--isla-preserve enable_features_all \
		--all-modules x86.sail_project -o ${PWD}/x86/x86_model
	@# don't put the paths of this machine into the IR
	sed -i '/^files /s|"[^"]*/share/sail/lib/|"|g' x86/x86_model.ir

## Other

.PHONY: clean
clean:  ## remove build artifacts.
	@# Sync with .gitignore. Could be done via git clean -xfdd ?
	rm -rf usession*
	rm -rf docs/_build
	rm -rf pypy_binary
	rm -rf pydrofoil-riscv-tests.xml
	make -C pydrofoil/softfloat/berkeley-softfloat-3/build/pydrofoil/ clean
	rm -rf pydrofoil-arm
	rm -rf sail/_opam
	rm -rf jibplugin/plugin.cmxs

help:   ## Show this help.
	@echo "\nHelp for various make targets"
	@echo "Possible commands are:"
	@echo
	@grep -h "##" $(MAKEFILE_LIST) | grep -v grep | sed -e 's/\(.*\):.*##\(.*\)/    \1: \2/'

