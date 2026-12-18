# builds the hand-written parts of the sail-x86 system emulator into one object file

SAILX86 ?= ../../sail-x86
CXXFLAGS += -std=gnu++23 -O2 -g -fPIC -Wall -Wno-unused-parameter -Wno-sign-compare \
	-maes -mpclmul -msha -mgfni -msse4.2 -mrdrnd -mrdseed
CPPFLAGS += -I. -I$(SAILX86)/system-emu -I$(SAILX86)/emu-shared

OBJS = pydrofoil_x86_platform.o x86-externals.o x86-phys-mem.o x86-externals-common.o
HEADERS = sail_x86_model.h pydrofoil_x86_platform.h $(wildcard $(SAILX86)/system-emu/*.h $(SAILX86)/emu-shared/*.h)

platform.o: $(OBJS)
	$(LD) -r -o $@ $^

pydrofoil_x86_platform.o: pydrofoil_x86_platform.cpp $(HEADERS)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

x86-externals-common.o: $(SAILX86)/emu-shared/x86-externals-common.cpp $(HEADERS)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

%.o: $(SAILX86)/system-emu/%.cpp $(HEADERS)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -c -o $@ $<

.PHONY: clean
clean:
	rm -f *.o
