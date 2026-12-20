#pragma once
// Stand-in for the header of the C++ code that Sail generates from the sail-x86
// model. It has just enough in it to compile the hand-written parts of the
// sail-x86 system emulator (devices, physical memory, floating point) without
// changes. The instructions are executed by pydrofoil instead.
//
// The Model class below has no CPU state of its own. The few registers in it
// are only there because the externs access them, pydrofoil_x86_platform.cpp
// keeps the ones that matter in sync with pydrofoil's registers.

#include <cstddef>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>

#include "x86-platform-base.h"

// ---------------------------------------------------------------------------
// the parts of Sail's C runtime that the externs use

typedef int unit;
#define UNIT 0
typedef uint64_t fbits;
typedef int64_t mach_int;

struct sail_int { int64_t value; };
static inline int64_t mpz_get_si(sail_int n) { return n.value; }
static inline void mpz_set_si(sail_int &n, int64_t value) { n.value = value; }

// A bitvector of up to 1024 bits, little endian. Only multiples of 8 bits.
struct lbits {
  uint64_t len;
  uint8_t bytes[128];
};

#define CREATE(type) create_##type
#define KILL(type) kill_##type
#define COPY(type) copy_##type
#define CREATE_OF(to, from) create_##to##_of_##from
#define CONVERT_OF(to, from) convert_##to##_of_##from

static inline void create_sail_int(sail_int *n) { n->value = 0; }
static inline void kill_sail_int(sail_int *) {}
static inline void convert_sail_int_of_mach_int(sail_int *res, mach_int n) { res->value = n; }

static inline void check_lbits(uint64_t len) {
  if (len % 8 != 0 || len > 1024) {
    fprintf(stderr, "unsupported bitvector size %lu\n", (unsigned long)len);
    abort();
  }
}
static inline void create_lbits(lbits *bv) { memset(bv, 0, sizeof(*bv)); }
static inline void kill_lbits(lbits *) {}
static inline void copy_lbits(lbits *to, lbits from) { *to = from; }
static inline void convert_lbits_of_fbits(lbits *res, fbits value, uint64_t len, bool) {
  check_lbits(len);
  create_lbits(res);
  res->len = len;
  memcpy(res->bytes, &value, len < 64 ? len / 8 : 8);
}
static inline void create_lbits_of_fbits(lbits *res, fbits value, uint64_t len, bool b) {
  convert_lbits_of_fbits(res, value, len, b);
}
static inline fbits convert_fbits_of_lbits(lbits bv, bool) {
  fbits res;
  memcpy(&res, bv.bytes, 8);
  return res;
}
static inline void slice(lbits *res, lbits bv, sail_int start, sail_int len) {
  check_lbits(start.value);
  check_lbits(len.value);
  check_lbits(start.value + len.value);
  create_lbits(res);
  res->len = len.value;
  memcpy(res->bytes, bv.bytes + start.value / 8, len.value / 8);
}
static inline void append(lbits *res, lbits high, lbits low) {
  check_lbits(high.len + low.len);
  lbits copy = low;
  memcpy(copy.bytes + low.len / 8, high.bytes, high.len / 8);
  copy.len = high.len + low.len;
  *res = copy;
}

// ---------------------------------------------------------------------------
// the parts of the generated code

namespace x86 {

// the order is the one in the Sail model, pydrofoil relies on that
enum zFPCompareResult { zFP_GT, zFP_LT, zFP_EQ, zFP_UNORDERED };
enum zFPClass {
  zFP_Unsupported, zFP_NaN, zFP_Normal, zFP_Infinity, zFP_Zero, zFP_Empty, zFP_Denormal
};
enum zPTAccess { zPT_Write };
enum zSystemState { zSysRunning, zSysSyscall };

enum kind_zoptionzIbzK { Kind_zSomezIbzK, Kind_zNonezIbzK };
struct zoptionzIbzK {
  enum kind_zoptionzIbzK kind;
  union { lbits zSomezIbzK; } variants;
};

struct ztuple_z8z5bv64zCz0z5bv1z9 {
  u64 ztup0;
  u64 ztup1;
};

enum kind_zexception { Kind_zFault };
struct zexception {
  enum kind_zexception kind;
  struct {
    struct { i64 ztup0; u64 ztup1; } zFault;
  } variants;
};

template <typename T, int N> struct Vector { T data[N]; };

class Model : public X86PlatformBase {
public:
  // kept in sync with pydrofoil
  bool za20_enabled = true;
  u64 zCR8 = 0;
  u64 zx87_cw = 0x037F;

  // unused
  bool zsystem_mode = true;
  Vector<u64, 16> zGPR = {};
  Vector<u64, 6> zSegReg = {};
  u64 zRIP = 0, zdecode_pos = 0;
  enum zSystemState zsystem_state = zSysRunning;
  bool have_exception = false;
  zexception exception_storage = {};
  zexception *current_exception = &exception_storage;
  bool zhas_movdiri = false, zhas_movdir64b = false, zhas_la57 = false;
  unit zenable_features_all(unit) { return UNIT; }
  u64 ztranslate_addr(u64, enum zPTAccess) {
    fprintf(stderr, "ztranslate_addr should not be called\n");
    abort();
  }

  // the externs
  u64 z__f32_add(u64 a, u64 b);
  u64 z__f32_sub(u64 a, u64 b);
  u64 z__f32_mul(u64 a, u64 b);
  u64 z__f32_div(u64 a, u64 b);
  u64 z__f32_min(u64 a, u64 b);
  u64 z__f32_max(u64 a, u64 b);
  u64 z__f32_sqrt(u64 b);
  u64 z__f64_add(u64 a, u64 b);
  u64 z__f64_sub(u64 a, u64 b);
  u64 z__f64_mul(u64 a, u64 b);
  u64 z__f64_div(u64 a, u64 b);
  u64 z__f64_min(u64 a, u64 b);
  u64 z__f64_max(u64 a, u64 b);
  u64 z__f64_sqrt(u64 b);
  u64 z__f64_to_f32(u64 b);
  u64 z__f32_to_f64(u64 b);
  unit z__put_fp_flags(u64 flags);
  u64 z__take_fp_flags(unit);
  u64 z__f32_rcp(u64 a);
  u64 z__f32_rsqrt(u64 a);
  u64 z__f32_round(u64 a, u64 imm);
  u64 z__f64_round(u64 a, u64 imm);
  enum zFPCompareResult z__f32_compare(u64 a, u64 b);
  enum zFPCompareResult z__f64_compare(u64 a, u64 b);
  enum zFPCompareResult z__f16_compare(u64 a, u64 b);
  u64 z__int32_to_f32(u64 a);
  u64 z__int64_to_f32(u64 a);
  u64 z__uint32_to_f32(u64 a);
  u64 z__uint64_to_f32(u64 a);
  u64 z__int32_to_f64(u64 a);
  u64 z__int64_to_f64(u64 a);
  u64 z__uint32_to_f64(u64 a);
  u64 z__uint64_to_f64(u64 a);
  u64 z__f32_to_int32(u64 a);
  u64 z__f32_to_int64(u64 a);
  u64 z__f32_to_int32_trunc(u64 a);
  u64 z__f32_to_int64_trunc(u64 a);
  u64 z__f32_to_uint32(u64 a);
  u64 z__f32_to_uint64(u64 a);
  u64 z__f32_to_uint32_trunc(u64 a);
  u64 z__f32_to_uint64_trunc(u64 a);
  u64 z__f64_to_int32(u64 a);
  u64 z__f64_to_int64(u64 a);
  u64 z__f64_to_int32_trunc(u64 a);
  u64 z__f64_to_int64_trunc(u64 a);
  u64 z__f64_to_uint32(u64 a);
  u64 z__f64_to_uint64(u64 a);
  u64 z__f64_to_uint32_trunc(u64 a);
  u64 z__f64_to_uint64_trunc(u64 a);
  u64 z__peek_x87_flags(unit);
  u64 z__take_x87_flags(unit);
  void z__f80_add(lbits *rop, lbits a, lbits b);
  void z__f80_sub(lbits *rop, lbits a, lbits b);
  void z__f80_mul(lbits *rop, lbits a, lbits b);
  void z__f80_div(lbits *rop, lbits a, lbits b);
  void z__f80_sqrt(lbits *rop, lbits a);
  void z__f80_abs(lbits *rop, lbits a);
  void z__f80_chs(lbits *rop, lbits a);
  enum zFPCompareResult z__f80_compare(lbits a, lbits b);
  void z__f80_from_f32(lbits *rop, u64 a);
  void z__f80_from_f64(lbits *rop, u64 a);
  u64 z__f80_to_f32(lbits a);
  u64 z__f80_to_f64(lbits a);
  u64 z__f80_to_int16(lbits a);
  u64 z__f80_to_int32(lbits a);
  u64 z__f80_to_int64(lbits a);
  u64 z__f80_to_int16_trunc(lbits a);
  u64 z__f80_to_int32_trunc(lbits a);
  u64 z__f80_to_int64_trunc(lbits a);
  void z__f80_from_int32(lbits *rop, u64 a);
  void z__f80_from_int64(lbits *rop, u64 a);
  void z__f80_from_int16(lbits *rop, u64 a);
  void z__f80_zzero(lbits *rop, unit);
  void z__f80_one(lbits *rop, unit);
  void z__f80_log2_10(lbits *rop, unit);
  void z__f80_log2_e(lbits *rop, unit);
  void z__f80_pi(lbits *rop, unit);
  void z__f80_log10_2(lbits *rop, unit);
  void z__f80_ln_2(lbits *rop, unit);
  void z__f80_sin(lbits *rop, lbits a);
  void z__f80_cos(lbits *rop, lbits a);
  void z__f80_sincos(lbits *rop, lbits a);
  void z__f80_2xm1(lbits *rop, lbits a);
  void z__f80_scale(lbits *rop, lbits a, lbits b);
  void z__f80_atan2(lbits *rop, lbits b, lbits a);
  void z__f80_yl2x(lbits *rop, lbits b, lbits a);
  void z__f80_yl2xp1(lbits *rop, lbits b, lbits a);
  void z__f80_tan(lbits *rop, lbits a);
  void z__f80_extract_exponent(lbits *rop, lbits a);
  void z__f80_extract_significand(lbits *rop, lbits a);
  void z__f80_prem(lbits *rop, lbits a, lbits b);
  void z__f80_prem1(lbits *rop, lbits a, lbits b);
  void z__f80_round(lbits *rop, lbits a);
  void z__f80_from_bcd(lbits *rop, lbits a);
  void z__f80_to_bcd(lbits *rop, lbits a);
  enum zFPClass z__f80_classify(lbits a);
  unit z__ldmxcsr(u64 val);
  u64 z__stmxcsr(unit);
  u64 z__rdtsc(unit);
  struct ztuple_z8z5bv64zCz0z5bv1z9 z__rdrand64(unit);
  struct ztuple_z8z5bv64zCz0z5bv1z9 z__rdseed64(unit);
  unit z__software_interrupt(u64 vec);
  unit z__wait(unit);
  unit z__syscall(u64 rip, u64 rflags);
  u64 z__f32_fmadd(u64 a, u64 b, u64 c);
  u64 z__f32_fmsub(u64 a, u64 b, u64 c);
  u64 z__f32_fnmadd(u64 a, u64 b, u64 c);
  u64 z__f32_fnmsub(u64 a, u64 b, u64 c);
  u64 z__f64_fmadd(u64 a, u64 b, u64 c);
  u64 z__f64_fmsub(u64 a, u64 b, u64 c);
  u64 z__f64_fnmadd(u64 a, u64 b, u64 c);
  u64 z__f64_fnmsub(u64 a, u64 b, u64 c);
  u64 z__vdpbf16ps_elem(u64 dst, u64 src1, u64 src2);
  u64 z__f32_scalef(u64 a, u64 b);
  u64 z__f64_scalef(u64 a, u64 b);
  u64 z__f32_getexp(u64 a);
  u64 z__f64_getexp(u64 a);
  u64 z__f32_rcp14(u64 a);
  u64 z__f64_rcp14(u64 a);
  u64 z__f32_rsqrt14(u64 a);
  u64 z__f64_rsqrt14(u64 a);
  u64 z__f32_rcp28(u64 a);
  u64 z__f64_rcp28(u64 a);
  u64 z__f32_rsqrt28(u64 a);
  u64 z__f64_rsqrt28(u64 a);
  u64 z__f32_exp2(u64 a);
  u64 z__f64_exp2(u64 a);
  u64 z__f32_rndscale(u64 a, u64 imm);
  u64 z__f64_rndscale(u64 a, u64 imm);
  u64 z__f32_getmant(u64 a, u64 imm);
  u64 z__f64_getmant(u64 a, u64 imm);
  u64 z__f32_reduce(u64 a, u64 imm);
  u64 z__f64_reduce(u64 a, u64 imm);
  u64 z__f32_fixupimm(u64 dst, u64 src1, u64 src2, u64 imm);
  u64 z__f64_fixupimm(u64 dst, u64 src1, u64 src2, u64 imm);
  u64 z__int16_to_f16(u64 a);
  u64 z__f16_to_int16(u64 a);
  u64 z__f16_to_int16_trunc(u64 a);
  u64 z__int32_to_f16(u64 a);
  u64 z__f16_to_int32(u64 a);
  u64 z__f16_to_int32_trunc(u64 a);
  u64 z__int64_to_f16(u64 a);
  u64 z__f16_to_int64(u64 a);
  u64 z__f16_to_int64_trunc(u64 a);
  u64 z__uint16_to_f16(u64 a);
  u64 z__f16_to_uint16(u64 a);
  u64 z__f16_to_uint16_trunc(u64 a);
  u64 z__uint32_to_f16(u64 a);
  u64 z__f16_to_uint32(u64 a);
  u64 z__f16_to_uint32_trunc(u64 a);
  u64 z__uint64_to_f16(u64 a);
  u64 z__f16_to_uint64(u64 a);
  u64 z__f16_to_uint64_trunc(u64 a);
  u64 z__f16_to_f32(u64 a);
  u64 z__f16_to_f64(u64 a);
  u64 z__f32_to_f16(u64 a);
  u64 z__f64_to_f16(u64 a);
  u64 z__f16_fmadd(u64 a, u64 b, u64 c);
  u64 z__f16_fmsub(u64 a, u64 b, u64 c);
  u64 z__f16_fnmadd(u64 a, u64 b, u64 c);
  u64 z__f16_fnmsub(u64 a, u64 b, u64 c);
  u64 z__f16_add(u64 a, u64 b);
  u64 z__f16_sub(u64 a, u64 b);
  u64 z__f16_mul(u64 a, u64 b);
  u64 z__f16_div(u64 x, u64 y);
  u64 z__f16_sqrt(u64 x);
  u64 z__f16_min(u64 a, u64 b);
  u64 z__f16_max(u64 a, u64 b);
  u64 z__f16_scalef(u64 x, u64 y);
  u64 z__f16_getexp(u64 x);
  u64 z__f16_rcp(u64 a);
  u64 z__f16_rsqrt(u64 a);
  u64 z__f16_rndscale(u64 a, u64 imm);
  u64 z__f16_getmant(u64 a, u64 imm);
  u64 z__f16_reduce(u64 a, u64 imm);
  void z__read_mem(lbits *rop, u64 addr, sail_int n);
  unit z__write_mem(u64 addr, sail_int n, lbits data);
  void z__mem_read_crossing(lbits *rop, u64 vaddr, sail_int n, enum zPTAccess access);
  unit z__mem_write_crossing(u64 vaddr, sail_int n, lbits data);
  void z__tlb_lookup(struct zoptionzIbzK *rop, u64 linear, bool is_write);
  unit z__tlb_insert(u64 linear, u64 paddr, bool is_write);
  unit z__tlb_flush(unit);
  u64 z__read_cr8(unit);
  unit z__write_cr8(u64 value);
  u64 z__rdmsr(u64 addr);
  unit z__wrmsr(u64 addr, u64 val);
  u64 z__port_in8(u64 port);
  u64 z__port_in16(u64 port);
  u64 z__port_in32(u64 port);
  unit z__port_out8(u64 port, u64 val);
  unit z__port_out16(u64 port, u64 val);
  unit z__port_out32(u64 port, u64 val);
  bool z__check_pending_smi(unit);
  void z__check_pending_irq(sail_int *rop, unit);
};

} // namespace x86
