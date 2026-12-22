// A small model that uses settings of different types. To generate conf.ir and
// schema.json, run this in the main directory:
//
// make regen-config-test

default Order dec
$include <prelude.sail>
$include <option.sail>

type vlen_exp : Int = config ext.V.vlen_exp
constraint 3 <= vlen_exp <= 16
type vlen : Int = 2 ^ vlen_exp
type xlen : Int = config base.xlen
constraint xlen in {32, 64}

enum level = { Disabled, Integer, Full }
struct region = { base : bits(64), size : int, writable : bool, access : level }

// lets that depend on the configuration
let vlen_exp = sizeof(vlen_exp)
let vlen = sizeof(vlen)
let support : level = config ext.V.support_level
let grain : range(0, 63) = config memory.grain
let name : string = config base.name
let regions : list(region) = config memory.regions
let default_region : option(bits(32)) = config memory.default_region

val add_offset : int -> int
function add_offset(x) = x + (config base.small_offset : int)

// calls a function that reads the configuration
let indirect : int = add_offset(100)

// and one that doesn't
let fixed_value : bits(16) = 0x1234

// a let whose code has several blocks
let offset_sign : bits(8) = if (config base.small_offset : int) >= 0 then 0x01 else 0xFF

val get_offset_sign : unit -> bits(8)
function get_offset_sign() = offset_sign

register PC : bits(xlen)
register vr1 : bits(vlen)
register count : int = indirect

val find_region : (bits(64), list(region)) -> option(level)
function find_region(addr, regs) = match regs {
  [||] => None(),
  reg :: rest =>
    if unsigned(addr) >= unsigned(reg.base) & unsigned(addr) < unsigned(reg.base) + reg.size & reg.writable
    then Some(reg.access)
    else find_region(addr, rest),
}

val step : unit -> bool
function step() = {
  PC = PC + 4;
  vr1 = sail_ones(vlen);
  if (config ext.D.supported : bool) then PC = PC + (config base.offset : bits(xlen));
  let reset : bits(xlen) = config base.reset;
  let full : bool = match support { Full => true, _ => false };
  full & grain > 3 & not_bool(PC == reset)
}

val get_default : unit -> bits(32)
function get_default() = match default_region { Some(x) => x, None() => sail_zero_extend(fixed_value, 32) }

val get_grain_plus_one : unit -> int
function get_grain_plus_one() = grain + 1

val region_level : bits(64) -> int
function region_level(addr) = match find_region(addr, regions) {
  None() => -1,
  Some(Disabled) => 0,
  Some(Integer) => 1,
  Some(Full) => 2,
}

val vr1_length : unit -> int
function vr1_length() = length(vr1)

val get_count : unit -> int
function get_count() = count
