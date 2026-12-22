from rpython.tool.pairtype import extendabletype, pair, pairtype

from pydrofoil import types, parse

class __extend__(types.Type):
    def make_op_code_special_neq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return "not (%s)" % (self.make_op_code_special_eq(ast, sargs, argtyps, restyp), )

    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        return "supportcode.raise_type_error() + %r + %r + %r" % (sarg1, sarg2, str(self))

    packed_field_size = None

    def packed_field_read(self, sarg, bare=False):
        assert "." in sarg
        return sarg

    def packed_field_write(self, lhs, rhs, bare=False):
        return "%s = %s" % (lhs, rhs)

    def packed_field_copy(self, lhs, rhs):
        # suboptimal default implementation
        return self.packed_field_write(lhs, self.packed_field_read(rhs))


class __extend__(types.Packed):
    def packed_field_read(self, sarg, bare=False):
        if not bare:
            pass # import pdb;pdb.set_trace()
        return self.typ.packed_field_read(sarg, bare=bare)

    def packed_field_write(self, lhs, rhs, bare=False):
        if not bare:
            pass # import pdb;pdb.set_trace()
        return self.typ.packed_field_write(lhs, rhs, bare=bare)

    def packed_field_copy(self, lhs, rhs):
        import pdb;pdb.set_trace()
        return self.typ.packed_field_copy(lhs, rhs)


def ruint_mask(s, width):
    if width == 64:
        return s
    return "(%s) & r_uint(0x%x)" % (s, (1 << width) - 1)

def _is_const_in_range(sarg, low, high):
    return sarg.isdigit() and low <= int(sarg) <= high

class __extend__(types.SmallFixedBitVector):
    def checkwidths(self, argtyps):
        for typ in argtyps:
            assert typ.width == self.width

    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        self.checkwidths(argtyps)
        return "%s == %s" % (sarg1, sarg2)

    # The following operations are extremely common in the big models.
    # Generating the expression instead of a call to the function in
    # supportcode (which does the same thing) saves RPython from having to
    # inline a hundred thousand calls. If the method returns None the call is
    # used.

    def make_op_code_special_eq_bits_bv_bv(self, ast, sargs, argtyps, restyp):
        return "(%s == %s)" % tuple(sargs)

    def make_op_code_special_neq_bits_bv_bv(self, ast, sargs, argtyps, restyp):
        return "(%s != %s)" % tuple(sargs)

    def make_op_code_special_and_vec_bv_bv(self, ast, sargs, argtyps, restyp):
        return "(%s & %s)" % tuple(sargs)

    def make_op_code_special_or_vec_bv_bv(self, ast, sargs, argtyps, restyp):
        return "(%s | %s)" % tuple(sargs)

    def make_op_code_special_xor_vec_bv_bv(self, ast, sargs, argtyps, restyp):
        return "(%s ^ %s)" % tuple(sargs)

    def make_op_code_special_bitvector_concat_bv_bv(self, ast, sargs, argtyps, restyp):
        sarg1, swidth, sarg2 = sargs
        if not _is_const_in_range(swidth, 0, 63):
            return None
        return "((%s << %s) | %s)" % (sarg1, swidth, sarg2)

    def make_op_code_special_vector_subrange_fixed_bv_i_i(self, ast, sargs, argtyps, restyp):
        sarg, shigh, slow = sargs
        if not _is_const_in_range(slow, 0, 63):
            return None
        low = int(slow)
        if not _is_const_in_range(shigh, low, 63):
            return None
        return self._subrange(sarg, low, int(shigh) - low + 1)

    def make_op_code_special_slice_fixed_bv_i_i(self, ast, sargs, argtyps, restyp):
        sarg, sstart, slength = sargs
        if not _is_const_in_range(sstart, 0, 63):
            return None
        start = int(sstart)
        if not _is_const_in_range(slength, 1, 64 - start):
            return None
        return self._subrange(sarg, start, int(slength))

    def _subrange(self, sarg, low, width):
        if low:
            sarg = "(%s >> %s)" % (sarg, low)
        return "(%s)" % (ruint_mask(sarg, width), )

    def make_op_code_special_vector_update_subrange_fixed_bv_i_i_bv(self, ast, sargs, argtyps, restyp):
        sarg, shigh, slow, snew = sargs
        if not _is_const_in_range(slow, 0, 63):
            return None
        low = int(slow)
        if not _is_const_in_range(shigh, low, 63):
            return None
        ones = (1 << (int(shigh) - low + 1)) - 1
        mask = ~(ones << low) & 0xffffffffffffffff
        if low:
            snew = "(%s << %s)" % (snew, low)
        return "((%s & r_uint(0x%x)) | %s)" % (sarg, mask, snew)

class __extend__(types.GenericBitVector):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s.eq(%s)" % (sarg1, sarg2)

    packed_field_size = 3

    def packed_field_read(self, sarg, bare=False):
        assert "." in sarg
        names = "(%s_width, %s_val, %s_data)" % (sarg, sarg, sarg)
        if bare:
            return names
        return self.packed_field_unpack(names)

    def packed_field_unpack(self, packed):
        return "bitvector.BitVector.unpack(*%s)" % packed

    def packed_field_write(self, lhs, rhs, bare=False):
        names = "(%s_width, %s_val, %s_data)" % (lhs, lhs, lhs)
        if bare:
            return "%s = %s" % (names, rhs)
        return "%s = %s.pack()" % (names, rhs)

    def packed_field_pack(self, unpacked):
        return unpacked + ".pack()"

    def packed_field_copy(self, lhs, rhs):
        names = "(%s_width, %s_val, %s_data)"
        return "%s = %s" % (names % (lhs, lhs, lhs), names % (rhs, rhs, rhs))


class __extend__(types.BigFixedBitVector):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s.eq(%s)" % (sarg1, sarg2)

    packed_field_size = 3

    def packed_field_read(self, sarg, bare=False):
        assert "." in sarg
        names = "(%s_val, %s_data)" % (sarg, sarg)
        if bare:
            return names
        return self.packed_field_unpack(names)

    def packed_field_unpack(self, packed):
        return "bitvector.BitVector.unpack(%s, *%s)" % (self.width, packed)

    def packed_field_write(self, lhs, rhs, bare=False):
        names = "(%s_val, %s_data)" % (lhs, lhs)
        if bare:
            return "%s = %s" % (names, rhs)
        return "%s = %s.pack()[1:]" % (names, rhs)

    def packed_field_pack(self, unpacked):
        return unpacked + ".pack()[1:]"

    def packed_field_copy(self, lhs, rhs):
        names = "(%s_val, %s_data)"
        return "%s = %s" % (names % (lhs, lhs), names % (rhs, rhs))


class __extend__(types.MachineInt):
    def machineintop(self, template, sargs, argtyps):
        for typ in argtyps:
            assert isinstance(typ, types.MachineInt)
        return "(%s)" % (template % tuple(sargs))

    def make_op_code_special_eq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return self.machineintop("%s == %s", sargs, argtyps)

    def make_op_code_special_gt(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return self.machineintop("%s > %s", sargs, argtyps)

    def make_op_code_special_lt(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return self.machineintop("%s < %s", sargs, argtyps)

    def make_op_code_special_gteq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return self.machineintop("%s >= %s", sargs, argtyps)

    def make_op_code_special_lteq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return self.machineintop("%s <= %s", sargs, argtyps)

    def make_op_code_special_iadd(self, ast, sargs, argtyps, restyp):
        return self.machineintop("%s + %s", sargs, argtyps)

    def make_op_code_special_isub(self, ast, sargs, argtyps, restyp):
        return self.machineintop("%s - %s", sargs, argtyps)

class __extend__(types.Int):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s.eq(%s)" % (sarg1, sarg2)

    packed_field_size = 2

    def packed_field_read(self, sarg, bare=False):
        assert "." in sarg
        names = "(%s_val_or_sign, %s_data)" % (sarg, sarg)
        if bare:
            return names
        return self.packed_field_unpack(names)

    def packed_field_unpack(self, packed):
        return "bitvector.Integer.unpack(*%s)" % packed

    def packed_field_write(self, lhs, rhs, bare=False):
        names = "(%s_val_or_sign, %s_data)" % (lhs, lhs)
        if bare:
            return "%s = %s" % (names, rhs)
        return "%s = %s.pack()" % (names, rhs)

    def packed_field_pack(self, unpacked):
        return unpacked + ".pack()"

    def packed_field_copy(self, lhs, rhs):
        names = "(%s_val_or_sign, %s_data)"
        return "%s = %s" % (names % (lhs, lhs), names % (rhs, rhs))


class __extend__(types.List):
    def make_op_code_special_hd(self, ast, sargs, argtyps, restyp):
        expr = "%s.head" % (sargs[0], )
        return pair(argtyps[0].typ.elements[0], restyp).convert(expr, None)

    def make_op_code_special_tl(self, ast, sargs, argtyps, restyp):
        assert argtyps[0] is restyp
        return "%s.tail" % (sargs[0], )

    def make_op_code_special_eq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        if sargs[1] != "None":
            # no clue
            return "supportcode.raise_type_error()"
        return "%s is None" % (sargs[0], )

class __extend__(types.Bool):
    def make_op_code_special_not(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return "not %s" % (sargs[0], )

    def make_op_code_special_eq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return "%s == %s" % (sargs[0], sargs[1])

class __extend__(types.Enum):
    def make_op_code_special_eq(self, ast, sargs, argtyps, restyp):
        assert restyp is types.Bool()
        return "%s == %s" % (sargs[0], sargs[1])

#class __extend__(types.Bit):
#    def make_op_code_special_eq(self, ast, sargs, argtyps, restyp):
#        assert restyp is types.Bool()
#        return "%s == %s" % (sargs[0], sargs[1])

class __extend__(types.String):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s == %s" % (sarg1, sarg2)

class __extend__(types.Union):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        if self.compact_union:
            return "%s == %s" % (sarg1, sarg2)
        return "%s.eq(%s)" % (sarg1, sarg2)

class __extend__(types.Struct):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s.eq(%s)" % (sarg1, sarg2)

class __extend__(types.Tuple):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "%s.eq(%s)" % (sarg1, sarg2)


class __extend__(types.Unit):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "True"

class __extend__(types.Ref):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        assert restyp is types.Bool()
        return "supportcode.raise_type_error()"

class __extend__(types.Real):
    def make_op_code_special_eq(self, ast, (sarg1, sarg2), argtyps, restyp):
        return "supportcode.eq_real(machine, %s, %s)" % (sarg1, sarg2)

class __extend__(types.List):
    def make_op_code_special_is_empty(self, ast, (sarg,), argtyps, restyp):
        return "%s is None" % sarg

    def make_op_code_special_hd(self, ast, (sarg,), argtyps, restyp):
        return "%s.head" % sarg

    def make_op_code_special_tl(self, ast, (sarg,), argtyps, restyp):
        return "%s.tail" % sarg

class __extend__(types.Vec):
    def make_op_code_special_vector_access_o_i(self, ast, sargs, argtyps, restyp):
        return "%s[%s]" % tuple(sargs)

    def make_op_code_special_vector_update_o_i_o(self, ast, sargs, argtyps, restyp):
        return "supportcode.vector_update_list(machine, %s)" % ", ".join(sargs)
