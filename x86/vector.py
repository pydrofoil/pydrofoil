""" Faster versions of some vector functions of the model. The model computes the
results bit by bit or element by element, and every step makes a new bitvector.
Here most things are done on 64-bit words. """

from rpython.rlib.rarithmetic import r_uint, intmask

from pydrofoil import bitvector


def _word(bv, index):
    return bv.subrange_unwrapped_res(index * 64 + 63, index * 64)


# ____________________________________________________________
# writemasks of AVX-512

def patch_apply_writemask(outx86, name):
    func = getattr(outx86, name)
    assert func.func_code.co_varnames[:4] == (
        "machine", "zwm", "zresult", "zold_dst")

    def apply_writemask(machine, zwm, zresult, zold_dst):
        num_elements = zwm.zbits_width
        size = zresult.size()
        if (num_elements <= 64 and size > 64 and size & 63 == 0 and
                size <= num_elements * 64):
            mask = zwm.zbits_val
            if mask == r_uint(-1) >> (64 - num_elements):
                return zresult # no masking, this is by far the most common case
            return _apply_writemask(
                mask, num_elements, zwm.zzzeroing, zresult, zold_dst)
        return func(machine, zwm, zresult, zold_dst)
    apply_writemask.func_name += "_" + func.func_name
    apply_writemask.model_function = func # for the tests
    setattr(outx86, name, apply_writemask)


def _apply_writemask(mask, num_elements, zeroing, result, old_dst):
    size = result.size()
    element_size = size // num_elements
    elements_per_word = 64 // element_size
    element_mask = r_uint(-1) >> (64 - element_size)
    num_words = size >> 6
    data = [r_uint(0)] * num_words
    for i in range(num_words):
        word_mask = r_uint(0)
        for j in range(elements_per_word):
            if mask & 1:
                word_mask |= element_mask << (j * element_size)
            mask >>= 1
        word = _word(result, i) & word_mask
        if not zeroing:
            word |= _word(old_dst, i) & ~word_mask
        data[i] = word
    return bitvector.GenericBitVector(size, data)


# ____________________________________________________________
# string comparisons of SSE 4.2 (PCMPESTRI, PCMPESTRM, PCMPISTRI, PCMPISTRM)

def _equal_elements(word, element, words):
    """ returns a mask of the elements (8 bytes or 4 words) of word that are
    equal to element """
    if words:
        x = word ^ (element * r_uint(0x0001000100010001))
        low = r_uint(0x7fff7fff7fff7fff)
        # the topmost bits of the elements that are 0
        x = ~(((x & low) + low) | x | low)
        x >>= 15
        return (x | (x >> 15) | (x >> 30) | (x >> 45)) & 0xf
    x = word ^ (element * r_uint(0x0101010101010101))
    low = r_uint(0x7f7f7f7f7f7f7f7f)
    x = ~(((x & low) + low) | x | low)
    return ((x >> 7) * r_uint(0x0102040810204080)) >> 56


def _element(w0, w1, i, words):
    if words:
        if i >= 4:
            return (w1 >> ((i - 4) * 16)) & 0xffff
        return (w0 >> (i * 16)) & 0xffff
    if i >= 8:
        return (w1 >> ((i - 8) * 8)) & 0xff
    return (w0 >> (i * 8)) & 0xff


def _pcmpxstrx(a, la, b, lb, imm8):
    """ returns IntRes2. a and b are the operands with lengths la and lb """
    a0 = _word(a, 0)
    a1 = _word(a, 1)
    b0 = _word(b, 0)
    b1 = _word(b, 1)
    words = intmask(imm8 & 1) != 0
    num = 8 if words else 16
    all_valid = (r_uint(1) << num) - 1
    valid_a = ((r_uint(1) << la) - 1) & all_valid
    valid_b = ((r_uint(1) << lb) - 1) & all_valid
    mode = intmask((imm8 >> 2) & 3)
    res = r_uint(0)
    if mode == 1:
        # ranges: a contains pairs of lower and upper bounds
        flip = r_uint(0)
        if imm8 & 2:
            # signed, flipping the sign bit makes the comparisons unsigned
            flip = r_uint(0x8000) if words else r_uint(0x80)
        for i in range(0, num, 2):
            if not (valid_a >> (i + 1)) & 1:
                break
            lower = _element(a0, a1, i, words) ^ flip
            upper = _element(a0, a1, i + 1, words) ^ flip
            for j in range(num):
                element = _element(b0, b1, j, words) ^ flip
                if lower <= element <= upper:
                    res |= r_uint(1) << j
        res &= valid_b
    else:
        if mode == 3:
            res = all_valid
        for j in range(num):
            # bit i of row is set if element j of b is equal to element i of a
            element = _element(b0, b1, j, words)
            row = (_equal_elements(a0, element, words) |
                   (_equal_elements(a1, element, words) << (num >> 1)))
            valid_bit = (valid_b >> j) & 1
            if mode == 0:
                # equal any
                if valid_bit and row & valid_a:
                    res |= r_uint(1) << j
            elif mode == 2:
                # equal each, elements that are invalid in both are equal
                if valid_bit and (valid_a >> j) & 1:
                    res |= ((row >> j) & 1) << j
                elif not valid_bit and not (valid_a >> j) & 1:
                    res |= r_uint(1) << j
            else:
                # equal ordered: does a occur in b at position k? element j of b
                # has to be equal to element j - k of a, if that is valid
                if not valid_bit:
                    row = r_uint(0)
                mismatches = valid_a & ~row
                for k in range(j + 1):
                    if (mismatches >> (j - k)) & 1:
                        res &= ~(r_uint(1) << k)
    polarity = intmask((imm8 >> 4) & 3)
    if polarity == 1:
        res ^= all_valid
    elif polarity == 3:
        res ^= valid_b
    return res


def patch_pcmpxstrx(outx86):
    func = outx86.func_zpcmpxstrx_core
    assert func.func_code.co_varnames[:6] == (
        "machine", "za", "zla", "zb", "zlb", "zimm8")
    result_class = outx86.Struct_ztuplez3z5bv16_z5bv1_z5bv1_z5bv1_z5bv1

    def pcmpxstrx_core(machine, za, zla, zb, zlb, zimm8):
        res = _pcmpxstrx(za, zla, zb, zlb, zimm8)
        num = 8 if intmask(zimm8 & 1) else 16
        return result_class(
            res,
            r_uint(int(res != r_uint(0))), # CF
            r_uint(int(zlb < num)), # ZF
            r_uint(int(zla < num)), # SF
            res & 1) # OF
    pcmpxstrx_core.model_function = func # for the tests
    outx86.func_zpcmpxstrx_core = pcmpxstrx_core


def patch(outx86):
    for name in dir(outx86):
        if name.startswith("func_zapply_writemask"):
            patch_apply_writemask(outx86, name)
    patch_pcmpxstrx(outx86)
