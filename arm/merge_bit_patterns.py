"""
usage: merge_bit_patterns.py file.sail...

The instruction decoding of the ARM model uses bitvector patterns like

    [_, bitzero, bitone, _, _]

Sail 0.20 compiles those to a separate comparison for every bit, which makes
the decoding functions huge. Rewrite them (in place) to the equivalent

    ((_ : bits(1)) @ 0b01 @ (_ : bits(2)))

which needs only a single comparison for every group of neighbouring constants.
"""
from __future__ import print_function
import io
import itertools
import re
import sys

BIT = r"(?:_|bitzero|bitone)"
PATTERN = re.compile(r"\[\s*%s(?:\s*,\s*%s)+\s*\]" % (BIT, BIT))


def rewrite_pattern(match):
    bits = [bit.strip() for bit in match.group(0)[1:-1].split(",")]
    parts = []
    for is_wild, group in itertools.groupby(bits, lambda bit: bit == "_"):
        group = list(group)
        if is_wild:
            parts.append("(_ : bits(%s))" % len(group))
        else:
            digits = ["1" if bit == "bitone" else "0" for bit in group]
            parts.append("0b" + "".join(digits))
    if len(parts) == 1:
        return parts[0]
    return "(" + " @ ".join(parts) + ")"


def rewrite(source):
    return PATTERN.sub(rewrite_pattern, source)


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        with io.open(filename, encoding="utf-8") as f:
            source = f.read()
        with io.open(filename, "w", encoding="utf-8") as f:
            f.write(rewrite(source))
