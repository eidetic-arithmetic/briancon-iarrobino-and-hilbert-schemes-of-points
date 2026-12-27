"""Small binary prefix test. Scale down 60m by testing support directly."""
from itertools import product
from fractions import Fraction
from common_kernels import act, span, planes, dim

# One-dimensional subobject top and bottom, three-dimensional quotient top.
# The quotient row is injective on the chosen prefix and has mixed relations.
R = ((1, 2, 4), (2, 8, 16), (4, 16, 8))
Z = ((1, 1, 0), (0, 1, 0), (1, 0, 1))
S = (1, 1, 0)
g = 5
tested = 0
for a0 in range(1, 8):
    prefix = [act(r, a0) for r in R]
    if dim(span(prefix)) != 3:
        continue
    for shift in (Z, ((0, 0, 0),)*3):
        z = [act(r, a0) for r in shift]
        B = next(b for b in product(range(2), repeat=5)
                 if [act(b, x) for x in prefix] == z)
        I = span(prefix)
        def reduce_y(y):
            return min(y ^ i for i in I)
        graph = [x + 32*y for x, y in zip(prefix, z)]
        for a1, a2 in product(range(8), repeat=2):
            a = (a1, a2, 0, 0)
            cols = [act(r,x) for x in a for r in R]
            cross = [act(r,x) for x in a for r in shift]
            ranks = []
            for f in product(range(2), repeat=g-1):
                lower = [x ^ (s * t) for x,s,t in zip(cross, S*4,
                         [v for v in f for _ in S])]
                full = dim(span(graph + [x+32*y for x,y in zip(cols, lower)]))
                reduced = dim(span([reduce_y(x)+32*(y^act(B,x))
                                    for x,y in zip(cols, lower)]))
                assert full == 3 + reduced
                ranks.append(reduced)
                tested += 1
            # When rank has a free input coordinate, verify the onto fraction.
            for cutoff in range(4):
                good = [r <= cutoff for r in ranks]
                if max(ranks) <= cutoff or any(
                    all(good[i] == good[i ^ (1 << j)] for i in range(16))
                    for j in range(4)):
                    assert 4 * sum(good[1:]) >= sum(good)
for n in range(2, 6):
    for p in range(n):
        ps = [u for u in planes(range(2**n)) if dim(u) == p]
        for f in range(2**n):
            prob = Fraction(sum(all((x & f).bit_count()%2 == 0 for x in u)
                                for u in ps), len(ps))
            assert prob * 2**p >= Fraction(1,4)
            if f:
                assert prob * 2**p <= 4
print(tested, 'prefix rank identities and binary sampling checks passed')
