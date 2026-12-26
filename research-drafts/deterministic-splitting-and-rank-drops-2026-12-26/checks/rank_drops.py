"""Finite checks for rank-drops.tex. Standard library only, vectors over F_2."""
from itertools import product
from math import prod


def rank(vectors):
    pivots = {}
    for x in vectors:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def planes(n):
    levels = [{frozenset([0])}]
    for _ in range(n):
        levels.append({u | frozenset(x ^ v for v in u)
                       for u in levels[-1] for x in range(1 << n) if x not in u})
    return levels


def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    return prod((1 << (n-i)) - 1 for i in range(k)) // prod(
        (1 << (k-i)) - 1 for i in range(k))


def multiplicity():
    cases = 0
    for n in range(7):
        for i, level in enumerate(planes(n)):
            assert len(level) == gaussian(n, i)
            for b in range(n+1):
                mask = (1 << b) - 1
                rs = [rank(v & mask for v in u) for u in level]
                for c in range(i+1):
                    z = min(i, c)
                    bound = gaussian(n-b, i-z)*gaussian(n-i+z, z)
                    assert sum(r <= c for r in rs) <= bound
                    for h in range(b, n-i+1):
                        assert bound <= 16*gaussian(n-h, i)*2**((n-h)*(h-b)+n*c)
                        cases += 1
    return cases


def apply(cols, v):
    result = 0
    while v:
        i = v.bit_length()-1
        result ^= cols[i]
        v ^= 1 << i
    return result


def expanders():
    # [I,J,J^t] in size 3 has strict expansion on every proper nonzero plane.
    n = 3
    arrows = ((1, 2, 4), (2, 4, 0), (0, 1, 2))
    row = sum(arrows, ())
    rel = [x for x in range(1 << (3*n)) if not apply(row, x)]

    def growth(vs):
        return rank(apply(a, v) for a in arrows for v in vs)

    subspaces = planes(n)
    assert all(growth(u) > i for i in (1, 2) for u in subspaces[i])
    counts = {}
    for f in product(range(8), repeat=3):
        g = tuple(apply(a, x) for a in arrows for x in f)
        ker = [v for v in range(8) if not apply(f, v)]
        r = rank(apply(g, x) for x in rel)
        assert r >= growth(ker) + growth(f) - n
        if not r:
            assert rank(g) in (0, n)
        counts[r] = counts.get(r, 0)+1
    assert counts[0] == 2
    # Check both prices and actual left-output rank on every balanced cut
    # of every projected node (using each possible complementary summand).
    cuts = 0
    for dim in (2, 3):
        for e in subspaces[dim]:
            for comp in subspaces[n-dim]:
                if len(e & comp) != 1:
                    continue
                pe = {v ^ u: v for v in e for u in comp}
                def cube(projection, x):
                    return sum(projection[(x >> (n*j)) & 7] << (n*j)
                               for j in range(3))
                he = {cube(pe, x) for x in rel} & set(rel)
                for i in range(1, dim):
                    for b in subspaces[i]:
                        if not b <= e:
                            continue
                        for d in subspaces[dim-i]:
                            if not d <= e or len(b & d) != 1:
                                continue
                            pb = {v ^ u: v for v in b for u in d}
                            test = rank(apply(row, cube(pb, x)) for x in he)
                            overlap = growth(b)+growth(d)-growth(e)
                            mixed = rank(he)-rank(x for x in he if cube(pb, x) == x)
                            mixed -= rank(x for x in he if not cube(pb, x))
                            assert test <= min(overlap, mixed)
                            cuts += 1
    return counts, cuts


if __name__ == '__main__':
    print("Marked multiplicity cases", multiplicity())
    histogram, cuts = expanders()
    print("Restriction ranks among 512 parameters", sorted(histogram.items()))
    print("Balanced cuts with complements", cuts)
