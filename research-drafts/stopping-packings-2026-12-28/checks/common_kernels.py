"""Binary replay of common-kernels.tex. Use ordinary Python 3."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product


def span(rows):
    points = {0}
    for row in rows:
        points |= {x ^ row for x in points}
    return frozenset(points)


def planes(space):
    seen = {frozenset([0])}
    for x in space:
        seen |= {u | frozenset(y ^ x for y in u) for u in seen}
    return seen


def dim(u):
    assert len(u).bit_count() == 1
    return len(u).bit_length() - 1


def act(cols, x):
    y = 0
    for j, col in enumerate(cols):
        if x >> j & 1:
            y ^= col
    return y


def replay(S, s):
    # g=c=1, V=W=F_2^2, R=0. Encode each arrow by its two columns.
    p = len(S)
    all_z = frozenset(product(range(4), repeat=p))
    whole = frozenset(range(2**p))
    lattice = planes(whole)
    zero = (0,) * p
    exact = defaultdict(Counter)
    counts = Counter()
    for z in all_z:
        for a, f in product(range(2), range(4)):
            cols = [a * x ^ act(row, f) for x, row in zip(z, S)]
            u = frozenset(i for i in whole if not act(cols, i))
            exact[z][a, u] += 1
            if p - dim(u) <= s:
                counts[z] += 1
    marks = [(a, u) for a in range(2) for u in lattice if p - dim(u) <= s]
    flat, weight = {}, {}
    for m in marks:
        a, u = m
        sizes = {z: sum(n for (b, v), n in exact[z].items()
                        if b == a and u <= v) for z in all_z}
        flat[m] = frozenset(z for z in all_z if sizes[z])
        weight[m] = sizes[zero]
        assert all(n in (0, weight[m]) for n in sizes.values())

    def lives(m, H):
        a, u = m
        val = 0
        for v in lattice:
            if u <= v:
                j = dim(v) - dim(u)
                val += (-1)**j * 2**(j*(j-1)//2) * weight[a,v] * len(H & flat[a,v])
        assert val == sum(exact[z][m] for z in H)
        assert not val or val * 2**(p-dim(u)) >= weight[m] * len(H)
        return val > 0

    states = Counter({all_z: 1})
    D = dim(all_z) - dim(all_z.intersection(*flat.values()))
    for t in range(1, 5):
        new = Counter()
        for H, mass in states.items():
            row = 0
            for m in marks:
                K = H & flat[m]
                if lives(m, K):
                    new[K] += mass * weight[m]
                    row += weight[m] * len(K)
            assert row <= 2**s * sum(counts[z] for z in H)
        states = new
        assert max(counts.values())**t <= sum(states.values()) <= (
            2**(D+s*t) * max(counts.values())**t)
    return counts


def weighted(z):
    # The zero quotient arrow has a one-dimensional target, bit five.
    # A nonzero vector generates dimension one plus its joint image rank.
    # Deduplicate the actual cyclic submodules, including the zero one.
    spaces = set()
    for x in range(64):
        a, f = x & 1, (x >> 1) & 3
        spaces.add(span([x] + [(a * i ^ act(row, f)) << 3
                               for i, row in zip(z, ((1, 2), (2, 3)))]))
    return sum(Fraction(len(u), 4) for u in spaces if dim(u) <= 2)


if __name__ == '__main__':
    S = ((1, 2), (2, 3))
    counts = replay(S, 1)
    print('list counts', Counter(counts.values()))
    ratio = weighted((1, 3)) / weighted((0, 0))
    print('weighted ratio', ratio)
    assert ratio == Fraction(63, 31)
    for S in [((0, 0),)*3, ((1, 2), (2, 3), (1, 1)),
              ((0, 1), (2, 0), (3, 2))]:
        for s in range(3):
            replay(S, s)
    print('All rank, inversion, density and depth checks passed.')
