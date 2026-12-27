"""Finite checks for Sections 6--8 of middle-module.tex.

Run leancap-run python3 -B research/local-algebras/checks/middle_projections.py.
"""

from collections import Counter
from itertools import combinations_with_replacement, product

from middle_module import comm, gauss, jordan, parts, reduce_by
from middle_module import rank as binary_rank
from rank_updates import add, elementary, mul, rank, unit
from square_zero import flatten, negative


def idempotents(size):
    """Keep the diagonal rank in the two inequalities, even when it is needed."""
    count = Counter()
    for h in range(1, 2 * size + 1):
        blocks = {
            (m, n, j): [
                (b, b * (n - m + h + j - b), min(m, h - b + j))
                for b in range(j, min(h, n) + 1)
            ]
            for m, n in product(range(size + 1), repeat=2)
            for j in range(min(m, n, h) + 1)
        }
        for pair in combinations_with_replacement(blocks, 2):
            m = sum(b[0] for b in pair)
            n = sum(b[1] for b in pair)
            if m < n or n < h or any(x + y - j > m + n - h for x, y, j in pair):
                continue
            scores = [
                ((f + g, -b - c), a + d)
                for b, f, a in blocks[pair[0]]
                for c, g, d in blocks[pair[1]]
                if b + c >= h
            ]
            best = max(scores)[0]
            assert all(ad >= h for score, ad in scores if score == best)
            count["new" if any(x + y > m + n - h for x, y, j in pair) else "old"] += 1
    print("idempotent cases", count, flush=True)


def panels(n, m):
    """Enumerate entire binary commutator cosets, including nonzero translates.

    Use nilpotent and idempotent Jordan bases. The left pivot deletion after
    projecting to coker Q is just a bit mask. Deficiencies are computed via
    ranks of restrictions/projections, avoiding a choice of pivot spaces.
    """
    totals = Counter()
    for ni in (False, True):

        def actions(size, ni=ni):
            if ni:
                yield from map(jordan, parts(size))
            else:
                for i in range(size + 1):
                    yield tuple(1 << j if j < i else 0 for j in range(size))

        for p, q in product(actions(n), actions(m)):
            u, v = binary_rank(p), binary_rank(q)
            if not 0 < u + v <= n:
                continue
            cols = [i for i, x in enumerate(p) if not x]
            mask = (1 << m) - 1 - sum(q)
            directions = comm(n, m, p, q)
            counts = {}
            for word in range(1 << (m * n)):
                mat = tuple(word >> (j * m) & ((1 << m) - 1) for j in range(n))
                sub = tuple(mat[j] for j in cols)
                r = binary_rank(x & mask for x in sub)
                if r + u + v > n:
                    continue
                a = r + v - binary_rank(sub)
                b = r + u - binary_rank(x & mask for x in mat)
                s = binary_rank(mat)
                assert r + u + v - a - b <= s <= r + u + v
                key = reduce_by(word, directions)
                if key not in counts:
                    counts[key] = r, Counter()
                assert r == counts[key][0]
                counts[key][1][a, b, s] += 1
            for r, hist in counts.values():
                size = 1 << len(directions)
                assert hist.total() == size
                ab = Counter()
                for (a, b, s), number in hist.items():
                    ab[a, b] += number
                for (a, b), number in ab.items():
                    equations = a * (n - u - r) + b * (m - v - r) - a * b
                    assert number * (1 << equations) <= size * gauss(v, a) * gauss(u, b)
                for h in range(u + v + r, n + 1):
                    total = sum(gauss(n - s, n - h) * z for (_, _, s), z in hist.items())
                    assert total <= 576 * size * (1 << ((n - h) * (h - u - v - r)))
                    totals["nilpotent" if ni else "idempotent"] += 1
    print("two panels", n, m, totals, flush=True)


def stack(*rows):
    return tuple(y for row in rows for y in row)


def blocks(*rows):
    return tuple(
        tuple(t for a in line for t in a) for row in rows for line in zip(*row, strict=True)
    )


def joint(q, a):
    I = unit(a)
    D = ((0,) * a,) + I[1:]
    O = ((0,) * a,) * a
    J = negative(q, I)
    T = (
        blocks((O, J, O), (O, O, O), (O, O, O), (D, O, O)),
        blocks((O, O, J), (O, O, O), (O, O, O), (O, O, O)),
        blocks((I, O, O), (O, I, O), (O, O, I), (O, O, O)),
    )
    S = (
        blocks((O, O), (O, O), (I, O)),
        blocks((O, O), (O, O), (O, I)),
        blocks((I, O), (O, I), (O, O)),
    )
    assert rank(q, stack(*T)) == 3 * a

    def equations(G):
        return add(q, *(mul(q, mul(q, t, G), s) for t, s in zip(T, S, strict=True)))

    full = list(elementary(3 * a, 3 * a))
    points = list(elementary(a, a))
    basis = [
        blocks((U, V, W), (O, O, U), (O, O, V))
        for U, V, W in (
            [(M, O, O) for M in points]
            + [(O, M, O) for M in points]
            + [(O, O, M) for M in points[:a]]
        )
    ]
    assert len(basis) == 2 * a * a + a
    assert rank(q, [flatten([g]) for g in basis]) == len(basis)
    assert all(not any(flatten([equations(g)])) for g in basis)
    assert rank(q, [flatten([equations(g)]) for g in full]) == 9 * a * a - len(basis)
    first = blocks((O, I, O), (O, O, O), (O, O, O))
    second = blocks((O, O, I), (O, O, O), (O, O, O))
    third = blocks((O, O, O), (O, O, I), (O, O, O))
    for P, Q in ((first, second), (second, third)):
        assert all(mul(q, P, g) == mul(q, g, Q) for g in basis)
        assert rank(q, [flatten([mul(q, P, g)]) for g in basis]) == a * a
    assert (
        rank(q, [flatten([mul(q, first, g), mul(q, second, g)]) for g in basis]) == 2 * a * a
    )
    # Solve for arbitrary intertwining pairs, with no block constraints.
    left = [flatten(mul(q, H, g) for g in basis) for H in full]
    right = [flatten(mul(q, g, H) for g in basis) for H in full]
    assert rank(q, left + right) == 18 * a * a - 3
    print("joint test", q, a, "dual dimension", len(basis), "joint kernel", a, flush=True)


if __name__ == "__main__":
    for p in (2, 3, 5):
        for size in (2, 3):
            joint(p, size)
    for n, m in ((2, 3), (3, 3), (3, 4), (4, 4)):
        panels(n, m)
    idempotents(8)
