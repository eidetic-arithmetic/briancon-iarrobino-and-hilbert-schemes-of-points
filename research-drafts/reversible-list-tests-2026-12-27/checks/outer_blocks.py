"""Finite-field tests for outer-blocks.tex.

Run leancap-run python3 -B research/local-algebras/checks/outer_blocks.py.
The checks use prime fields. A triple is (source dimension, target dimension,
tuple of three matrices). Zero-dimensional vertices are allowed.
"""
from collections import Counter
from itertools import product
from random import Random

from fixed_span import gaussian, planes
from rank_updates import joint, mv, rank, transpose, unit, vectors
from random_planes import perp
from span_loss import row_space


def I(q, i):
    n, b, arrows = 1, 0, ((), (), ())
    for _ in range(i):
        kernel = perp(q, 3*n, tuple(sum(rows, ()) for rows in zip(*arrows)))
        lower = transpose(kernel)
        arrows = tuple(lower[j*n:(j+1)*n] for j in range(3))
        n, b = len(kernel), n
    return n, b, arrows


def stack(q, triple):
    """The columns of the joint column map."""
    n, b, A = triple
    return tuple(tuple(sum((mv(q, a, v) for a in A), ())) for v in unit(n))


def reflection(q, triple):
    n, b, A = triple
    lower = perp(q, 3*b, stack(q, triple))
    reflected = tuple(tuple(row[j*b:(j+1)*b] for row in lower) for j in range(3))
    return b, len(lower), reflected


def hom(q, source, target):
    """Basis of possible bottom maps, flattened in row order.

    The target has injective joint column, so this tests maps on both vertices.
    """
    n, b, As = source
    N, B, Bs = target
    columns = stack(q, target)
    assert rank(q, columns) == N
    checks = []
    for ann in perp(q, 3*B, columns):
        for u in unit(n):
            out = [mv(q, a, u) for a in As]
            checks.append(tuple(sum(ann[i*B+j]*out[i][t] for i in range(3)) % q
                                for j in range(B) for t in range(b)))
    return perp(q, b*B, checks)


def evaluation(q, cols, v):
    return tuple(tuple(sum(x*y for x, y in zip(row[j:j+len(v)], v)) % q
                       for j in range(0, len(row), len(v))) for row in cols)


def reflection_checks():
    sizes = [0, 1, 3, 8, 21, 55]
    cnt = nonzero = interior = 0
    for q in (2, 3):
        blocks = [I(q, i) for i in range(5)]
        for i in range(1, 5):
            assert blocks[i][:2] == (sizes[i+1], sizes[i])
            assert reflection(q, blocks[i])[:2] == blocks[i-1][:2]
        for j, i in product(range(5), range(1, 4)):
            source = blocks[j]
            H = hom(q, source, blocks[i])
            dim = sizes[j-i+1] if j >= i else 0
            assert len(H) == dim
            cnt += 1
            if not H or dim > 4:
                continue
            for c in vectors(q, dim):
                if not any(c):
                    continue
                v = mv(q, transpose(H), c)
                b = source[1]
                M = tuple(v[j:j+b] for j in range(0, len(v), b))
                assert rank(q, M) == sizes[i]
                nonzero += 1

        # A single line meeting the simultaneous morphism test for I4 + I3.
        H4 = hom(q, blocks[4], blocks[3])
        H3 = hom(q, blocks[3], blocks[3])
        assert len(H4)+len(H3) < sizes[3]
        rng = Random(913*q)
        good = 0
        for _ in range(1000):
            u = tuple(rng.randrange(q) for _ in range(sizes[4]))
            v = tuple(rng.randrange(q) for _ in range(sizes[3]))
            images = evaluation(q, H4, u)+evaluation(q, H3, v)
            good += rank(q, images) == len(H4)+len(H3)
        assert good
        print(f"q={q}: {good}/1000 vectors kill all maps from the quotient to I3")

        # Test the no-preinjective-summand formula independently by subobjects.
        rng = Random(q*51)
        for a, b in ((1, 1), (2, 1), (3, 2), (2, 3), (2, 2)):
            allplanes = [(t, U) for t in range(1, a+1) for U in planes(q, a, t)]
            for _ in range(30):
                A = tuple(tuple(tuple(rng.randrange(q) for _ in range(a))
                                for _ in range(b)) for _ in range(3))
                okay = True
                for t, U in allplanes:
                    r = rank(q, joint(q, A, U))
                    if r < t and r*r-3*t*r+t*t > 0:
                        okay = False
                        break
                if not okay:
                    continue
                for i in range(1, 4):
                    assert len(hom(q, (a, b, A), blocks[i])) == b*sizes[i]-a*sizes[i-1]
                    interior += 1
    print(f"{cnt} pairs of real blocks, {nonzero} nonzero maps and {interior} Hom dimensions")


def marked(q, A, first, last):
    """All conditional Gaussian moments on identical sets of frames."""
    n = len(A[0][0])
    counts = Counter()
    first_width, last_width = first, last
    for t in range(n+1):
        for U in planes(q, n, t):
            P = row_space((v[:first_width] for v in U), q, first_width)
            # The last block is disjoint from the first block. Recover the
            # intersection from vectors with zero earlier coordinates.
            J = row_space((v[-last_width:] for v in U if not any(v[:-last_width])),
                          q, last_width)
            r = rank(q, joint(q, A, U))
            for side, label in (("projection", P), ("intersection", J)):
                if side == "projection":
                    arrows = tuple(tuple(tuple(x[:first]) for x in b[:first]) for b in A)
                    v = n-first+rank(q, joint(q, arrows, label))
                else:
                    arrows = tuple(tuple(tuple(x[-last:]) for x in b[-last:]) for b in A)
                    v = 3*(t-len(J))+rank(q, joint(q, arrows, label))
                assert r <= v
                for k in range(v+1):
                    counts[side, t, label, k] += gaussian(q, v-r, k)
    return counts


def conditional():
    tests = strict = 0
    rng = Random(9022)
    for q, n in ((2, 5), (3, 4)):
        for _ in range(12):
            # First and last summands are already detached. Split a middle flag.
            A = tuple(tuple(tuple(rng.randrange(q) if (i == j or 0 < j < i < n-1)
                                  else 0 for j in range(n)) for i in range(n))
                      for _ in range(3))
            B = tuple(tuple(tuple(x if i == j else 0 for j, x in enumerate(row))
                            for i, row in enumerate(b)) for b in A)
            lhs, rhs = marked(q, A, 1, 1), marked(q, B, 1, 1)
            assert lhs.keys() == rhs.keys()
            for key in lhs:
                assert lhs[key] <= rhs[key]
                strict += lhs[key] < rhs[key]
                tests += 1
    assert strict
    print(f"{tests:,} moments with projection or intersection retained, {strict:,} strict")


if __name__ == "__main__":
    reflection_checks()
    conditional()
