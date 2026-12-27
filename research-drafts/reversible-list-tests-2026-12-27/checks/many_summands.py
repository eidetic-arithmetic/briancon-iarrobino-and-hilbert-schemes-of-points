"""Check the finite linear algebra in many-summands.tex on prime fields.

Run leancap-run python3 -B research/local-algebras/checks/many_summands.py.
The counts test identities in the argument, not its asymptotic constants.
"""
from collections import Counter
from itertools import product
from math import isqrt
from random import Random

from outer_blocks import I, hom
from random_planes import perp, systems
from rank_updates import joint, mv, rank, transpose, unit, vectors
from span_loss import planes, row_space


def span(q, basis, n):
    if not basis:
        return [(0,)*n]
    return [mv(q, transpose(basis), v) for v in vectors(q, len(basis))]


def retractions():
    """All output matrices, subimages, right inverses on these subimages."""
    tests = corrections = 0
    for q, n, m in ((2, 4, 3), (3, 3, 2)):
        for data in vectors(q, m*n):
            G = [data[i:i+m] for i in range(0, n*m, m)]
            B = row_space(G, q, m)
            t = len(B)
            if t <= 1:
                continue
            coord = {mv(q, transpose(B), v): v for v in vectors(q, t)}
            for d in range(1, t):
                for U in planes(q, t, d):
                    seen = set()
                    for kernel in planes(q, t, t-d):
                        if rank(q, U+kernel) < t:
                            continue
                        proj = {}
                        for v, k in product(span(q, U, t), span(q, kernel, t)):
                            proj[tuple((a+b) % q for a, b in zip(v, k))] = v
                        R = tuple(mv(q, transpose(B), proj[coord[col]]) for col in G)
                        assert rank(q, R) == d
                        assert rank(q, [tuple((a-b) % q for a, b in zip(u, v))
                                        for u, v in zip(G, R)]) == t-d
                        seen.add(R)
                    assert len(seen) == q**(d*(t-d))
                    tests += 1
                    corrections += len(seen)
    print(f"{tests:,} subimages, {corrections:,} distinct corrections within subimages")


def ceiling_theta(n):
    return (3*n-isqrt(5*n*n)+1)//2


def peeled():
    """Test slope, restriction to H, and splitting by direct linear algebra."""
    total = failures = 0
    for q, n, m in ((2, 2, 2), (3, 1, 2)):
        J = I(q, 2)
        for A in systems(q, 3, n, m):
            if any(rank(q, joint(q, A, P)) < ceiling_theta(d)
                   for d in range(1, n+1) for P in planes(q, n, d)):
                continue
            bases = hom(q, (n, m, A), J)
            source = n*J[0]+m*J[1]
            target = 3*n*J[1]
            assert source-len(bases) == target
            dual = tuple(transpose(a) for a in A)
            for d in range(m+1):
                for H in planes(q, m, d):
                    # Rank of A^* on H and theta times it, projected to integers.
                    v = rank(q, joint(q, dual, H))
                    assert n-v <= (3*(m-d)+isqrt(5*(m-d)**2))//2
            for f in span(q, bases, m*J[1]):
                if not any(f):
                    continue
                T = tuple(f[j:j+m] for j in range(0, len(f), m))
                r = rank(q, T)
                K = perp(q, m, T)
                for d in range(m+1):
                    for H in planes(q, m, d):
                        restricted = rank(q, tuple(mv(q, T, a) for a in H))
                        new_z = rank(q, [*H, *K])-d
                        z = m-d
                        assert z-new_z == r-restricted
                        total += 1
                        if 2*restricted < r:
                            assert 2*(z-new_z) > r
                            failures += 1
    assert 0 < failures < total
    print(f"{total:,} restricted maps, {failures:,} tests requiring descent")


def lifts():
    """Enumerate possible draws and test simultaneous lifting and restoration."""
    rng = Random(7193)
    extra = Random(7139)
    ncases = nonpure = 0
    for q, widths in ((2, (2, 2, 1)), (3, (2, 1, 1))):
        y = sum(widths)
        for s in range(1, y+1):
            for image in planes(q, y, s):
                full = span(q, image, y)
                lifted = []
                pure = []
                zsum = start = 0
                for u in widths:
                    end = start+u
                    suffix = [v for v in full if not any(v[:start])]
                    H = {v[start:end] for v in suffix}
                    zsum += u-rank(q, list(H))
                    e = rng.randrange(u+1)
                    sub = rng.choice(list(planes(q, u, e)))
                    allowed = set(span(q, sub, u))
                    draws = [v for v in suffix if v[start:end] in allowed]
                    freq = Counter(v[start:end] for v in draws)
                    assert set(freq) == H & allowed and len(set(freq.values())) == 1
                    assert len(draws)*q**(y-s) >= q**(e+y-end)
                    # Keep all independent projected draws from a sample with repeats.
                    block = []
                    for v in rng.choices(draws, k=5):
                        w = v[start:end]
                        if rank(q, block+[w]) > len(block):
                            block.append(w)
                            lifted.append(v)
                            pure.append((0,)*start + w + (0,)*(y-end))
                    start = end
                assert zsum == y-s
                d = len(lifted)
                assert rank(q, lifted) == rank(q, pure) == d
                assert rank(q, lifted+image)-d == s-d
                # Lifting a split output costs at most d, even for other lists.
                output = [tuple(rng.randrange(q) for _ in range(y)) for _ in range(s)]
                output.extend(tuple(extra.randrange(q) for _ in range(y)) for _ in range(y-s+1))
                if rank(q, output+pure)-d <= s-d:
                    assert rank(q, output) <= s
                if rank(q, pure+lifted) > d:
                    nonpure += 1
                ncases += 1
    assert nonpure
    print(f"{ncases:,} flags, {nonpure:,} distinct lifted and pure spans")


def free_columns():
    """Take arbitrary spaces, find the minimal block, restore in both orders."""
    rng = Random(20033)
    cases = borders = both = 0
    for q, m, n in ((2, 3, 3), (3, 3, 2), (2, 2, 2)):
        def vec():
            return tuple(rng.randrange(q) for _ in range(m*n))

        def as_rows(v):
            return tuple(v[i:i+n] for i in range(0, m*n, n))

        for rep in range(85):
            E = row_space([vec() for _ in range(rep % (m*n+1))], q, m*n)
            D = [as_rows(v) for v in perp(q, m*n, E)]
            K = row_space((r for d in D for r in d), q, n)
            L = row_space((r for d in D for r in transpose(d)), q, m)
            a, b = len(L), len(K)
            borders += (a, b) != (m, n)
            both += 0 < a < m and 0 < b < n
            for z in [(0,)*(m*n), vec()]:
                items = [as_rows(tuple((x+y) % q for x, y in zip(v, z)))
                         for v in span(q, E, m*n)]
                blocks = {tuple(mv(q, L, mv(q, A, k)) for k in K) for A in items}
                assert len(blocks)*q**(m*n-a*b) == len(items)
                for axis in (0, 1):
                    sizes = [a, b]
                    values = Counter(rank(q, B) for B in blocks)
                    for j in (axis, 1-axis):
                        while sizes[j] < [m, n][j]:
                            d = sizes[1-j]
                            new = Counter()
                            for r, amount in values.items():
                                new[r] += amount*q**r
                                new[r+1] += amount*(q**d-q**r)
                            sizes[j] += 1
                            values = +new
                    assert values == Counter(rank(q, A) for A in items)
                    cases += 1
    assert both
    print(f"{cases} cumulative restorations, {borders} free borders, {both} two-sided")



if __name__ == "__main__":
    free_columns()
    lifts()
    peeled()
    retractions()
