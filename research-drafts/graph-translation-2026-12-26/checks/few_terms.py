"""Replay the two-term and rectangular tests (few-terms.tex).

Use leancap-run python3 -B research/local-algebras/checks/few_terms.py.
Only prime fields are used here. The proofs work over every finite field.
"""
from itertools import product

from rank_updates import (elementary, joint, mul, mv, phi, rank,
                          transpose, unit, vectors)
from span_loss import planes, row_space


def pencil_blocks():
    # For the two kinds of singular blocks check all subspaces.
    checked = 0
    for q, width in ((2, 5), (3, 4)):
        for w in range(1, width):
            side = unit(w)
            zero = ((0,)*w,)
            tall = (side+zero, zero+side)
            for n, ts, defect in [(w, tall, 0), (w+1, tuple(map(transpose, tall)), 1)]:
                for v in range(n+1):
                    for b in planes(q, n, v):
                        assert rank(q, joint(q, ts, b)) >= v-defect
                        checked += 1
    print(f"{checked:,} restrictions to subspaces of singular blocks")


def combine(q, ts, coeff):
    return tuple(mv(q, transpose(rows), coeff) for rows in zip(*ts, strict=True))


def selected_family():
    # Multiplication by t on each copy of F_q[t]/(t^3-t-1).
    for q, m in product((2, 3), (2, 4)):
        assert all((t**3-t-1) % q for t in range(q))
        a = 3*m
        half = a//2
        A = tuple(tuple(int(i == j+1 and i % 3 != 0
                            or j % 3 == 2 and j-i in (1, 2))
                        for j in range(a)) for i in range(a))
        I, B = unit(a), mul(q, A, A)
        ts = (I, A, B)
        s1 = tuple(tuple(-x % q for x in r+s[:half]) for r, s in zip(A, B))
        s2 = tuple(r + (0,)*half for r in I)
        s3 = tuple((0,)*a + r[:half] for r in I)
        ss = (s1, s2, s3)
        assert rank(q, s3) == half
        assert tuple(r[:a] for r in s2) == I
        assert not any(any(r[:a]) for r in s3)
        for coeff in vectors(q, 3):
            if any(coeff):
                assert rank(q, combine(q, ts, coeff)) == a
                assert rank(q, combine(q, ss, coeff)) >= half
        dual = tuple(map(transpose, ss))
        outputs = [sum(phi(q, ts, dual, f), ()) for f in elementary(a+half, a)]
        assert a*a-rank(q, outputs) == 3*m*m
        support = rank(q, joint(q, ts, I))+rank(q, joint(q, dual, I))
        assert 3*a-support == half
        n, y, e = 2*a+half, 3*a, 2*a+half
        assert 64*(a+half)*2*a + 32*(y-n)*(e-y) - 4*(n+y)**2 == 63*a*a
        print(f"q={q}, {m} copies, codimension {3*m*m}, support deficit {half}")


def row_price():
    # Include all preimages J of each enlarged J' and their exact multiplicities.
    tested = 0
    for q, n in product((2, 3, 5), range(1, 10)):
        for mc in (0, n, 8*n):
            me = 18*n - mc

            def full(r):
                ans = 1
                for i in range(r):
                    ans *= q**me-q**i
                return ans

            for r1 in range(n+1):
                for r in range(r1+1):
                    delta = r1-r
                    num, den = 1, 1
                    for i in range(r):
                        num *= q**r1-q**i
                        den *= q**r-q**i
                    assert num % den == 0
                    assert (num//den)*full(r)*q**((n+mc)*delta) <= 16*full(r1)
                    tested += 1
    print(f"{tested:,} exact exterior row comparisons")


def tilts():
    checked = 0
    for n in range(51, 161):
        for h in range(n-50):
            k = n-h
            assert 2*n-h >= 2*k and 9*n-h >= 9*k
            for delta in range(-3, 4):
                assert 23+(k-40)*delta < max(1, delta)*k
                checked += 1
    for k, d in product((1, 2, 40, 41, 200), range(121)):
        def price(u):
            return (k-40)*u-d*min(u, d+2)
        for u in range(2, 2*d+12):
            for delta in (1, 2):
                assert 23+price(u)-price(u-delta) < delta*(k+u-delta-d)
                checked += 1
    print(f"{checked:,} tilt and margin checks")


def binary_two_terms():
    # Exhaust pairs of binary square pencils of size 2 with both
    # tuples jointly injective. Count distinct translates of each image.
    q = 2
    mats = tuple((v[:2], v[2:]) for v in vectors(q, 4))
    pencils = [pair for pair in product(mats, repeat=2) if rank(q, sum(pair, ())) == 2]
    images = set()
    for ts, dual in product(pencils, repeat=2):
        basis = [sum(phi(q, ts, dual, f), ()) for f in elementary(2, 2)]
        images.add(row_space(basis, q, 4))
    bad, total = 0, 0
    for e in images:
        points = [mv(q, transpose(e), v) for v in vectors(q, len(e))] if e else [(0,)*4]
        seen = set()
        for z in vectors(q, 4):
            if z in seen:
                continue
            coset = {tuple(x^y for x, y in zip(z, v)) for v in points}
            seen.update(coset)
            low = sum(rank(q, (v[:2], v[2:])) <= 1 for v in coset)
            if not any(z):
                center = low
            assert low <= 4*center   # kernel-line incidence
            bad += int(low > center)
            total += 1
        assert len(seen) == 16
    print(f"{len(pencils)**2:,} pairs, {len(images)} images, "
          f"{total} cosets, {bad} strict increases at rank one")


if __name__ == "__main__":
    pencil_blocks()
    selected_family()
    row_price()
    tilts()
    binary_two_terms()
