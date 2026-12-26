"""Replay near-full.tex from the root with

leancap-run python3 -B research/local-algebras/checks/near_full.py
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from random import Random

from fixed_span import gaussian
from graph_blocks import graph_weight
from rank_updates import add, dot, mv, observed, perp, phi, rank, transpose, vectors
from span_loss import row_space


def combine(q, ts, w):
    return tuple(tuple(dot(col, w) % q for col in zip(*rows))
                 for rows in zip(*ts))


def space(q, width, rows):
    return row_space(rows, q, width)


def contains(q, basis, v):
    return len(space(q, len(v), [*basis, v])) == len(basis)


def gap(q, ts, B, L):
    p, a = len(ts), len(ts[0])
    images = {w: [mv(q, combine(q, ts, w), v) for v in B] for w in vectors(q, p)}
    H, D = (), ()
    while True:
        w = next((w for w, rows in images.items()
                  if not contains(q, H, w) and rank(q, rows) <= len(D)+L), None)
        if w is None:
            break
        H = space(q, p, [*H, w])
        D = space(q, a, [*D, *images[w]])
        assert len(D) <= (2**len(H)-1)*L
    return H, D


def check_update(q, ts, dual, f, L, stats):
    p, a, c = len(ts), len(ts[0]), len(dual[0])
    n, m = len(ts[0][0]), len(dual[0][0])
    G = phi(q, ts, dual, f)
    B = perp(q, n, G)
    I = space(q, m, transpose(G))
    H, D = gap(q, ts, B, L)
    A = perp(q, p, H)
    E = space(q, m, (x for w in A for x in combine(q, dual, w)))
    if any(not contains(q, I, v) for v in E):
        kind = "image"
    else:
        F = [v for v in vectors(q, n) if contains(q, E, mv(q, G, v))]
        weak = [combine(q, ts, w) for w in H]
        if any(not contains(q, D, mv(q, t, v)) for t in weak for v in F):
            kind = "right inverse"
        else:
            kind = "cut"
            F0 = [v for v in F if all(not any(mv(q, t, v)) for t in weak)]
            assert len(F) == q**(len(B)+len(E))
            assert len(F0)*q**(p*len(D)) >= len(F)
            for b in range(c):
                e = tuple(int(i == b) for i in range(c))
                for v in space(q, n, F0):
                    for i in range(a):
                        vout = [sum(t[i][j]*v[j] for j in range(n)) % q for t in ts]
                        assert contains(q, E, mv(q, transpose(combine(q, dual, vout)), e))
    total = escaped = 0
    for x in vectors(q, a):
        if any(mv(q, D, x)):
            continue
        for y in vectors(q, c):
            g = add(q, f, tuple(tuple(i*u for u in x) for i in y))
            G1 = phi(q, ts, dual, g)
            B1 = perp(q, n, G1)
            P1 = observed(q, ts, B1, x)
            total += q**len(D)
            if all(contains(q, P1, v) for v in A):
                continue
            escaped += q**len(D)
            w = next(w for w in perp(q, p, P1) if not contains(q, H, w))
            tw = combine(q, ts, w)
            rho = rank(q, [mv(q, tw, v) for v in B1])
            assert all(dot(x, mv(q, tw, v)) % q == 0 for v in B1)
            assert rho > len(D)+L-p
    assert total == q**(a+c)
    if kind != "cut":
        assert 4*escaped >= total
    stats[kind, bool(D)] += 1


def changes():
    stats = Counter()
    rng = Random(7322923)
    for q, p, L in product((2, 3), (1, 2, 3, 4), (0, 1)):
        n, m, a, c = 3, 3, 3, 2

        def matrix(rows, cols):
            return tuple(tuple(rng.randrange(q) for _ in range(cols)) for _ in range(rows))

        for i in range(48):
            ts = tuple(matrix(a, n) for _ in range(p))
            dual = tuple(matrix(c, m) for _ in range(p))
            f = matrix(c, a) if i % 3 else ((0,)*a,)*c
            check_update(q, ts, dual, f, L, stats)
    # Force a nonzero price together with escape through the right inverse.
    ts = (((1, 0, 0, 0, 0), (0, 1, 0, 0, 0), (0, 0, 1, 0, 0), (0, 0, 0, 1, 0)),
          ((1, 0, 0, 0, 0), (0, 0, 0, 0, 1), (0, 0, 0, 0, 0), (0, 0, 0, 0, 0)))
    dual = (((1, 0), (0, 0)), ((0, 1), (1, 0)))
    f = ((0, 0, 0, 0), (0, 1, 0, 0))
    for q in (2, 3):
        check_update(q, ts, dual, f, 1, stats)
    assert stats["right inverse", True] >= 2
    print("Cases by test and nonzero conditioning cost", dict(stats))
    assert all(sum(stats[s, b] for b in (True, False))
               for s in ("image", "right inverse", "cut"))


def flags():
    """Test both marks through two successive splittings of independent flags."""
    rng = Random(932887)
    checks = Counter()
    q = 2

    def arrows(height, width, p):
        # Rows are ordered by ascending filtration index.
        return tuple(tuple(tuple(rng.randrange(2) if i <= j else 0
                                 for j in range(width)) for i in range(height)) for _ in range(p))

    def split(fs):
        return tuple(tuple(tuple(x if i == j else 0 for j, x in enumerate(row))
                           for i, row in enumerate(f)) for f in fs)

    for n, m, p in product((2, 3, 4), (2, 3, 4), (2, 3, 4)):
        for _ in range(8):
            a = c = 2
            t, s = arrows(a, n, p), arrows(m, c, p)
            z = tuple(tuple(rng.randrange(2) for _ in range(n)) for _ in range(m))
            laws = []
            for A, B, shift in [(t, s, z), (t, s, ()), (split(t), s, ()),
                                (split(t), split(s), ())]:
                hist = Counter()
                for v in vectors(q, a*c):
                    f = (v[:a], v[a:])
                    value = phi(q, A, tuple(map(transpose, B)), f)
                    hist[rank(q, add(q, shift, value) if shift else value)] += 1
                laws.append(hist)
            for width in (n, m):
                for k in range(1, width+1):
                    marks = [sum(num*gaussian(q, width-j, k) for j, num in law.items())
                             for law in laws]
                    assert marks == sorted(marks)
                    checks["dual or kernel"] += 1
                    checks["strict"] += marks[0] < marks[-1]
    print("Flag comparisons", dict(checks))


def weights():
    count = 0
    for q, y, t, b in product((2, 3, 5), range(11), range(7), range(9)):
        if t > b:
            continue
        for d in range(y+b+3):
            R = min(3*t, y)
            row = [graph_weight(q, y, t, r, b, d) for r in range(R+1)]
            start = min(R, max(0, d-b))
            for r, value in enumerate(row):
                new = row[max(start, r)]
                assert new <= value <= 8*new
                if r <= d-b:
                    base = Fraction(q)**(b*(y-d+t))
                    assert base <= value <= 8*base
                if r >= start:
                    assert R-r <= max(0, b+min(3*b, y)-d)
                count += 1
    print(f"Truncations of the weight {count:,}.")


if __name__ == "__main__":
    changes()
    flags()
    weights()
