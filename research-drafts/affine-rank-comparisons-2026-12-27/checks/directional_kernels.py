"""Finite checks of directional-kernels.tex.

leancap-run python3 -B research/local-algebras/checks/directional_kernels.py
"""
from itertools import product
from random import Random

from fixed_span import gaussian
from rank_updates import add, joint, mv, perp, rank, transpose, unit, vectors
from span_loss import planes, row_space


def subspaces(q, n, lo=0):
    for j in range(lo, n+1):
        for rows in planes(q, n, j):
            yield tuple(map(tuple, rows))


def project(q, K, p, W):
    """K is a basis in p blocks of equal length. Apply the combinations W."""
    if not K:
        return ()
    x = len(K[0])//p
    return tuple(sum((tuple(mv(q, W, v[i::x])[k] for i in range(x))
                      for k in range(len(W))), ()) for v in K)


def projections():
    cnt = onto = 0
    rng = Random(43701)
    for q, p, x in ((2, 2, 3), (2, 3, 2), (3, 2, 2)):
        coeffs = list(subspaces(q, p, 1))
        for _ in range(20):
            K = row_space([tuple(rng.randrange(q) for _ in range(p*x))
                           for _ in range(rng.randint(p, p*x+2))], q, p*x)
            P = list(vectors(q, x))
            if not K:
                continue
            row = perp(q, p*x, K)
            for W in coeffs:
                j = len(W)
                L = project(q, K, p, W)
                rho = rank(q, L)
                # Compute the rank removed by the complementary combinations.
                rows = [tuple(a*b % q for a in w for b in u)
                        for w in perp(q, p, W) for u in unit(x)]
                assert rho == j*x-len(row)+rank(q, [mv(q, row, v) for v in rows])
                H = perp(q, len(K), transpose(L))
                for lam in P:
                    images = tuple(mv(q, tuple(v[i*x:(i+1)*x] for i in range(p)), lam)
                                   for v in K)
                    hits = rank(q, images)
                    dim_h = rank(q, [mv(q, transpose(images), h) for h in H])
                    K0 = perp(q, len(K), transpose(images))
                    r0 = rank(q, [mv(q, transpose(L), w) for w in K0])
                    assert r0 == rho-hits+dim_h
                    onto += hits == p
                    cnt += 1
                # Exhaust the j independent random pullbacks at fixed W.
                failures = sum(all(not b for b in mv(q, L, v))
                               for v in vectors(q, x*j))
                assert failures == q**(x*j-rho)
    assert onto
    print(f"{cnt} projection identities, {onto} with full projection")


def changes():
    """Exhaust a graph whose image need not grow by inclusion."""
    q, p, x, m, y = 2, 2, 2, 2, 3
    K = ((1, 0, 0, 0), (0, 1, 1, 0))
    S = (((1, 0), (0, 0), (0, 1)), ((0, 0), (1, 0), (0, 0)))
    A = tuple(sum((mv(q, b, u) for b in S), ()) for u in unit(m))

    def img(f):
        return tuple(tuple(sum(mv(q, S[i], mv(q, f, v[i*x:(i+1)*x]))[a]
                               for i in range(p)) % q for a in range(y)) for v in K)

    def defect(L):
        proj = perp(q, y, L)
        induced = [sum((mv(q, proj, v[i*y:(i+1)*y]) for i in range(p)), ())
                   for v in A]
        return p*(y-len(L))-rank(q, induced)

    count = rotates = 0
    for f in product(vectors(q, x), repeat=m):
        G = img(f)
        L = row_space(G, q, y)
        ker = perp(q, len(K), transpose(G))
        for u, lam in product(vectors(q, m), vectors(q, x)):
            Z = tuple(mv(q, s, u) for s in S)
            if rank(q, Z+L) != len(L)+p:
                continue
            pre = tuple(mv(q, transpose(K), k) for k in ker)
            J = row_space((mv(q, tuple(v[i*x:(i+1)*x] for i in range(p)), lam)
                           for v in pre), q, p)
            if not J:
                continue
            ff = add(q, f, tuple(tuple(a*b for a in lam) for b in u))
            LL = row_space(img(ff), q, y)
            assert len(LL) == len(L)+len(J)
            assert defect(LL) <= defect(L)+p*p
            assert rank(q, LL+tuple(mv(q, transpose(Z), j) for j in J)) == len(LL)
            good = 0
            for w in vectors(q, m):
                B = joint(q, S, (w,))
                good += rank(q, LL+tuple(mv(q, transpose(B), j) for j in J)) == len(LL)
            assert good <= q**(m+defect(LL)-len(J)*(y-len(LL)))
            count += 1
            rotates += rank(q, LL+L) > len(LL)
    assert rotates
    print(f"{count} rank increases, {rotates} without image containment")


def exterior():
    """Exact incidence identity with independent unrestricted exterior rows."""
    checked = 0
    for q, u, D, n in ((2, 2, 2, 3), (3, 2, 1, 2)):
        for r in range(min(u, n)+1):
            first = unit(n)[:r]
            law = [rank(q, first+tail) for tail in product(vectors(q, n), repeat=D)]
            for h in range(min(n, u+D)+1):
                A = sum(gaussian(q, u+D-j, u+D-h) for j in law)
                F = sum(j <= h for j in law)
                rhs = 0
                for s in range(max(0, h-D), min(h, u)+1):
                    j = D-h+s
                    rhs += (gaussian(q, u-r, u-s)*gaussian(q, D, j)
                            * q**(s*j+n*(D-j)))
                    if r <= s:
                        assert 4*F >= q**(n*D-(n-h)*j)
                assert A == rhs
                checked += 1
    print(f"{checked} exact exterior incidences and one-term lower bounds")


def arithmetic():
    trials = 0
    for p in range(2, 9):
        C = 20*(p+1)**2
        # Use a power-of-two upper bound on 4p and round p^2/4 up.
        log_m = (4*p-1).bit_length() + (p*p+3)//4
        assert 2*log_m+4 < C//2
        for v, c, r, q0, delta in product(range(9), repeat=5):
            if v < 2*delta and q0 < delta:
                continue
            sigma = q0+p*v+c
            B = min(sigma, v+r+q0)
            w = v//p
            b = q0 if v >= 2*delta else q0-delta
            assert w+b+min(c, r) <= B-delta
            assert w*(q0-b) <= 2*delta**2
            trials += 1
    print(f"{trials} reserve and price inequalities")


if __name__ == "__main__":
    projections()
    changes()
    exterior()
    arithmetic()
