"""Exact checks of random-splits.tex.

Run leancap-run python3 -B research/local-algebras/checks/random_splits.py.
Uses only the standard library and the existing finite-field routines.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from random import Random

from fixed_span import gaussian, planes
from rank_updates import add, mul, rank, transpose, vectors


def quadratic(fn):
    """Identity on a basis and sums of pairs suffices for homogeneous quadratics."""
    n = fn.__code__.co_argcount
    for i, j in combinations_with_replacement(range(n), 2):
        fn(*(F((t == i)+(t == j)) for t in range(n)))


def full(a, c, k, h, m, w, i):
    d, u = a-w, k-i
    H = a*c-k*(m-h)
    excess = u*(m-3*w+i)-d*(c-w)
    assert k*h+w*(a+c-w)-u*(3*w-i)-m*i == H+excess
    assert excess == 3*d*u-d*d-u*u+(a-c)*d+(m+k-3*a)*u


def adaptive(a, c, s, h, m, d, t, i):
    L = h*(a+c-h/3)/3
    H = a*c-s*(m-h)
    base = L+(a-h/3-d)*(c-h/3+d-3*s)
    J = t*(c+d-3*s-t)+i*(s+3*t-m-i)
    direct = s*h-(3*s-d)*(a-d)+c*(a-d)+t*(c+d-t)-(s-i)*(3*t-i)-m*i
    assert direct == base+J
    assert base+c*d-m*s == H-(3*s-d)*(a-d)
    thin = t*((d+c-h/3-3*s)+(s-m+h)/3-t/9)
    u, w = d-t, a-d+t
    assert base+thin == H+(s-t/3)*(m-3*w+t/3)-u*(c-w)


def sizes(a, c, x, l, beta, e, n, m, h, z, d):
    A, C, B, D = a+x, c+l, 3*a+beta-n, 3*l+m-e
    X, Y, t, p = a*x-beta*n, l*c-m*e, a+l, beta+m-h-z
    k, r, N = n-h, m-h, A+B+C+D
    assert (d*(A-d)-k*(B-3*d+k)+(a-d)*(x+c)
            == X+k*h+(a-d)*(a+c-3*k-(a-d))+beta*h)
    assert (d*(C-d)-r*(3*C-D-3*d+r)+(l+a)*(c-d)
            == Y+r*h+(c-d)*(a+c-3*r-(c-d))+e*h)
    G = (A+C)*t+(B+D)*p-(t+p)**2
    assert X+Y+(t+z)*p-G == -a*c+k*(p-beta)+(p-m)*e-l*x-beta*h
    assert 4*t-N-k == -x-beta-c-r+e
    G2 = (A+C)*(t-d)+(B+D)*(p-d)-(t+p-2*d)**2
    assert G2-G == 4*d*(t+p-N/4-d)


def second(a, c, x, X, beta, h, k, r, d, delta, y, xi):
    B1, ep, n = 3*a-k-h, c-delta, k+h
    A0, D0 = a-h/3, (a+c-h/3)/3
    assert beta*B1-(a+X)*(3*beta-x+X)+a*X == a*x-beta*n-X*(3*beta-x+X)
    assert (a+X)*A0-B1*(D0+X/3) == n*D0-a*c+k*X/3
    z = 3*d-ep-y
    price = d*h+delta*(a-3*d+ep)-a*y
    H1 = d*B1-z*(a+X-y)
    assert price == h*D0-A0*y-delta*y+(d-D0-(y-delta)/3)*(h-3*delta)
    assert price+H1 == a*c-k*d-z*(X-y)-delta*(3*d-ep)
    assert 7*A0-3*(B1-r)-2*ep == 3*(k-D0)+3*(r-D0)+2*delta
    assert z*y+(y/3)*(d+B1-3*z-y/3) == (y/3)*(d+B1-y/3)
    w = d-xi  # clipped boundary r=d
    excess = price+z*y+w*(d+B1-3*z-w)-(a*c-k*d)
    assert excess == z*(a-c-z)+xi*(d-B1+3*z-xi)-delta*y


def dual():
    counts = 0
    for p in range(3, 8):
        for A, C in product(range(1, 8), repeat=2):
            for n in range(1, p*A):
                for m in range(1, min(p*C-1, A*C//n)+1):
                    for u in range(1, min(n, m)+1):
                        for x in range((u*A+n-1)//n, A+1):
                            for z in range((u*C+m-1)//m, min(C, p*u-x)+1):
                                direct = u*(n+m-u)-(A-x)*(p*u-x)-(C-z)*(p*u-z)-x*z
                                costs = [(A*C-n*m)*u*u, (C*x-m*u)*(A*z-n*u),
                                         C*(A-x)*(A*(p*u-x)-n*u),
                                         A*(C-z)*(C*(p*u-z)-m*u)]
                                assert min(costs) >= 0 and A*C*direct == -sum(costs)
                                counts += 1
    print(f"{counts:,} rank and support costs for dual extension counts")


def test_marks(q, A, a, B, c, m, repeats):
    """Check lift multiplicity, nullity stopping and price by literal enumeration.

    A=dim E_0, B=B_1. We have already factored out J. All a-planes
    in the effective top mapping onto a projected a-plane with full
    quotient image are counted. No random-map hypothesis is needed.
    """
    rng = Random(1000*q+100*A+10*B+c+m)
    n = 3*a-B

    def random_rows(rows, cols):
        return tuple(tuple(rng.randrange(q) for _ in range(cols)) for _ in range(rows))

    def mat(q, rows, cols):
        for row in vectors(q, rows*cols):
            yield tuple(row[i:i+cols] for i in range(0, len(row), cols))

    def stack(blocks):
        return sum(tuple(blocks), ())

    def hcat(U, V):
        return tuple(u+v for u, v in zip(U, V, strict=True))

    tested = labels = stops = early = 0
    for _ in range(repeats):
        R = [random_rows(B, A) for _ in range(3)]
        S = [random_rows(m, c) for _ in range(3)]
        Z = [random_rows(m, A) for _ in range(3)]
        rows = [tuple(u+(0,)*c for u in R[i])+hcat(Z[i], S[i]) for i in range(3)]
        passing = {}
        for P in planes(q, A, a):
            if rank(q, stack(mul(q, P, transpose(r)) for r in R)) < B:
                continue
            for f in mat(q, a, c):
                U = hcat(tuple(map(tuple, P)), f)
                outputs = stack(mul(q, U, transpose(g)) for g in rows)
                passing[U] = rank(q, outputs)-B
                tested += 1

        hits = Counter()
        mass = Counter()
        for d in range(m+1):
            for D in planes(q, m, d):
                # Represent g by its transpose. Width-zero products use the
                # zero row-space branch explicitly.
                ep = rank(q, stack(mul(q, D, s) for s in S)) if d else 0
                for g in mat(q, d, B):
                    lift = hcat(g, tuple(map(tuple, D)))
                    test = stack(mul(q, lift, b) for b in rows) if d else ()
                    rho = rank(q, test)
                    y = rho-ep
                    zeta = 3*d-rho
                    assert 0 <= y <= A and zeta >= 0
                    labels += 1
                    if y > A-a:
                        continue
                    accepted = [U for U in passing if not d or
                                not any(any(x) for x in mul(q, test, transpose(U)))]
                    assert len(accepted) <= gaussian(q, A-y, a)*q**(a*(c-ep))
                    for U in accepted:
                        hits[U, d] += 1
                        for h in range(passing[U], min(n, m-d)+1):
                            r = m-h
                            if 3*zeta <= 3*a-h and (d == r or 3*a-h-3*zeta < 9):
                                assert 9*d <= 3*(a+c+y-(c-ep))-h
                                mass[U, h] += F(1, gaussian(q, r, d))
                                early += d < r
        for U, h0 in passing.items():
            for d in range(m+1):
                expected = gaussian(q, m-h0, d) if d <= m-h0 else 0
                assert hits[U, d] == expected
            for h in range(h0, min(n, m)+1):
                assert mass[U, h] >= 1
                stops += 1
    assert tested and early
    print(f"q={q} {tested:,} passing planes, {labels:,} candidate lifts, "
          f"{stops:,} flag-cover tests, {early:,} earlier incidences")


def critical():
    """Exact lattice checks on and across the critical inequalities.

    Slopes bounded by 34/13 (an interior rational). Use the largest
    permissible effective top to stress the y<=X boundary.
    """
    cnt = clipped = crossing = 0
    signs = Counter()
    for a, c in ((6, 6), (12, 15), (15, 12), (12, 25), (25, 12), (33, 33)):
        for n in range(1, (34*a)//13+1):
            B = 3*a-n
            for m in range(1, (34*c)//13+1):
                v = max(n, m)
                tau = F(a*c, v)
                for h in range(1, min(n, m)-int(tau)+1):
                    k, r = n-h, m-h
                    D0 = F(3*(a+c)-h, 9)
                    if min(k, r) < tau or tau < D0:
                        continue
                    cnt += 1
                    assert 13*v <= 34*min(a, c)
                    first = 4*(a*c-h*tau)-k*(c+r)
                    assert first >= 3*(a*c-n*D0)
                    X = 34*B//13-a
                    if k*X <= first:
                        continue
                    crossing += 1
                    A0 = a-F(h, 3)
                    assert (a+X)*A0 >= (D0+F(X, 3))*B
                    H, L = a*c-k*r, h*D0
                    # All integral end-flag parameters, not just realized ones.
                    for ep in range((13*r+33)//34, min(3*r, c)+1):
                        delta = c-ep
                        end = F(3*(B-r)+2*ep, 7)
                        assert end <= A0 and end <= 3*r-ep
                        for zeta in range(max(0, 3*r-ep-X), int(end)+1):
                            y = 3*r-ep-zeta
                            assert y <= X
                            b2 = r-B
                            low = max(F(13*zeta, 34), b2)
                            if low > r:
                                continue
                            xi = max(low, min(r, F(b2+3*zeta, 2)))
                            Fv = zeta*(a-c-zeta)+xi*(b2+3*zeta-xi)
                            assert Fv-delta*y <= max(0, L-H)
                            clipped += 1
                            signs[(b2 > 0)-(b2 < 0)] += 1
    assert cnt and clipped and crossing
    print(f"{cnt:,} critical price tests, {crossing:,} switches, "
          f"{clipped:,} clipped tests by sign of r-B1 {dict(signs)}")


if __name__ == "__main__":
    for identity in (full, adaptive, sizes, second):
        quadratic(identity)
    dual()
    critical()
    test_marks(2, 3, 2, 2, 2, 3, 6)
    test_marks(3, 2, 1, 1, 1, 2, 12)
