"""Exact certificates for column-density.tex, Sections 5--10.

leancap-run python3 -B research/local-algebras/checks/column_density.py

All assertions about a continuum use rational inequalities, including
the endpoints. Finite matrix checks at the end illustrate the rank tests.
"""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product

from fixed_span import gaussian
from rank_updates import add, rank, vectors

S = F(191, 500)
G = (3-S)/8
PMAX = 3*S-1
A = F(11, 200)


def scalar_gaps():
    small = F(269, 1000)
    assert 6*small <= 2-S and 9*small <= 3-S
    assert small-S/2 >= 9*small/32
    assert G-S/2 > F("0.136") > S/4
    assert min(G-S/5, 2*G-S, 3*G-S, 4*G-2*S, 5*G-1-S) > F(".2508") > 5*S/8
    assert 4*G-F(5, 6)-S > 0
    gaps = (2*G-S, 3*G-2*S, 4*G-2*S, 4*G-F(11, 15)-S, 5*G-1-S,
            6*G-1-S, 7*G-F(11, 6)-S, 7*G-1-2*S, 8*G-2-S)
    assert min(gaps) > 0
    print("remaining three-direction gaps >=", min(gaps))


def vertices(D):
    # Intercepts for tau, P, J, b, v, and the origin.
    cap = S-F(3, 8)+D/24
    costs = (F(1), F(1, 8), F(63, 8), F(3, 8)-F(1, 21), F(3))
    for i in range(6):
        tau, P, J, b, v = [cap*(i == j)/cost for j, cost in enumerate(costs)]
        yield D, F(1, 3)+tau-J, (1-D)/3+P-J, b, v


def polynomials(D, g, d, b, v, *, small):
    Y, X = 1-D, 3*(1-D)-S
    Q = 3*S-Y
    r, c = (3*d+b)/8, (d+3*b)/8
    h = r+v
    U = g*d+v*(Y-h)-c*c+b*(Q+r)
    F0 = h/3*(X+g-h/3)
    Fi = X*g-(3*g-D-h)*(Y-h)
    F2 = h*(3*g-h)+A*(g-3*h-A)
    L = 3*h-g+A
    mix = (3*F0+Fi)/4
    den = Q+b
    # Every function below has total degree at most four.
    for numerator, B in ((U*den-b*(3*Q-S)*c, c*Q),
                         ((U-b*(Q-b))*den, c*den)):
        if small:
            yield L*den-B
            yield mix*den-numerator-(h/3+A)*B
            yield (F2-mix)*B+L*(mix*den-numerator)
        else:
            yield Fi*den-numerator-B*Y/3


def simplex(low, high):
    points = list(vertices(low))+list(vertices(high))
    small = low == 0
    for D, g, d, b, v in points:
        r, c = (3*d+b)/8, (d+3*b)/8
        h, Q = r+v, PMAX+D
        assert 0 < r <= PMAX and 0 <= b <= Q and 3*c <= Q+b and c > 0
        assert h/3 <= min(g, 3*(1-D)-S)
        if small:
            assert F(".12") <= h <= F(".15")
            assert 3*h-F(1, 3)+A > h/3

    @cache
    def homogeneous(indices):
        n = len(indices)
        mean = tuple(sum(row)/n for row in zip(*(points[i] for i in indices)))
        return tuple(n**4*x for x in polynomials(*mean, small=small))

    def polar(indices):
        result = [F(0)]*(6 if small else 2)
        for n in range(1, 5):
            # combinations treats repeated vertex positions separately.
            for sub in combinations(indices, n):
                for j, term in enumerate(homogeneous(sub)):
                    result[j] += (-1)**n*term/24
        return result

    coefficients = list(map(polar, combinations_with_replacement(range(12), 4)))
    assert len(coefficients) == 1365
    minima = tuple(map(min, zip(*coefficients)))
    print(f"D in [{low}, {high}]", *minima)
    if small:
        for i, bound in enumerate(map(F, (".0064", ".00031", ".0000062"))):
            assert min(minima[i::3]) > bound
    else:
        assert min(minima) == F(411389, 9000000000) > 0


def slope(g):
    return (3*g-F(2, 3)+3*(S-g)/8)/g


def eta(g, p):
    return min(3*(g-p/2-3*S/5), 3*(g-p-S/4)/2)-F(1, 1000)


def tail(ng, np):
    assert 1 < slope(G) < slope(S) < F("1.26") and slope(S)*PMAX < G
    assert eta(G, PMAX) > 0
    retained = []
    for i, j in product(range(ng), range(np)):
        g0, g1 = G+(S-G)*i/ng, G+(S-G)*(i+1)/ng
        p0, p1 = PMAX*j/np, PMAX*(j+1)/np
        zeta, L = S-g0, slope(g1)
        lam = min((3*L-1)*p1, F(1, 3)-p0)
        if p0 > 3*zeta or lam < 3*(g0-p1/3)/8:
            continue
        d, H, price = 8*p0/3-zeta, (L+F(1, 3))*p1, eta(g0, p1)
        assert d > 0 and price > 0
        t = min(g0, d, max(H, (g0+d-price)/2))
        gap = (g0-t)*(d-t)+price*max(0, t-H)-lam*(3*zeta+p1)/10
        retained.append((gap, i, j))
    value, i, j = min(retained)
    print(f"tail {ng} by {np}, {len(retained)} retained, minimum {value} at {(i, j)}")
    assert value > 0
    if (ng, np) == (28, 80):
        assert len(retained) == 614 and value == F(1778507617139, 7079232000000000)


def finite():
    # Adjoining zero columns to a kernel at a fixed input rank.
    marks = 0
    for q in (2, 3, 5):
        for g in range(7):
            for t in range(g+1):
                pad = 3*(g-t)
                for r in range(3*t+1):
                    for k in range(3*g+1):
                        ways = sum(gaussian(q, pad, i) * gaussian(q, 3*t-r, k-i)
                                   * q**((pad-i)*(k-i)) for i in range(min(pad, k)+1))
                        assert ways == gaussian(q, 3*g-r, k)
                        marks += 1

    # Every 3 by 3 binary rank-one pair with rank-one sum has a common
    # left or right factor. Check also the 3-dimensional multiplication space.
    binary = list(vectors(2, 3))[1:]
    matrices = {(a, b): tuple(tuple(i*j for j in b) for i in a)
                for a, b in product(binary, repeat=2)}
    for (a, b), (c, d) in combinations(matrices, 2):
        assert (rank(2, add(2, matrices[a, b], matrices[c, d])) == 1) == (a == c or b == d)

    def times_x(v):
        # x^3 = x+1
        return v[2], v[0] ^ v[2], v[1]

    for v in binary:
        assert rank(2, (v, times_x(v), times_x(times_x(v)))) == 3
    print(f"{marks} padded incidence identities, 1176 rank-one pairs, 7 field multipliers")


if __name__ == '__main__':
    scalar_gaps()
    simplex(F(0), F(".03"))
    simplex(F(".03"), F(2, 3))
    tail(28, 80)
    tail(43, 107)
    finite()
