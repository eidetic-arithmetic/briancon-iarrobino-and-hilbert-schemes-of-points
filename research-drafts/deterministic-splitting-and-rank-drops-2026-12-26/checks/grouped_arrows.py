"""Checks for grouped-arrows.tex. Run with leancap-run python3 -B.

Uses literal lists and rank changes, plus discrete checks on the size inequalities.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from fixed_span import gaussian, planes
from rank_updates import add, joint, mul, mv, rank, transpose, vectors
from random_planes import perp


def frame_counts():
    checks = short = 0
    rng = Random(154)
    for q, x, y, p in ((2, 3, 2, 3), (3, 2, 3, 3), (2, 3, 1, 4)):
        N = x+y
        for _ in range(8):
            A = [tuple(tuple(rng.randrange(q) for _ in range(x)) for _ in range(y))
                 for _ in range(p)]
            labels = Counter()
            exact = Counter()
            for t in range(x+1):
                for P in planes(q, x, t):
                    r = rank(q, joint(q, A, P))
                    labels[t, r] += 1
                    for z in range(y-r+1):
                        exact[t+z, t+r+z] += gaussian(q, y-r, z)*q**(t*(y-r-z))
            for b in range(N+1):
                lengths = [sum(exact[g, j] for g in range(b+1)) for j in range(N+1)]
                for g in range(b+1):
                    for s in range(min(y, N-g)+1):
                        e = g+s
                        lists = sum(v*prod(q**g-q**i for i in range(t))
                                    for (t, r), v in labels.items() if t <= g and r <= s)
                        if g*x <= 6:
                            brute = sum(rank(q, joint(q, A, U)) <= s
                                        for U in product(list(vectors(q, x)), repeat=g))
                            assert lists == brute
                        weighted = sum(Fraction(lengths[j], q**(b*(e-j)))
                                       for j in range(e+1))
                        price = Fraction(q)**(g*(y-e))*lists
                        assert exact[g, e] <= 16*price
                        assert price <= (1+4*N)*weighted
                        short += e > y
                        checks += 1
    print(f"{checks:,} list prices including {short:,} with length above the bottom")


def complements():
    cnt = 0
    for q, n in ((2, 5), (3, 4)):
        for a in range(n+1):
            for d in range(n+1):
                observed = sum(rank(q, tuple(tuple(x[a:]) for x in P)) == d
                               for P in planes(q, n, d))
                assert observed == q**(a*d)*gaussian(q, n-a, d)
                cnt += 1
    print(f"{cnt:,} counts of marks disjoint from the previous domain")


def stages():
    cnt = 0
    for p in range(2, 6):
        for g in range(1, 1+12//p):
            # Here each group is one direction, but gaps l_i may be zero.
            # Compare arbitrary pairs of rows with nondecreasing losses.
            for orig in product(range(g+1), repeat=p):
                prev = [0]
                for j in orig:
                    prev.append(prev[-1]+j)
                k = [i*g-h for i, h in enumerate(prev)]
                for drops in product(*(range(j+1) for j in orig)):
                    v = [0]
                    for j in drops:
                        v.append(v[-1]+j)
                    e = [max(0, w-t) for w, t in zip(v, [k[-1]-s for s in k])]
                    charge = 0
                    for i in range(1, p+1):
                        l = k[i]-k[i-1]
                        assert 0 <= e[i]-e[i-1] <= l+v[i]-v[i-1]
                        if e[i]:
                            assert prev[i]-v[i]+e[i]+(p-i)*g == prev[-1]
                        charge += l*v[i]
                    assert (k[-1]+e[1])*(v[-1]-e[1])+k[1]*e[1] >= charge
                    cnt += 1
    print(f"{cnt:,} rank schedules with the first arrow exempt")


def stopped_schedules():
    rng = Random(778)
    cnt = 0
    for _ in range(50000):
        p, k, em, t, gap = (rng.randrange(1, 8), rng.randrange(200),
                             rng.randrange(150), rng.randrange(150), rng.randrange(200))
        e = em+t
        j = gain = 0
        while t-j >= 2*p and k+e-j >= gap+2*p:
            d = rng.randrange(1, p+1)
            j += d
            gain += d*(k+e-j-gap)
        # Account for rounding at the end and the square of the rank deficit.
        assert gain+2*p*(k+em)+2*(gap+2*p)**2 >= t*(k+em)
        cnt += 1
    print(f"{cnt:,} variable rank schedules with a shortfall")


def independent_changes():
    """Try all update vectors for a sample of actual rows.

    Arrow group i consists of the p coordinate projections onto a y-space.
    The following change tests do not need the large-size stopping rule.
    """
    cnt = 0
    seen = Counter()
    rng = Random(1515)
    for q, g, p, y in ((2, 2, 2, 4), (2, 1, 3, 3), (3, 2, 2, 2)):
        x = p*y
        for trial in range(12):
            G = tuple(tuple((rng.randrange(q) if trial else 0) for _ in range(g*p)) for _ in range(y))
            B = perp(q, g*p, G)
            for lam in vectors(q, g):
                block = tuple(tuple(lam[j % g] if j//g == i else 0
                                    for j in range(p*g)) for i in range(p))
                J = tuple(mv(q, block, b) for b in B)
                d = rank(q, J)
                if not d or rank(q, G) > y-p:
                    continue
                for v in vectors(q, x):
                    W = tuple(v[i:i+y] for i in range(0, x, y))
                    if rank(q, transpose(G)+W) < rank(q, G)+p:
                        continue
                    new = add(q, G, mul(q, transpose(W), block))
                    assert rank(q, new) == rank(q, G)+d
                    # Former relations now output exactly the selected vectors.
                    assert all(mv(q, new, b) == mv(q, transpose(W), j)
                               for b, j in zip(B, J, strict=True))
                    assert rank(q, transpose(new)+tuple(mv(q, transpose(W), j)
                                                       for j in J)) == rank(q, new)
                    seen[d] += 1
                    cnt += 1
    assert set(seen) == {1, 2, 3}
    print(f"{cnt:,} actual changes with rank increments {dict(seen)}")

def last_direction():
    tests = cuts = 0
    for g in range(1, 24):
        for a, l in product(range(0, 4*g+1, 3), range(1, g+1)):
            tau = 2*a+3*g
            for h in range(l, 2*g+1):
                Q = h-l
                if Q >= min(2*(g-l), 2*a):
                    assert l*(g+Q-tau+2*a) <= -l*l
                    tests += 1
                    continue
                R = a  # cancels from final comparison
                for j in range(l+1):
                    upper = l*(g+Q-tau+a)-j*(R-h)
                    correction2 = j*(2*R+4*(g-l)-3*Q)
                    lower2 = l*(Q-2*a)
                    assert 2*upper+correction2-lower2 <= -2*l*l
                    tests += 1
    for t in range(1, 80):
        for v in range(1, t+1):
            for x in range(t//2+1):
                y = t-x
                w = min(v, y)
                assert 2*((v-w)*x+w*y) >= v*t
                cuts += 1
    print(f"{tests:,} last-direction prices and {cuts:,} two-summand retractions")


if __name__ == "__main__":
    frame_counts()
    complements()
    stages()
    stopped_schedules()
    independent_changes()
    last_direction()
