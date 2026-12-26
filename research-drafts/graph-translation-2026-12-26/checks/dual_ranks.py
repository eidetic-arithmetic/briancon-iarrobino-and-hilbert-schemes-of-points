"""Integer checks for dual-ranks.tex.

Use leancap-run python3 -B research/local-algebras/checks/dual_ranks.py.
No dependency on the proof finder. The brute-force tests use prime fields.
"""
from collections import Counter
from functools import lru_cache
from itertools import product

from fixed_span import gaussian, planes
from rank_updates import (add, dot, elementary, mul, rank, unit, vectors)


@lru_cache(maxsize=None)
def ball(q, n, m, h, r):
    k = n-h
    if not k:
        return q**(m*n) if not r else 0
    return sum((-1)**(j-k)*q**((j-k+1)*(j-k)//2+m*(n-j))
               *gaussian(q, j-1, k-1)*gaussian(q, n-r, j-r)
               for j in range(max(k, r), n+1))


def fourier_bounds():
    count = 0
    for n, q in product(range(1, 25), (2, 3, 4, 7, 23)):
        for m, h, r in product((n, n+1, n*3), range(n), range(n+1)):
            k = n-h
            a = r-k
            v = ball(q, n, m, h, r)
            if a < 0:
                v0 = q**(h*(m+k-r))
                assert v0 <= 3*v and v <= 4*v0
            else:
                assert abs(v) <= 28*q**(m*(n-r)+a*k+a*(a-1)//2)
            count += 1
    print(f"{count:,} ball coefficient bounds")


def all_cosets(q, n, m):
    # Enumerate subspaces E, every matrix and every translate directly.
    ambient = tuple(vectors(q, n*m))
    ranks = {x: rank(q, [x[i:i+n] for i in range(0, n*m, n)]) for x in ambient}
    seen = strict = spaces = 0
    for d in range(n*m+1):
        for basis in planes(q, n*m, d):
            spaces += 1
            dual = [x for x in ambient if all(dot(x, v) % q == 0 for v in basis)]
            assert len(dual) == q**(n*m-d)
            # Cosets are equal precisely when dual evaluations agree.
            classes = {}
            for x in ambient:
                values = tuple(dot(x, v) % q for v in dual)
                classes.setdefault(values, Counter())[ranks[x]] += 1
            B = Counter(ranks[v] for v in dual)
            center = classes[(0,)*len(dual)]
            assert len(classes) == len(dual)
            levels = range(n+1)
            L = [sum(B[r]*gaussian(q, n-r, j-r) for r in levels) for j in levels]
            N = [sum(center[r]*gaussian(q, n-r, j) for r in levels) for j in levels]
            for t in levels:
                assert N[t]*q**(m*t) == L[t]*q**d
                if t < n:
                    weighted = sum(center[r]*gaussian(q, n-r, t)*(q**(n-r-t)-1)
                                   for r in range(n-t+1))
                    assert weighted == (q**(t+1)-1)*N[t+1]
                    assert (weighted*(q*q-1)*q**m*L[t] <=
                            N[t]*(q**(m+1)*(L[t]+(q+1)*B[t]) +
                                  (q*q-1)*q**(t+1)*B[t+1]))
            for h in levels:
                coeffs = [ball(q, n, m, h, r) for r in levels]
                values = sorted(coeffs[ranks[v]] for v in dual if any(v))
                minimum = sum(values[:(q-1)*len(dual)//q])
                base = sum(center[r] for r in range(h+1))
                for trace, hist in classes.items():
                    a = sum(hist[r] for r in range(h+1))
                    omit = sum(coeffs[ranks[v]] for v, t in zip(dual, trace) if t)
                    assert (q-1)*len(dual)*(base-a) == q*omit
                    assert a <= base + q*max(0, -minimum)//((q-1)*len(dual))
                    if max(B) < n-h:
                        assert a <= base
                    seen += 1
                    strict += a > base
    print(f"q={q}, {m} by {n}: {spaces:,} spaces, {seen:,} cutoff and coset pairs,"
          f" {strict:,} strict increases")


def mixture():
    tests = 0
    for q, n in product((2, 3, 5), range(1, 13)):
        for h in range(n+1):
            k = n-h
            for b, p in product(range(h+1), range(k, n+4)):
                K = k+b
                s = min(p, K)
                for v in range(n+1):
                    # Multiply normalized weights by q^(pb) for integer arithmetic.
                    mix = sum(q**(p*(j-k))*gaussian(q, v, j) for j in range(k, s+1))
                    if v < k:
                        assert mix == 0
                    else:
                        target = q**(p*min(v-k, b)+s*max(v-K, 0))
                        assert target <= mix <= 8*target
                    tests += 1
                for m, delta in product((n, n+1, 3*n), range(n-K+1)):
                    H = n-K-delta
                    D = max(p*v+(h-v)*(m+k+v) for v in range(b+1))-H*m-p*b-s*delta
                    assert D == max((m-s)*delta+(m-p)*(K-j)+j*(n-j)
                                    for j in range(k, s+1))
                    tests += 1
    print(f"{tests:,} mixture weights and changes of index")


def example():
    count = 0
    for a, q in product((8, 10, 12), (2, 3)):
        for r in (1, 2, a//2):
            i = unit(a)
            t = tuple(tuple(int(x == y and x < r or r <= x and y == x+2)
                            for y in range(a)) for x in range(a))
            u = tuple(tuple(int(x < r and y == x+r or r <= x and y == x+1)
                            for y in range(a)) for x in range(a))
            b = tuple(tuple(-int(x == y and x < a//2) for y in range(a)) for x in range(a))
            c = tuple(tuple(int(x+1 == y) for y in range(a)) for x in range(a))
            values = []
            for index, G in enumerate(elementary(a, a)):
                res = sum(add(q, G, mul(q, t, mul(q, G, b)), mul(q, u, mul(q, G, c))), ())
                assert (not any(res)) == (index//a < r and index % a < a//2)
                values.append(res)
            assert a*a-rank(q, values) == r*a//2
            for coeff in vectors(q, 3):
                if any(coeff):
                    for triple, bound in (((i,t,u), a-r-2), ((i,b,c), a//2)):
                        combo = [tuple(dot(entries, coeff) % q for entries in zip(*rows))
                                 for rows in zip(*triple)]
                        assert rank(q, combo) >= bound
            count += 1
    print(f"{count} coupled examples")


if __name__ == "__main__":
    fourier_bounds()
    example()
    mixture()
    all_cosets(3, 2, 2)
    all_cosets(2, 2, 3)
