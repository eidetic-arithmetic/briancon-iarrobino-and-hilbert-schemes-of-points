"""Replay adaptive-kernels.tex with integer arithmetic.

Run leancap-run python3 -B research/local-algebras/checks/adaptive_kernels.py.
The numerical tests complement the arguments over the full real polytopes.
"""
from fractions import Fraction
from itertools import product
from random import Random

from fixed_span import gaussian, planes
from rank_updates import add, joint, mv, phi, rank, transpose, vectors


def exponent_grid():
    # Variables below are dimensions, so p^2 times the stopping size is integral.
    seen = close = fixed = 0
    for p, a in product(range(2, 12), (6, 11, 16)):
        pp = p*p
        for k in range((p-1)*a+1):
            target = max(pp*(a*a-k*k), pp*a*a-(a+k)**2)
            for d in range(min(a, p*k)+1):
                S = min(pp*k, a+k+p*d)
                if pp*d > p*S:
                    continue
                # The exponent is concave in j, but test all grid values.
                for t in range(d+1):
                    for j in range((t+p-1)//p, min(S//pp, p*t)+1):
                        base = (a*a-d*d+t*(a+d-t)+j*(p*t-(p-1)*a-j))
                        L = pp*base + S*(-a-k+p*d-p*t+j)
                        # Independent terms from support, f, image, S and planes.
                        R = (S*((p-1)*a-k) - (p*S-pp*d)*(a-d)
                             + pp*(a*(a-d)+t*(a+d-t))
                             - (S-pp*j)*(p*t-j) - pp*(p-1)*a*j)
                        assert R == L <= target
                        seen += 1
                        close += L == target
    for p in range(3, 55):
        # Exact crossover k=a/(p-1) and u=(k-2k/p)/4.
        a = 4*p*(p-1)*7
        k = a//(p-1)
        u = k*(p-2)//(4*p)
        for b in range(k+1):
            if b >= k-2*u:
                assert p*p*b*u-2*p*k*u-u*u >= p*p*u*u
            else:
                assert b <= k-u
                assert (2*k-b)*u-u*u >= u*u
            fixed += 1
    print(f"{seen:,} exponent tests including {close:,} equalities")
    print(f"{fixed:,} choices of fixed mark at exact crossovers")


def matrices(q, m, n):
    for row in vectors(q, m*n):
        yield tuple(row[j:j+n] for j in range(0, m*n, n))


def finite(q, a, p, repeats):
    n, pp = (p-1)*a, p*p
    rng = Random(1729*q+p+a)
    gr = [[tuple(map(tuple, R)) for R in planes(q, n, b)] for b in range(n+1)]
    allplanes = sum(gr, [])
    assert all(len(lst) == gaussian(q, n, b) for b, lst in enumerate(gr))
    # Test the sharper version keeping only a possible LAST nonpositive
    # position. Remove R if every one-step enlargement still qualifies.
    upper = {R: [B for B in bigger if rank(q, R+B) == len(B)]
             for smaller, bigger in zip(gr, gr[1:]) for R in smaller}
    below = {B: [R for lst in gr[:len(B)+1] for R in lst
                 if rank(q, B+R) == len(B)] for B in allplanes}
    nn = n*n

    def factors():
        if p == 2 and a == 2 and q == 2:
            tuples = [tuple(transpose(F)[i:i+a] for i in range(0, p*a, a))
                      for F in planes(q, p*a, n)]
            yield from product(tuples, repeat=2)
        else:
            def tup():
                return tuple(tuple(tuple(rng.randrange(q) for _ in range(n))
                                   for _ in range(a)) for _ in range(p))
            for _ in range(repeats):
                yield tup(), tup()

    inputs = list(matrices(q, a, a))
    packed = q == 2
    assert q**nn <= 65536
    if packed:
        def encode(M):
            return sum(x << i for i, x in enumerate(sum(M, ())))
        ranks = {encode(M): rank(q, M) for M in matrices(q, n, n)}
        shifts = range(q**nn)
    else:
        shifts = list(matrices(q, n, n))
    pairs = tests = hits = strict = wins = 0
    for ts, dual in factors():
        pairs += 1
        outputs = [phi(q, ts, dual, f) for f in inputs]
        d = {R: rank(q, joint(q, ts, R)) for R in allplanes}
        kills = {R: sum(all(not any(mv(q, M, v)) for v in R) for M in outputs)
                 for R in allplanes}
        if packed:
            data = [encode(M) for M in outputs]
            # Representatives modulo the graph image, including multiplicities.
            reps = [x for x in shifts if min(x ^ y for y in data) == x]
            hist = [[ranks[x ^ y] for y in data] for x in reps]
        else:
            hist = [[rank(q, add(q, z, M)) for M in outputs] for z in shifts]
        for k in range(n+1):
            okay = {R for R in allplanes if len(R) <= k and
                    pp*len(R) <= a+k+p*d[R]}
            chosen = {R for R in okay if len(R) == k or
                      any(B not in okay for B in upper[R])}
            assert all(0 <= min(pp*k, a+k+p*d[R])-pp*len(R) <= pp
                       for R in chosen)
            weight = [Fraction(1, gaussian(q, k, b)) for b in range(k+1)]
            for B in gr[k]:
                assert sum(weight[len(R)] for R in below[B] if R in chosen) >= 1
                hits += 1
            limit = sum(kills[R]*weight[len(R)] for R in chosen)
            best_fixed = min(weight[b]*sum(kills[R] for R in gr[b])
                             for b in range(k+1))
            wins += limit < best_fixed
            actual = [sum(j <= n-k for j in row) for row in hist]
            assert max(actual) <= min(limit, best_fixed)
            strict += sum(x > actual[0] for x in actual)
            tests += len(hist)
    print(f"q={q} a={a} p={p}: {pairs:,} pairs, {hits:,} kernel planes, "
          f"{tests:,} cutoff-shifts, {strict:,} strict increases, "
          f"{wins:,} improvements on the best fixed bound")


if __name__ == "__main__":
    exponent_grid()
    finite(2, 2, 2, 0)
    finite(3, 2, 2, 12)
    finite(2, 2, 3, 12)
    finite(2, 1, 5, 4)
