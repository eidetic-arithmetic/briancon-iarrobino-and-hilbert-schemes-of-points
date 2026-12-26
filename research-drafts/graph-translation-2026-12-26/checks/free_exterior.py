"""Check free-exterior.tex from the repository root.

leancap-run python3 -B research/local-algebras/checks/free_exterior.py
"""

from collections import Counter
from itertools import product
from math import prod
from random import Random

from fixed_span import gaussian
from span_loss import planes


def reduce(rows):
    """Unique binary reduced basis, using highest bit first."""
    pivots = {}
    for row in rows:
        for i in sorted(pivots, reverse=True):
            if row >> i & 1:
                row ^= pivots[i]
        if row:
            i = row.bit_length()-1
            for j in pivots:
                if pivots[j] >> i & 1:
                    pivots[j] ^= row
            pivots[i] = row
    return tuple(sorted(pivots.values()))


def trans(rows, width):
    return [sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(width)]


def gl(a):
    return prod(2**a-2**i for i in range(a))


def multiply(s, t, cols):
    """Compute S(f tensor I)T^t as rows via outer products."""
    out = [0]*max(x.bit_length() for v in s for x in v)
    for i, mask in enumerate(cols):
        for j, v in enumerate(t):
            if mask >> j & 1:
                for x, y in zip(s[i], v, strict=True):
                    while x:
                        bit = x & -x
                        out[bit.bit_length()-1] ^= y
                        x ^= bit
    return out


def split_rank(f, M, N, c, d):
    """Eliminate pivots of the exterior rectangle directly on f."""
    a = list(f)
    w = 0
    for col in range(N):
        i = next((i for i in range(w, M) if a[i] >> col & 1), None)
        if i is None:
            continue
        a[w], a[i] = a[i], a[w]
        for i in range(M+c):
            if i != w and a[i] >> col & 1:
                a[i] ^= a[w]
        w += 1
    J = reduce(x >> N for x in a[w:M])
    H = reduce(trans(a[M:], N))
    g = [x >> N for x in a[M:]]
    assert len(g) == c and all(x < 2**d for x in g)
    return w, J, H, g


def spread(T, space):
    """Combined image in the core for one of the two cross supports."""
    vectors = []
    for mask in space:
        u = [0]*len(T[0])
        for i, data in enumerate(T):
            if mask >> i & 1:
                u = [a ^ b for a, b in zip(u, data, strict=True)]
        vectors.extend(u)
    return reduce(vectors)


def project(x, rows):
    for row in reversed(rows):
        if x & (1 << (row.bit_length()-1)):
            x ^= row
    return x


def check_matrix(p, M, N, c, d):
    m, n = M+c, N+d
    rng = Random(72318+p+m+n)
    a, z = max(1, p*c-2), max(1, p*d-2)

    def maps(free, core, width):
        return ([[1 << (width+p*i+r) for r in range(p)] for i in range(free)]
                + [[rng.randrange(1 << width) for _ in range(p)] for _ in range(core)])

    S, T = maps(M, c, a), maps(N, d, z)
    shift = [rng.randrange(1 << z) for _ in range(a)]
    counts = Counter()
    for k in range(2**(m*n)):
        f = [(k >> (i*n)) % (1 << n) for i in range(m)]
        w, J, H, g = split_rank(f, M, N, c, d)
        P, Q = spread(S[M:], H), spread(T[N:], J)
        orig = multiply(S, T, f)
        middle = multiply(S[M:], T[N:], g)
        middle.extend([0]*(a-len(middle)))
        for zz in ([0]*a, shift):
            for i, b in enumerate(zz):
                orig[i] ^= b
                middle[i] ^= b
            rows = [project(x, Q) for x in middle]
            cols = [project(x, P) for x in trans(rows, z)]
            assert len(reduce(orig)) == p*w+len(P)+len(Q)+len(reduce(cols))
        counts[w, J, H] += 1
    for (w, J, H), value in counts.items():
        b, r = len(J), len(H)
        spaces = gaussian(2, M, w+b)*gaussian(2, N, w+r)
        rank_w = gaussian(2, w+b, w)*gaussian(2, w+r, w)*gl(w)
        attachments = gl(b)*gl(r)*2**(w*(c+d))
        assert spaces*rank_w*attachments*2**(c*d) == value
        total = (w+b)*(M-w-b)+(w+r)*(N-w-r)+w*(w+b+r)+w*(c+d)+b*b+r*r
        assert total == (m+n)*w-w*w+(M-w)*b+(N-w)*r
    print(f"Direct rank and multiplicity checks, p={p}, {m} by {n}, "
          f"{2**(m*n):,} tensors, {len(counts):,} strata.")


def codimension():
    # All 3 by 2 binary matrix spaces and their cosets.
    count = 0
    ranks = [len(reduce([x >> 4, (x >> 2) % 4, x % 4])) for x in range(64)]
    for dim in range(7):
        D = 6-dim
        for basis in planes(2, 6, dim):
            span = [0]
            for row in basis:
                mask = sum(c << i for i, c in enumerate(row))
                span += [x ^ mask for x in span]
            unseen = set(range(64))
            while unseen:
                z = min(unseen)
                coset = {x ^ z for x in span}
                unseen -= coset
                for h in range(3):
                    value = sum(ranks[x] <= h for x in coset)
                    marked = sum(gaussian(2, 2-ranks[x], h-ranks[x]) for x in span)
                    r = min(h, (D+3)//(4-h))
                    assert value <= marked
                    assert marked <= 8*2**(r*(2-h))*sum(ranks[x] <= h for x in span)
                    assert r*(2-h) <= D+3
                    count += 1
    print(f"Translated incidence tests {count:,}.")


def prices():
    modes = Counter()
    rng = Random(127433)
    for p, c, d in product(range(2, 8), range(15), range(15)):
        rho = c+d
        for _ in range(150):
            b, r = rng.randrange(d+1), rng.randrange(c+1)
            C, D = c-r, d-b
            v = min(C, D)
            ell = rng.randrange(p*v+1)
            L = rng.randrange(ell+1)
            j = rng.randrange(L+1)
            u = (L-j)//p
            w = rng.randrange(101)
            cost = (ell-L)*(L-j)
            assert cost <= u*(p*p*v-p*L)+(p-1)*ell
            h = p*w+L+rng.randrange(p*(r+b)+1)
            # Extremal permitted side lengths.
            m = (h+p-1)//p+rho
            n = max(m, (4*h+p**3*rho+2*p-1)//(2*p)-m)
            assert w+u+b <= m-c and w+u+r <= n-d
            assert u*(m+n-2*w-u-b-r) >= u*p*p*v
            modes["increase exterior rank", u > 0] += 1
            n = w+d+r
            m = n+((p*p-1)*rho+1)//2
            assert w+b+u <= m-c and b+u <= d
            assert u*(m-c-w+d-2*b-u) >= u*(p*p*v-p*L)
            modes["enlarge span", u > 0] += 1
    print("Rounding, fit and savings by move and positive increase", dict(modes))


def budgets():
    cases = 0
    for p, rho, B in product(range(2, 7), range(9), range(101)):
        # At the endpoint of the length condition. Smaller lengths only help.
        z = (p*p-1)*rho
        cap = (p+1)*B-((p+1)*z+1)//2-p*rho  # d + delta
        for t in range(max(0, B-z//2), B+z//2+1):
            if abs(B-t)*2 >= z or t > cap:
                continue
            assert cap-t <= p*(min(B, t)-rho)
            assert 4*(cap-t) <= 2*p*(B+t)-p**3*rho
            cases += 1
    print(f"Budget implications inside the narrow interval {cases:,}.")


if __name__ == "__main__":
    prices()
    budgets()
    codimension()
    for dims in [(2, 1, 2, 2, 2), (3, 2, 2, 2, 2), (4, 2, 1, 2, 2)]:
        check_matrix(*dims)
