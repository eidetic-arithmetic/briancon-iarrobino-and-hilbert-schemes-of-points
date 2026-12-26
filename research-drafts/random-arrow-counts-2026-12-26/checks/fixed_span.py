"""Exact counts for the two-arrow example in span-loss.tex, Section 6.

Count by the growth of the projected subspace under T. The recurrence
needs only the number of invariant subspaces in each dimension. Compare
with binary row reduction for small n before using large parameters.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache

from span_loss import planes, row_space


@lru_cache(maxsize=None)
def gaussian(q, n, k):
    """Number of k-dimensional subspaces over F_q in dimension n."""
    if not 0 <= k <= n:
        return 0
    if k == 0 or n == k:
        return 1
    k = min(k, n-k)
    return gaussian(q, n, k-1) * (q**(n-k+1)-1) // (q**k-1)


def intersections(q, n, split):
    """(t,j) counts C of dimension t with dim(C intersect T^-1 C) = j."""
    size = 2*n
    table = Counter()
    for t in range(size+1):
        # T acts on the cyclic module k[z]/p^2 or the sum of two copies of k[z]/p.
        table[t, t] = int(t in (0, n, size))
        if t == n and split:
            table[t, t] += q**n
        for i in reversed(range(t)):
            # Count pairs A,C with dim A=i and A+TA inside C.
            total = sum(table[i, j] * gaussian(q, size-2*i+j, t-2*i+j) for j in range(i+1))
            over = sum(table[t, j] * gaussian(q, j, i) for j in range(i+1, t+1))
            assert total >= over
            table[t, i] = total - over
        assert sum(table[t, j] for j in range(t+1)) == gaussian(q, size, t)
    return +table


def profile(q, n, split, b, trivial):
    """Count submodules at each length with at most b generators."""
    bottom = 2*n + trivial
    # At fixed length and projected dimension the graph factor is
    # independent of the radical dimension. Combine those terms first.
    by_projection = Counter()
    for (t, j), ways in intersections(q, n, split).items():
        radical = 2*t - j
        room = bottom - radical
        for extra in range(min(b-t, room)+1):
            # Choose the intersection with the bottom modulo the radical.
            # The remaining choices are graphs from C to the bottom quotient.
            by_projection[t+radical+extra, t] += ways * gaussian(q, room, extra)
    count = Counter()
    # Use differences of consecutive exponents to avoid products of
    # two integers of quadratic bit length at every summand.
    for e in range(bottom+2*n+1):
        value = 0
        for t in range(min(2*n, e), max(0, e-bottom)-1, -1):
            value = value * q**(bottom-e+2*t+1) + by_projection[e, t]
        low = max(0, e-bottom)
        if value:
            count[e] = value * q**(low*(bottom-e+low))
    return count


def apply_t(vector, n, split):
    # Coefficients in ascending monomial order. Irreducibles of degrees 1, 2 and 3.
    p = {1: [1, 1], 2: [1, 1, 1], 3: [1, 1, 0, 1]}[n]

    def shift(row, modulus):
        return [a ^ (row[-1] & b) for a, b in zip([0]+row[:-1], modulus[:-1])]

    if split:
        return shift(vector[:n], p) + shift(vector[n:], p)
    square = [p[i//2] if i % 2 == 0 else 0 for i in range(2*n+1)]
    return shift(vector, square)


def check_small():
    for split in (False, True):
        for n in (1, 2, 3):
            observed = Counter()
            for t in range(2*n+1):
                for space in planes(2, 2*n, t):
                    combined = space + [apply_t(v, n, split) for v in space]
                    observed[t, 2*t-len(row_space(combined, 2, 2*n))] += 1
            assert observed == intersections(2, n, split)
        for n, trivial in ((1, 1), (2, 0)):
            # Enumerate all ambient subspaces, independent of the projection count.
            N = 4*n + trivial
            counts = Counter()
            for e in range(N+1):
                for space in planes(2, N, e):
                    images = []
                    for row in space:
                        top = row[:2*n]
                        images.extend([[0]*(2*n) + z + [0]*trivial
                                       for z in (top, apply_t(top, n, split))])
                    pivots = [v.index(1) for v in space]
                    if all(not any(v[j] ^ (sum(v[i] * w[j] for i, w in zip(pivots, space)) % 2)
                                   for j in range(2*n, N)) for v in images):
                        counts[e, e-len(row_space(images, 2, N))] += 1
            for b in range(N+1):
                expected = {e: sum(counts[e, i] for i in range(b+1)) for e in range(N+1)}
                assert profile(2, n, split, b, trivial) == +Counter(expected)
    print("Growth tables and full small-module profiles agree with enumeration.")


def check_ratio(q, n):
    b, trivial = 8*n, 32*n
    d = b+n+1
    generic, split = (profile(q, n, flag, b, trivial) for flag in (False, True))
    terms = [split[e] * q**(b*e) for e in range(d+1)]
    ratio = Fraction(generic[d] * q**(b*d), sum(terms))
    assert ratio >= Fraction(q**n - 1, 15 * (q-1))
    assert max(terms) == terms[d-1]
    main = Fraction(q**n - 2, q-1)
    print(f"q={q}, n={n:2}, ratio={float(ratio):.12g}, residual={float(ratio-main):.4g}")


if __name__ == "__main__":
    check_small()
    for field in (2, 3, 4, 5):
        for degree in (3, 4, 5, 6, 8, 12, 16, 24):
            check_ratio(field, degree)
        gaussian.cache_clear()
