#!/usr/bin/env python3
"""Check two-arrow rank profiles and split incidences over small prime fields."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from typing import NamedTuple

from fixed_span import gaussian
from growth_pencils import diagonal, rank, rational_member_ranks
from span_loss import planes


class Pencil(NamedTuple):
    source: int
    arrows: tuple

    @property
    def target(self):
        return len(self.arrows[0])


def pencil(source, a, b):
    return Pencil(source, tuple(tuple(map(tuple, matrix)) for matrix in (a, b)))


def preprojective(d):
    return pencil(d, *([[int(i == j + offset) for j in range(d)] for i in range(d + 1)]
                       for offset in (0, 1)))


def preinjective(d):
    return pencil(d + 1, *([[int(j == i + offset) for j in range(d + 1)] for i in range(d)]
                           for offset in (0, 1)))


def direct_sum(left, right):
    return pencil(left.source + right.source, *(
        [row + (0,) * right.source for row in a] +
        [(0,) * left.source + row for row in b]
        for a, b in zip(left.arrows, right.arrows)))


@cache
def profile(q, m):
    counts = Counter()
    for t in range(m.source + 1):
        for basis in planes(q, m.source, t):
            images = [[sum(a * b for a, b in zip(row, vector)) for row in arrow]
                      for arrow in m.arrows for vector in basis]
            counts[t, rank(q, images)] += 1
        assert sum(n for (i, _), n in counts.items() if i == t) == gaussian(q, m.source, t)
    return counts


def convolve(q, left_counts, right_counts, right):
    counts = Counter()
    for (t1, r1), a in left_counts.items():
        for (t2, r2), b in right_counts.items():
            p, w = 2 * t1 - r1, right.target - r2
            fiber = t1 * (right.source - t2) - p * w
            assert fiber >= 0, (t1, r1, t2, r2, right)
            for k in range(min(p, w) + 1):
                matrices = gaussian(q, w, k) * prod(q**p - q**i for i in range(k))
                counts[t1 + t2, r1 + r2 + k] += a * b * q**fiber * matrices
    return counts


def check_convolution(q):
    pre = [preprojective(d) for d in range(3)]
    post = [preinjective(d) for d in reversed(range(3))]
    # Its determinant is nonzero but vanishes on every point of P^1(F_q).
    rationally_singular = pencil(q + 1, diagonal([1] * q + [0]),
                                 diagonal(list(range(q)) + [1]))
    assert rational_member_ranks(q, rationally_singular.arrows) == [q] * (q + 1)
    assert generic_kernel(q, rationally_singular) == 0
    # The quadratic companion uses z^2 + z + 1 over F_2 and z^2 + 1 over F_3.
    regular = [pencil(1, [[1]], [[1]]), pencil(1, [[0]], [[1]]),
               pencil(2, diagonal([1, 1]), [[0, 1], [0, 0]]),
               pencil(2, diagonal([1, 1]), [[0, -1], [1, -(q == 2)]]),
               rationally_singular]
    blocks = pre + regular + post
    checked = 0
    for length in (2, 3):
        for indices in combinations_with_replacement(range(len(blocks)), length):
            if sum(index in range(len(pre), len(pre) + len(regular)) for index in indices) > 1:
                continue
            terms = [blocks[index] for index in indices]
            if sum(term.source for term in terms) > 5 or sum(term.target for term in terms) > 6:
                continue
            total = terms[0]
            predicted = profile(q, total)
            for term in terms[1:]:
                predicted = convolve(q, predicted, profile(q, term), term)
                total = direct_sum(total, term)
                actual = profile(q, total)
                assert predicted == actual, (q, indices, predicted - actual, actual - predicted)
            checked += 1
    # With I_0 followed by P_0, only the rank-zero fiber can contribute to (1, 0).
    wrong_left, wrong_right = preinjective(0), preprojective(0)
    actual = profile(q, direct_sum(wrong_left, wrong_right))[1, 0]
    predicted = Fraction(q)**(wrong_right.source - 2 * wrong_right.target)
    assert actual == 1 and predicted == Fraction(1, q**2)
    print(f"q={q}: exact convolution agreed on {checked} ordered block lists")


@cache
def generic_kernel(q, m):
    """Compute the generic rank by testing minors of A + zB over F_q[z]."""
    a, b = m.arrows
    for size in range(min(m.source, m.target), 0, -1):
        for rows, columns in product(combinations(range(m.target), size),
                                     combinations(range(m.source), size)):
            determinant = [0] * (size + 1)
            for order in permutations(range(size)):
                inversions = sum(order[i] > order[j] for i, j in combinations(range(size), 2))
                coefficients = [(-1)**inversions]
                for row, index in zip(rows, order):
                    column = columns[index]
                    coefficients = [u * a[row][column] + v * b[row][column]
                                    for u, v in zip(coefficients + [0], [0] + coefficients)]
                determinant = [u + v for u, v in zip(determinant, coefficients)]
            if any(entry % q for entry in determinant):
                return m.source - size
    return m.source


def split_at(m, source_cut, target_cut):
    return pencil(m.source, *(
        [[0 if i < target_cut and j >= source_cut else a for j, a in enumerate(row)]
         for i, row in enumerate(arrow)] for arrow in m.arrows))


def incidence(q, m, t, r):
    return sum(n * gaussian(q, m.target - s, r - s)
               for (i, s), n in profile(q, m).items() if i == t)


def small_splits(q):
    # Every invariant subpair can be made coordinate by choosing adapted bases.
    for x, y in product(range(3), repeat=2):
        for entries in product(range(q), repeat=2 * x * y):
            m = pencil(x, *(
                [entries[start + i*x:start + (i + 1)*x] for i in range(y)]
                for start in (0, x * y)))
            for u, v in product(range(x + 1), range(y + 1)):
                if not any(arrow[i][j] for arrow in m.arrows
                           for i in range(v, y) for j in range(u)):
                    yield m, split_at(m, u, v)


def larger_splits(q):
    for left, right in ((preprojective(1), preinjective(1)),
                        (preinjective(1), preprojective(1)),
                        (preinjective(0), preinjective(2)),
                        (preprojective(2), preprojective(0))):
        split = direct_sum(left, right)
        positions = [(h, i, j) for h in range(2) for i in range(left.target)
                     for j in range(left.source, split.source)]
        for entries in product(range(q), repeat=len(positions)):
            arrows = [[list(row) for row in arrow] for arrow in split.arrows]
            for (h, i, j), value in zip(positions, entries):
                arrows[h][i][j] = value
            yield pencil(split.source, *arrows), split


def check_splits(q):
    checked = increases = kernel_jumps = 0
    for examples in (small_splits(q), larger_splits(q)):
        for original, split in examples:
            c = generic_kernel(q, original)
            c_split = generic_kernel(q, split)
            assert c <= c_split
            kernel_jumps += c < c_split
            # The theorem uses the boundary of the split pair. The
            # original pencil can have strictly smaller generic kernel.
            for t in range(c_split, split.source + 1):
                r = t - c_split
                before = incidence(q, original, t, r)
                after = incidence(q, split, t, r)
                assert before == profile(q, original)[t, r]
                assert after == profile(q, split)[t, r]
                assert before <= after, (q, original, split, t, r, before, after)
                increases += before < after
                checked += 1
    assert increases and kernel_jumps
    print(f"q={q}: {checked} split threshold incidences, {increases} strict increases, "
          f"{kernel_jumps} splits with larger generic kernel")


def check_shifts(q):
    """The shift strata have the stated support, including transpose endpoints."""
    tested = 0
    for d in range(6):
        for transpose in (False, True):
            if transpose and d == 5:
                continue
            block = preinjective(d) if transpose else preprojective(d)
            counts = profile(q, block)
            m = block.source
            expected = set()
            for length in range(m + 1):
                for growth in range(int(length > 0), min(length, m + 1 - length) + 1):
                    t = m - length if transpose else length
                    r = t + growth - int(transpose)
                    dim = growth*(m + 1 - growth) - length
                    expected.add((t, r))
                    assert counts[t, r] * q**(length + growth) >= q**dim
                    tested += 1
            assert set(counts) == expected
    print(f"q={q}: {tested} shift strata and lower bounds checked")


if __name__ == "__main__":
    for field in (2, 3):
        check_shifts(field)
        check_convolution(field)
        check_splits(field)
        profile.cache_clear()
        generic_kernel.cache_clear()
