#!/usr/bin/env python3
"""Check small regular pencils and their Gaussian transitions over F_2 and F_3."""

from fractions import Fraction
from itertools import product

from fixed_span import gaussian
from span_loss import planes


def rank(q, rows):
    echelon = {}
    for row in rows:
        row = [entry % q for entry in row]
        for pivot in range(len(row)):
            entry = row[pivot]
            if entry == 0:
                continue
            if pivot not in echelon:
                inverse = pow(entry, -1, q)
                echelon[pivot] = [value * inverse % q for value in row]
                break
            row = [(value - entry * basis_value) % q
                   for value, basis_value in zip(row, echelon[pivot])]
    return len(echelon)


def diagonal(diag):
    return [[value if i == j else 0 for j in range(len(diag))]
            for i, value in enumerate(diag)]


def growth_counts(q, arrows):
    n = len(arrows[0])
    counts = []
    for t in range(n + 1):
        row = [0] * (min(t, n - t) + 1)
        for basis in planes(q, n, t):
            images = [[sum(a * b for a, b in zip(coordinate, vector)) % q
                       for coordinate in arrow]
                      for arrow in arrows for vector in basis]
            growth = rank(q, images) - t
            assert 0 <= growth <= min(t, n - t)
            row[growth] += 1
        assert sum(row) == gaussian(q, n, t)
        counts.append(row)
    return counts


def check_two_order_identity(q, arrows, counts):
    """Count i-planes whose images under both arrows lie in a t-plane."""
    n = len(counts) - 1
    transpose_counts = growth_counts(q, [list(zip(*arrow)) for arrow in arrows])
    for t, row in enumerate(counts):
        # The common preimage of C is the annihilator of
        # A^T(C^perp) + B^T(C^perp), so its dimension is t minus dual growth.
        preimages = transpose_counts[n - t]
        assert row == preimages, (q, n, t, row, preimages)
        for i in range(t):
            left = sum(number * gaussian(q, t - g, i)
                       for g, number in enumerate(preimages))
            right = sum(number * gaussian(q, n - i - g, t - i - g)
                        for g, number in enumerate(counts[i]))
            assert left == right, (q, n, t, i, left, right)


def split_at(arrows, coordinates):
    """Split the common invariant subspace spanned by these coordinates."""
    coordinates = frozenset(coordinates)
    for matrix in arrows:
        assert all(value == 0 for i, row in enumerate(matrix)
                   for j, value in enumerate(row)
                   if i not in coordinates and j in coordinates)
    return [[[0 if i in coordinates and j not in coordinates else value
              for j, value in enumerate(row)] for i, row in enumerate(matrix)]
            for matrix in arrows]


def check_split(q, name, arrows, split_arrows):
    original = growth_counts(q, arrows)
    split = growth_counts(q, split_arrows)
    assert original == original[::-1], (q, name, original)
    assert split == split[::-1], (q, name, split)
    check_two_order_identity(q, arrows, original)
    check_two_order_identity(q, split_arrows, split)
    invariants = [row[0] for row in original]
    split_invariants = [row[0] for row in split]
    assert all(a <= b for a, b in zip(invariants, split_invariants))
    print(f"q={q} {name}: invariant counts {invariants} -> {split_invariants}, "
          f"t=2 growth rows {original[2]} -> {split[2]}")
    return original, split


def check_pencils(q):
    linear = 1 if q == 2 else 0
    # Multiplication by z modulo p^2, in the basis p, zp, 1, z.
    # Here p = z^2 + linear*z + 1 is irreducible for the selected q.
    repeated = [[0, -1, 0, 1], [1, -linear, 0, 0],
                [0, 0, 0, -1], [0, 0, 1, -linear]]
    nilpotent = [[0, 1, 0, 0], [0, 0, 1, 0],
                 [0, 0, 0, 1], [0, 0, 0, 0]]
    mixed = [[0, 1, 0, 0], [0, 0, 1, 0],
             [0, 0, 0, 0], [0, 0, 0, 1]]
    examples = [("repeated quadratic", repeated, 2),
                ("nilpotent J4", nilpotent, 2),
                ("mixed J3(0)+J1(1)", mixed, 1)]
    for name, matrix, cut in examples:
        arrows = (diagonal([1] * len(matrix)), matrix)
        original, split = check_split(q, name, arrows, split_at(arrows, range(cut)))
        if name == "repeated quadratic":
            assert original[2][:2] == [1, (q**4 - q**2) // (q - 1)]
            assert split[2][:2] == [q**2 + 1, 0]
            cumulative = sum(original[2][:2])
            split_cumulative = sum(split[2][:2])
            assert cumulative > split_cumulative
            print(f"q={q} t=2 h=1: cumulative count {cumulative} > {split_cumulative}")


def rational_member_ranks(q, arrows):
    a, b = arrows
    # A and uA+B for u in F_q represent every projective combination.
    return [rank(q, a)] + [
        rank(q, [[u * x + y for x, y in zip(a_row, b_row)]
                 for a_row, b_row in zip(a, b)]) for u in range(q)
    ]


def check_singular_rational_members(q):
    # (I, diag(0,...,q-1)) ⊕ (J2(0), I). Before and after splitting,
    # det(xA+yB) = y^2 * product(x + lambda*y for lambda in F_q).
    # This nonzero polynomial vanishes at every point of P^1(F_q).
    a = diagonal([1] * q + [0, 0])
    a[q][q + 1] = 1
    b = diagonal(list(range(q)) + [1, 1])
    arrows = (a, b)
    split_arrows = split_at(arrows, [q])
    original_ranks = rational_member_ranks(q, arrows)
    split_ranks = rational_member_ranks(q, split_arrows)
    assert original_ranks == [q + 1] * (q + 1)
    assert split_ranks == [q] + [q + 1] * q
    print(f"q={q} n={q + 2}: rational pencil ranks {original_ranks} -> {split_ranks}")
    check_split(q, "all rational members singular", arrows, split_arrows)


def check_transitions(q, max_m):
    count = 0
    for m in range(max_m + 1):
        for t in range(m + 1):
            for g in range(min(t, m - t) + 1):
                ambient = m - t - g
                for a in range(ambient + 1):
                    old_count = gaussian(q, ambient, a) * q**(t * (ambient - a))
                    d = 2 * t + g + a
                    for k in range(g + 1):
                        g_new = g - k
                        new_ambient = m - t - g_new
                        # At any larger budget the transition preserves length
                        # and all terms are identical to the largest budget here.
                        for b in range(t + a, t + a + k + 1):
                            j = min(k, b - t - a)
                            a_new = a + j
                            d_new = d - k + j
                            assert d_new == 2 * t + g_new + a_new
                            assert 0 <= d_new <= d and t + a_new <= b
                            assert 0 <= a_new <= new_ambient
                            new_count = (gaussian(q, new_ambient, a_new)
                                         * q**(t * (new_ambient - a_new)))
                            assert new_count >= q**(b * (d - d_new)) * old_count, (
                                q, m, t, g, a, k, b)
                            count += 1
    print(f"q={q}: {count} Gaussian transitions checked for m <= {max_m}")


def partitions(n, largest):
    if n == 0:
        yield ()
    for i in range(min(n, largest), 0, -1):
        for tail in partitions(n - i, i):
            yield (i,) + tail


def check_rounding(limit):
    """Expand each height d times for degree d, then sort all columns together.

    Equal heights always round together. This tests every weighted list up
    to dimension limit, even lists unavailable over a particular field.
    """
    tested = extra = small = 0
    for n in range(2, limit + 1):
        for heights in partitions(n, n):
            for g in range(1, n // 2 + 1):
                cap = sum(min(m, g) for m in heights)
                if cap < 2*g:
                    assert heights[0] > g > sum(heights[1:])
                    small += 1
                    continue
                excess = [max(m - g, 0) for m in heights]
                for t in range(g, n // 2 + 1):
                    # Solve for the common multiplier exactly on its active set.
                    mass2 = min(2*(t - g), n - cap)
                    shift = max(Fraction(sum(excess[:j]) - mass2, j)
                                for j in range(1, len(excess) + 1))
                    assert shift >= 0
                    u = [max(Fraction(0), (e - shift)/2) for e in excess]
                    assert sum(u)*2 == mass2
                    lower = t + g - cap
                    jumps = sorted({-x % 1 for x in u} | {Fraction(0)})
                    for theta in jumps:
                        v = [int(x + theta) for x in u]
                        if sum(v) >= lower:
                            break
                    ell = sum(v)
                    assert lower <= ell <= t - g + 1
                    assert all(0 <= a <= e for a, e in zip(v, excess))
                    assert all(0 <= a - b <= m - h
                               for a, b, m, h in zip(v, v[1:], heights, heights[1:]))
                    assert sum(min(m - a, g) for m, a in zip(heights, v)) == cap
                    loss = sum(x*(e - x) - a*(e - a)
                               for x, a, e in zip(u, v, excess))
                    assert loss <= n
                    if ell == t - g + 1:
                        extra += 1
                    tested += 1
    assert extra > 0 and small > 0
    print(f"n <= {limit}: {tested} roundings, {extra} empty prefixes, "
          f"{small} small-capacity cases")


def check_balancing(q):
    """Directly try all parameter pairs until independent lists occur.

    Use every finite scalar, then an infinity block of length two. Each
    rational combination is singular. Both operators are cyclic, so the
    combined capacity equals n even for a single list.
    """
    n = q + 2
    trials = 0
    for g in range(1, n + 1):
        for total in range(g, n + 1):
            lengths = [total // g + int(i < total % g) for i in range(g)]
            # Discard a partial list as soon as it becomes dependent.
            def extend(i, rows):
                if i == g:
                    return True
                for vector in product(range(q), repeat=n):
                    if not any(vector):
                        continue
                    w = vector[q:]
                    backward = [w, (w[1], 0)] + [(0, 0)]*lengths[i]
                    block = [tuple(pow(lam, j, q) * x % q for lam, x in enumerate(vector[:q]))
                             + backward[lengths[i] - j - 1] for j in range(lengths[i])]
                    larger = rows + block
                    if rank(q, larger) == len(larger) and extend(i + 1, larger):
                        return True
                return False

            assert extend(0, []), (q, lengths)
            trials += 1
    print(f"q={q}: found independent mixed chains for {trials} balanced profiles")


if __name__ == "__main__":
    for field_size in (2, 3):
        check_pencils(field_size)
        check_singular_rational_members(field_size)
        check_balancing(field_size)
        check_transitions(field_size, max_m=18)
    check_rounding(14)
