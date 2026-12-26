"""Exact checks for graph weights, affine blocks and subspace triples.

Run with leancap-run python3 -B research/local-algebras/checks/graph_blocks.py.
"""

from collections import Counter
from fractions import Fraction
from itertools import product

from fixed_span import gaussian
from growth_pencils import rank
from span_loss import planes, row_space


def graph_weight(q, y, t, s, b, d):
    """Weighted graph count at bottom dimension y and image dimension s."""
    room = y - s
    limit = min(room, b - t, d - t - s)
    return sum(
        gaussian(q, room, a) * Fraction(q) ** (t * (room - a) + b * (t + s + a - d))
        for a in range(limit + 1)
    )


def check_graph_weights():
    cases = 0
    for q, y, t in product((2, 3, 4, 5, 7), range(1, 9), range(6)):
        for s, b, d in product(range(1, y + 1), range(t + y + 2), range(t + y + 2)):
            smaller = graph_weight(q, y, t, s - 1, b, d)
            larger = graph_weight(q, y, t, s, b, d)
            assert smaller >= larger, (q, y, t, s, b, d, smaller, larger)
            cases += 1
    print(f"Graph weights decrease with image dimension in {cases:,} exact comparisons.")


def binary_subspaces(dim):
    spaces = {frozenset({0})}
    for vector in range(1, 1 << dim):
        spaces |= {space | {point ^ vector for point in space} for space in spaces}
    assert len(spaces) == sum(gaussian(2, dim, k) for k in range(dim + 1))
    return sorted(tuple(sorted(space)) for space in spaces)


def binary_affine_blocks():
    """Enumerate all subspaces and their distinct cosets in F_2^{2 x 2}."""
    blocks = []
    centered = []
    for space in binary_subspaces(4):
        cosets = {tuple(sorted(point ^ vector for point in space)) for vector in range(16)}
        # The zero coset starts with zero, so its index is the first in this group.
        centered.extend([len(blocks)] * len(cosets))
        blocks.extend(sorted(cosets))
    return blocks, centered


def binary_pair_counts(left, right, ranks):
    """Count pairs with rank at most 0, 1 and 2 after concatenating the blocks."""
    exact = [0, 0, 0]
    for a, b in product(left, right):
        exact[ranks[a][b]] += 1
    return exact[0], exact[0] + exact[1], sum(exact)


def check_affine_blocks():
    blocks, centered = binary_affine_blocks()
    # Each matrix code stores two columns as two 2-bit integers.
    columns = [{matrix & 3, matrix >> 2} - {0} for matrix in range(16)]
    ranks = [[min(2, len(left | right)) for right in columns] for left in columns]
    counts = [[binary_pair_counts(left, right, ranks) for right in blocks] for left in blocks]
    factor = gaussian(2, 2, 1)
    for i, i_zero in enumerate(centered):
        for j, j_zero in enumerate(centered):
            for h in range(3):
                shifted = counts[i][j][h]
                assert shifted <= factor * counts[i_zero][j][h], (i, j, h, "left")
                assert shifted <= factor * counts[i][j_zero][h], (i, j, h, "right")
                # A nonzero affine block uses at least one unit of rank.
                assert shifted <= factor**h * counts[i_zero][j_zero][h], (i, j, h, "both")
    print(f"Affine block bounds hold for {len(blocks)**2:,} ordered pairs and three rank cutoffs.")


def check_sharp_example():
    for q in (2, 3, 5, 7):
        vectors = list(product(range(q), repeat=2))
        for constant, linear in vectors:
            if any((z*z + linear*z + constant) % q == 0 for z in range(q)):
                continue
            # In the basis 1, z, the companion map gives T(x,y)=(-constant*y,x-linear*y).
            for w0, w1 in vectors:
                observed = sum(
                    (x * (x - linear * y + w1) - y * (-constant * y + w0)) % q == 0
                    for x, y in vectors
                )
                expected = q + 1 if (w0, w1) != (0, 0) else 1
                assert observed == expected, (q, constant, linear, w0, w1, observed)
        print(f"Sharp example over F_{q} has {q + 1} shifted choices and one centered choice.")


def cubic_arrows(q, split, first_step=False):
    """Three maps k + E (or k + E + E) -> E in a cubic power basis."""
    # A monic cubic is irreducible precisely when it has no root.
    a, b, c = next(
        (a, b, c) for a, b, c in product(range(q), repeat=3)
        if all((z**3 + a*z*z + b*z + c) % q for z in range(q))
    )
    powers = [(1, 0, 0)]
    for _ in range(2*q*q):
        x, y, z = powers[-1]
        powers.append((-c*z % q, (x-b*z) % q, (y-a*z) % q))
    if first_step:
        return [
            [(0, 0, 0) if split else powers[i*q*q], *powers[i:i+3], *powers[i*q:i*q+3]]
            for i in range(3)
        ]
    return [
        [(0, 0, 0) if split else powers[i*q], *powers[i:i+3]]
        for i in range(3)
    ]


def dual_relations(q, arrows):
    """Dualize the kernel of the full row. Matrices store columns first."""
    x = len(arrows[0])
    columns = [col for arrow in arrows for col in arrow]
    rows = row_space(zip(*columns), q, len(columns))
    pivots = [next(i for i, a in enumerate(row) if a) for row in rows]
    relations = []
    for j in range(len(columns)):
        if j in pivots:
            continue
        v = [int(i == j) for i in range(len(columns))]
        for p, row in zip(pivots, rows):
            v[p] = -row[j] % q
        relations.append(v)
    assert len(relations) == len(columns) - len(columns[0])
    dual = list(zip(*relations))
    return [dual[i:i+x] for i in range(0, len(columns), x)]


def image_counts(q, arrows, t):
    def apply(arrow, v):
        return [sum(a*b for a, b in zip(v, row)) % q for row in zip(*arrow)]

    return Counter(
        rank(q, [apply(arrow, v) for arrow in arrows for v in plane])
        for plane in planes(q, len(arrows[0]), t)
    )


def check_cubic_and_dual():
    for q in (2, 3, 5, 7):
        for split in (False, True):
            arrows = cubic_arrows(q, split)
            dual = dual_relations(q, arrows)
            for t in range(5):
                counts = image_counts(q, arrows, t)
                opposite = image_counts(q, dual, 4-t)
                assert sum(counts.values()) == gaussian(q, 4, t)
                assert {3*(4-t)-3+s: n for s, n in counts.items()} == opposite
                if t == 1:
                    expected = 1 if split else q*q + q + 1
                    assert sum(n for s, n in counts.items() if s <= 2) == expected
                    assert sum(n for s, n in opposite.items() if s <= 8) == expected
        print(f"Both cubic examples over F_{q} give {q*q+q+1} versus one.")

    for q in (2, 3):
        for split in (False, True):
            arrows = cubic_arrows(q, split, first_step=True)
            counts = image_counts(q, arrows, 1)
            opposite = image_counts(q, dual_relations(q, arrows), 6)
            assert {15+s: n for s, n in counts.items()} == opposite
            assert min(counts) == int(not split)
            assert sum(counts.values()) == gaussian(q, 7, 1)
            assert counts[0] + counts[1] == (1 if split else q*q + q + 1)
        print(f"Sharp one-step ratio and its dual over F_{q}: {q*q+q+1}.")


def binary_mask(vectors):
    return sum(1 << vector for vector in vectors)


def peel_binary_lines(ambient, spaces, vectors, kernels, sums):
    """Split off a line via a functional vanishing on the spaces missing it."""
    lines = [0] * 8
    while ambient != 1:  # The zero subspace has just vector zero.
        for vector in vectors[ambient][1:]:
            membership = missing = 0
            for i, space in enumerate(spaces):
                if space & (1 << vector):
                    membership |= 1 << i
                else:
                    missing |= space
            kernel = next((k for k in kernels[vector] if missing & k == missing), 0)
            if kernel:
                lines[membership] += 1
                ambient &= kernel
                spaces = tuple(space & kernel for space in spaces)
                break
        else:
            a, b, c = spaces
            # Each pair is complementary. Thus C is the graph of an
            # isomorphism A -> B, giving one plane per basis vector of A.
            assert a & b == a & c == b & c == 1, spaces
            assert sums[a, b] == sums[a, c] == sums[b, c] == ambient, spaces
            return lines, len(vectors[a]).bit_length() - 1
    return lines, 0


def check_binary_triples():
    cases = with_planes = 0
    for dim in range(5):
        field_vectors = range(1 << dim)
        ambient = binary_mask(field_vectors)
        vectors = {binary_mask(space): space for space in binary_subspaces(dim)}
        dimensions = {mask: len(space).bit_length() - 1 for mask, space in vectors.items()}
        sums = {
            (a, b): binary_mask({x ^ y for x, y in product(vectors[a], vectors[b])})
            for a, b in product(vectors, repeat=2)
        }
        kernel_by_functional = [
            binary_mask(v for v in field_vectors if (f & v).bit_count() % 2 == 0)
            for f in field_vectors
        ]
        kernels = [[k for k in kernel_by_functional if k & (1 << v) == 0] for v in field_vectors]

        for a, b, c in product(vectors, repeat=3):
            lines, planes = peel_binary_lines(ambient, (a, b, c), vectors, kernels, sums)
            abc = dimensions[a & b & c]
            ab, ac, bc = dimensions[a & b], dimensions[a & c], dimensions[b & c]
            da, db, dc = dimensions[a], dimensions[b], dimensions[c]
            total = dimensions[sums[sums[a, b], c]]
            expected_planes = da + db + dc - total - ab - ac - bc + abc
            expected_lines = [
                dim - total, da - ab - ac + abc - expected_planes,
                db - ab - bc + abc - expected_planes, ab - abc,
                dc - ac - bc + abc - expected_planes, ac - abc, bc - abc, abc,
            ]
            assert (lines, planes) == (expected_lines, expected_planes), (dim, a, b, c)
            cases += 1
            with_planes += planes > 0
    print(f"Decomposed {cases:,} ordered binary subspace triples, {with_planes:,} with plane blocks.")


def check_four_subspace_obstruction():
    first = range(4)
    second = tuple(v << 2 for v in first)
    diagonal = {v | (v << 2) for v in first}
    transform = (0, 2, 3, 1)  # Companion map of z^2 + z + 1.
    graph = {v | (transform[v] << 2) for v in first}
    idempotents = []
    preserving = 0
    for columns in product(first, first, second, second):
        # The basis images are already restricted by both coordinate planes.
        images = [0]
        for column in columns:
            images += [v ^ column for v in images]
        if all(images[v] in diagonal for v in diagonal) and all(images[v] in graph for v in graph):
            preserving += 1
            if all(images[v] == v for v in images):
                idempotents.append(images)
    assert idempotents == [[0] * 16, list(range(16))], idempotents
    print(f"Four subspaces have {preserving} common endomorphisms and only trivial idempotents.")


if __name__ == "__main__":
    check_graph_weights()
    check_affine_blocks()
    check_sharp_example()
    check_cubic_and_dual()
    check_binary_triples()
    check_four_subspace_obstruction()
