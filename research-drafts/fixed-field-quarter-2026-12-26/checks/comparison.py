#!/usr/bin/env python3
"""Exact finite checks for comparison.tex over F2, F3 and F4."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from pressure import Field, gaussian


def coordinates(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def subspaces(field, n):
    basis = coordinates(n)
    for dimension in range(n + 1):
        yield from field.subspaces(basis, dimension)


def images(field, maps, vectors):
    return tuple(field.span_vector(v, matrix, len(matrix[0]))
                 for v in vectors for matrix in maps)


def combination(field, coefficients, maps):
    return tuple(field.span_vector(coefficients, rows, len(rows[0]))
                 for rows in zip(*maps, strict=True))


def check_kernel(field, maps, space, columns):
    """Compare literal relations with the exact contribution of every span D."""
    q, p, v = field.order, len(maps), len(maps[0][0])
    vectors = tuple(field.span_vector(c, space, len(maps[0]))
                    for c in product(field.values, repeat=len(space)))
    tuples = tuple(product(vectors, repeat=columns))
    coefficient_rows = tuple(product(field.values, repeat=p))
    relations = tuple((field.rref(rows), tuple(combination(field, row, maps) for row in rows))
                      for rows in product(coefficient_rows, repeat=columns))

    actual = Counter()
    rank_total = 0
    for z in tuples:
        rank = len(field.rref(images(field, maps, z)))
        rank_total += rank
        kernel_size = 0
        for span, actions in relations:
            value = (0,) * v
            for vector, action in zip(z, actions, strict=True):
                image, = images(field, (action,), (vector,))
                value = field.axpy(value, 1, image)
            if not any(value):
                actual[span] += 1
                kernel_size += 1
        assert kernel_size == q**(p * columns - rank)

    candidates = []
    expected = {}
    for span in subspaces(field, p):
        restricted = tuple(combination(field, row, maps) for row in span)
        image_rank = len(field.rref(images(field, restricted, space)))
        candidates.append((image_rank + columns * (p - len(span)), restricted, image_rank))
        # Ordered coefficient tuples spanning a fixed d-space correspond to
        # independent rows of a d-by-columns matrix.
        if len(span) <= columns:
            multiplicity = prod(q**columns - q**i for i in range(len(span)))
            expected[span] = multiplicity * q**(columns * len(space) - image_rank)
    assert actual == expected

    minimum = min(value for value, _, _ in candidates)
    total = len(tuples)
    deficit = minimum * total - rank_total
    assert deficit >= 0
    # Jensen's bound without rounding or a floating-point logarithm.
    assert q**deficit <= len(candidates)**total
    for value, restricted, image_rank in candidates:
        if value == minimum:
            missed = sum(image_rank - len(field.rref(images(field, restricted, z))) for z in tuples)
            assert 0 <= missed <= deficit
    return total, bool(deficit)


def kernel_checks():
    binary = Field(2)
    matrices = tuple(product(tuple(product(binary.values, repeat=2)), repeat=2))
    ternary = Field(3)
    matrices3 = (coordinates(2), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((1, 2), (2, 1)))
    total_cases = total_tuples = positive = 0
    for field, tests in ((binary, product(matrices, repeat=2)),
                         (ternary, product(matrices3, repeat=2))):
        for maps in tests:
            for space in subspaces(field, 2):
                for columns in range(3):
                    tuples, has_deficit = check_kernel(field, maps, space, columns)
                    total_cases += 1
                    total_tuples += tuples
                    positive += has_deficit
    assert positive
    print(f"Kernel means by coefficient span: {total_cases} cases, {total_tuples} tuples, "
          f"{positive} positive rank deficits")


def block_matrix(blocks):
    return tuple(tuple(entry for block in block_row for entry in block[i])
                 for block_row in blocks for i in range(len(block_row[0])))


def blowup_checks():
    for q in (2, 3, 4):
        field = Field(q)
        minus = field.neg[1]
        a = ((0, 1, 0), (minus, 0, 0), (0, 0, 0))
        b = ((0, 0, 1), (0, 0, 0), (minus, 0, 0))
        c = ((0, 0, 0), (0, 0, 1), (0, minus, 0))
        maps = (a, b, c)
        zero = ((0, 0, 0),) * 3
        scalar_space = tuple(combination(field, x, maps) for x in product(field.values, repeat=3))
        r1 = max(len(field.rref(matrix)) for matrix in scalar_space)
        minimum = min(3 - len(x) + len(field.rref(images(field, maps, x))) for x in subspaces(field, 3))
        # The word pi C J B on the third coordinate is an isomorphism.
        # Row-vector action puts the bidiagonal blocks above the diagonal.
        r3_witness = len(field.rref(block_matrix(((a, b, zero), (zero, a, c), (zero, zero, a)))))
        r2 = len(field.rref(block_matrix(((a, b), (b, c)))))
        assert (r1, minimum, r2, r3_witness) == (2, 3, 6, 7)
        print(f"Alternating matrices over F{q}: scalar rank {r1}, subspace minimum {minimum}, "
              f"2-block witness rank {r2}, bidiagonal 3-block witness rank {r3_witness}")


def restrict_maps(field, maps, image_basis):
    """Represent the F4 quotient in binary coordinates and include both basis multiples."""
    restricted = []
    for matrix in maps:
        for scalar in (1, 2):
            rows = []
            for row in matrix:
                residual = field.mod(row, image_basis)
                scaled = (field.mult[scalar][value] for value in residual)
                rows.append(tuple(bit for value in scaled for bit in (value & 1, value >> 1)))
            restricted.append(tuple(rows))
    return tuple(restricted)


def grid_checks():
    field = Field(4)
    maps = (coordinates(2), ((0, 1), (1, 1)))
    # The two eigenvalues 2 and 3 are conjugate roots of t^2+t+1.
    # In the eigenbasis the maximal minor can be chosen as the product
    # of the eigenvalues x+t*y on the lines missing from B(Z).
    eigenlines = {t: ((1, t),) for t in (2, 3)}
    for t, line in eigenlines.items():
        assert images(field, (maps[1],), line) == (tuple(field.mult[t][a] for a in line[0]),)
    prefixes = tuple(subspaces(field, 2))
    grid = tuple(product(field.values, repeat=2))
    images_by_coeff = {x: field.rref(combination(field, x, maps)) for x in grid}
    restricted = {x: restrict_maps(field, maps, basis) for x, basis in images_by_coeff.items()}
    loss_profile = Counter()
    unequal_conjugates = 0
    for prefix in prefixes:
        image = field.rref(images(field, maps, prefix))
        missing = tuple(t for t, line in eigenlines.items() if field.mod(line[0], image) != (0, 0))
        absolute_ranks = []
        sum_trace_ranks = 0
        for x, basis in images_by_coeff.items():
            conjugate = tuple(field.mult[a][a] for a in x)
            conjugate_basis = images_by_coeff[conjugate]
            actual = len(field.rref(images(field, restricted[x], prefix)))
            absolute_rank = len(field.rref((*basis, *image)))
            quotient_rank = absolute_rank - len(basis)
            conjugate_rank = len(field.rref((*conjugate_basis, *image))) - len(conjugate_basis)
            assert actual == quotient_rank + conjugate_rank, (prefix, x)
            unequal_conjugates += quotient_rank != conjugate_rank
            sum_trace_ranks += actual
            absolute_ranks.append(absolute_rank)
            eigenvalue_zeros = sum(field.add[x[0]][field.mult[t][x[1]]] == 0 for t in missing)
            assert 2 - absolute_rank == eigenvalue_zeros, (prefix, x)
        loss = Fraction(sum(2 - rank for rank in absolute_ranks), len(grid))
        c = min(len(field.rref((*image, *images(field, maps, space)))) - len(space) for space in prefixes)
        average_test = -2 + Fraction(sum(map(len, images_by_coeff.values())), len(grid))
        average_test += Fraction(sum_trace_ranks, 2 * len(grid))
        assert max(absolute_ranks) == 2 and c == 0
        assert c - average_test == loss == Fraction(len(missing), field.order)
        loss_profile[loss] += 1
    assert unequal_conjugates
    print(f"F4 grid: {len(prefixes) * len(grid)} prefix/substitution pairs, "
          f"{unequal_conjugates} unequal conjugate ranks, "
          f"mean losses {[(str(loss), n) for loss, n in sorted(loss_profile.items())]}")


def jordan_types(q, n, image_rank):
    """Count square-zero invariant subspaces by U∩ker(T) and T(U)."""
    r, k = image_rank, n - image_rank
    for a in range(r + 1):
        for b in range(a, k + 1):
            count = gaussian(q, r, a) * gaussian(q, k - a, b - a) * q**(a * (k - b))
            yield a + b, count, a * (r - a) + b * (k - b)


def module_cases(q):
    n = 4
    identity = coordinates(n)
    e1, e2, e3, e4 = identity
    zero = (0,) * n
    yield "scalar", (identity,), ((u, gaussian(q, n, u), u * (n - u)) for u in range(n + 1))
    yield "square-zero", (identity, (zero, zero, e1, e2)), jordan_types(q, n, 2)
    yield "product of scalars", (identity, (e1, e2, zero, zero)), (
        (a + b, gaussian(q, 2, a) * gaussian(q, 2, b), a * (2 - a) + b * (2 - b))
        for a in range(3) for b in range(3))
    yield "two copies of the M2 module", (identity, (e1, e2, zero, zero),
                                          (e3, e4, zero, zero), (zero, zero, e1, e2)), (
        (2 * u, gaussian(q, 2, u), u * (2 - u)) for u in range(3))


def module_checks():
    for q in (2, 3):
        field = Field(q)
        n = 4
        spaces = tuple(subspaces(field, n))
        vectors = tuple(product(field.values, repeat=n))
        for name, maps, types in module_cases(q):
            closed = {space for space in spaces if field.rref(images(field, maps, space)) == space}
            theoretical_counts = Counter()
            dimension = 0
            for u, count, dim in types:
                theoretical_counts[u] += count
                dimension = max(dimension, dim)
            assert Counter(map(len, closed)) == theoretical_counts

            # Follow the A-span directly as each of N random columns is appended.
            generators = {v: field.rref(images(field, maps, (v,))) for v in vectors}
            frequencies = {(): 1}
            for _ in range(n):
                updated = Counter()
                for space, frequency in frequencies.items():
                    for extra in generators.values():
                        updated[field.rref((*space, *extra))] += frequency
                frequencies = updated
            assert frequencies.keys() == closed and sum(frequencies.values()) == q**(n * n)
            weight = Fraction(0)
            for space, count in frequencies.items():
                u = len(space)
                contained = sum(frequency for span, frequency in frequencies.items()
                                if all(not any(field.mod(v, space)) for v in span))
                assert contained == q**(n * u)
                assert prod(q**n - q**i for i in range(u)) <= count <= q**(n * u)
                weight += Fraction(count, q**(n * u))
            # The product of the open spanning probabilities gives a lower
            # bound for the weighted rank count on every generated submodule.
            spanning_probability = prod(1 - Fraction(q**i, q**n) for i in range(n))
            assert len(closed) * spanning_probability <= weight <= len(closed)
            assert q**dimension <= len(closed)
            print(f"F{q} {name}: {len(closed)} submodules, dimension {dimension}, "
                  f"weighted rank count {weight}")


def main():
    kernel_checks()
    blowup_checks()
    grid_checks()
    module_checks()


if __name__ == "__main__":
    main()
