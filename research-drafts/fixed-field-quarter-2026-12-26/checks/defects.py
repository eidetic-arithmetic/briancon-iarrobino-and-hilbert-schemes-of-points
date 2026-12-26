#!/usr/bin/env python3
"""Compare the exact truncation defect with direct Koszul homology."""

from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

from comparison import coordinates
from pressure import Field


def terms_for(variables, frames, depth):
    exponents = tuple(term for term in product(range(depth + 1), repeat=variables) if sum(term) <= depth)
    return tuple(sorted(((i, *term) for i, term in product(range(frames), exponents)),
                        key=lambda term: (sum(term[1:]), term)))


def multiply_rows(terms, variables):
    index = {term: i for i, term in enumerate(terms)}
    return tuple(tuple(index.get((block, *(value + int(j == axis) for j, value in enumerate(term))))
                       for block, *term in terms) for axis in range(variables))


def apply(row, action, width):
    result = [0] * width
    for value, target in zip(row, action, strict=True):
        if value and target is not None:
            result[target] = value
    return tuple(result)


def close(field, generators, actions, width):
    rows = field.rref(generators)
    while True:
        larger = field.rref((*rows, *(apply(row, action, width) for row in rows for action in actions)))
        if larger == rows:
            return rows
        rows = larger


def koszul_ranks(field, matrices, source_width, target_width):
    variables = len(matrices)
    ranks = [0]
    for j in range(1, variables + 1):
        target = {wedge: i for i, wedge in enumerate(combinations(range(variables), j-1))}
        output_width = len(target) * target_width
        rows = []
        for wedge, i in product(combinations(range(variables), j), range(source_width)):
            row = [0] * output_width
            for sign, axis in enumerate(wedge):
                offset = target[wedge[:sign] + wedge[sign+1:]] * target_width
                values = matrices[axis][i]
                row[offset:offset+target_width] = (tuple(field.neg[value] for value in values)
                                                    if sign % 2 else values)
            rows.append(tuple(row))
        ranks.append(len(field.rref(rows)))
    return (*ranks, 0)


def betti(field, actions, ideal, units):
    pivots = {field.pivot(row) for row in ideal}
    basis = tuple(i for i in range(len(units)) if i not in pivots)
    matrices = []
    for action in actions:
        result = (field.mod(apply(units[i], action, len(units)), ideal) for i in basis)
        matrices.append(tuple(tuple(row[j] for j in basis) for row in result))
    ranks = koszul_ranks(field, matrices, len(basis), len(basis))
    return tuple(comb(len(actions), j) * len(basis) - ranks[j] - ranks[j+1]
                 for j in range(len(actions) + 1))


def residual(field, actions, ideal, width):
    padded = tuple(row + (0,) * (width - len(row)) for row in ideal)
    t_ideal = field.rref(apply(row, actions[-1], width) for row in padded)
    assert len(t_ideal) == len(ideal)
    residuals = tuple(tuple(field.mod(apply(row, action, width), t_ideal) for row in padded)
                      for action in actions[:-1])
    basis = field.rref(row for matrix in residuals for row in matrix)
    pivots = tuple(map(field.pivot, basis))
    matrices = tuple(tuple(tuple(row[i] for i in pivots) for row in matrix) for matrix in residuals)
    ranks = koszul_ranks(field, matrices, len(ideal), len(basis))
    return ranks, len(basis)


def coefficient_cases(field, terms, units, rng):
    first = terms.index((0, 1, *((0,) * (len(terms[0]) - 2))))
    last_variable_squared = (0, *((0,) * (len(terms[0]) - 2)), 2)
    if last_variable_squared in terms:
        second = terms.index(last_variable_squared)
        yield (field.axpy(units[first], field.neg[1], units[second]),)
        yield (field.axpy(units[0], 1, units[second]),)
    yield ()
    yield (units[first],)
    yield units
    valid = tuple(i for i, term in enumerate(terms) if sum(term[1:]) > 0)
    for cutoff, count in product((1, 2), (1, 2, 3)):
        candidates = tuple(i for i in valid if sum(terms[i][1:]) >= cutoff)
        if candidates:
            for _ in range(4):
                yield tuple(field.span_vector(tuple(rng.randrange(field.order) for _ in candidates),
                                              tuple(units[i] for i in candidates), len(units))
                            for _ in range(count))


def is_nonhomogeneous(field, ideal, terms):
    degrees = tuple(sum(term[1:]) for term in terms)
    return any(any(field.mod(tuple(value if degree == d else 0 for degree, value in zip(degrees, row, strict=True)),
                             ideal)) for row in ideal for d in set(degrees))


def checks():
    rng = Random(6321)
    counts = Counter()
    for q, (variables, frames, depth) in product((2, 3, 4), ((2, 1, 4), (3, 1, 3), (3, 2, 3), (4, 1, 3), (4, 2, 2))):
        field = Field(q)
        all_terms = terms_for(variables, frames, depth)
        terms = tuple(term for term in all_terms if sum(term[1:]) < depth)
        width = len(terms)
        units = coordinates(width)
        actions = multiply_rows(terms, variables)
        extended_actions = multiply_rows(all_terms, variables)
        full = betti(field, actions, (), units)
        expected = tuple(frames * comb(depth + variables - 1, depth + j - 1) * comb(depth + j - 2, j - 1)
                         for j in range(1, variables + 1))
        assert full[1:] == expected
        seen = set()
        for seed in coefficient_cases(field, terms, units, rng):
            ideal = close(field, seed, actions, width)
            if ideal in seen:
                continue
            seen.add(ideal)
            actual = betti(field, actions, ideal, units)
            ranks, q_dimension = residual(field, extended_actions, ideal, len(all_terms))
            constants = len(field.rref(row[:frames] for row in ideal))
            for j in range(1, variables + 1):
                assert full[j] - actual[j] == ranks[j] + ranks[j-1] + (constants if j == 1 else 0)
            m = variables - 1
            assert ranks[1] == q_dimension
            for j in range(1, m + 1):
                assert comb(m-1, j-1) * ranks[1] <= m * ranks[j]
                assert ranks[j] <= comb(m, j-1) * ranks[1]
            counts["quotients"] += 1
            counts["nonhomogeneous"] += is_nonhomogeneous(field, ideal, terms)
            counts["nonzero constant terms"] += bool(constants)
            counts["nonzero residual ranks"] += bool(ranks[1])
            counts["unequal residual ranks"] += len(set(ranks[1:m+1])) > 1
    assert all(counts[key] for key in ("nonhomogeneous", "nonzero constant terms", "unequal residual ranks"))
    print(f"Exact truncation defects and uniform residual rank comparisons: {dict(counts)}")


if __name__ == "__main__":
    checks()
