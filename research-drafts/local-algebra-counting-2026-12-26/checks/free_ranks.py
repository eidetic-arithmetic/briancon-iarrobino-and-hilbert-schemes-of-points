"""Check the line inequalities, splitting and sharp ranks over F_2.

Compute generic Smith exponents by exact minor valuations, independently
of the monomial filtration. No finite set of lines is assumed generic.
"""

from functools import lru_cache
from itertools import combinations, product
from math import comb
from random import Random


@lru_cache(None)
def monomials(variables, cutoff):
    if variables == 1:
        return tuple((degree,) for degree in range(cutoff))
    terms = (
        (exponent, *tail)
        for exponent in range(cutoff)
        for tail in monomials(variables - 1, cutoff - exponent)
    )
    return tuple(sorted(terms, key=lambda term: (sum(term), term)))


def set_bit_positions(bits):
    while bits:
        lowest = bits & -bits
        yield lowest.bit_length() - 1
        bits ^= lowest


def add_vector(basis, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot in basis:
            value ^= basis[pivot]
        else:
            basis[pivot] = value
            return True
    return False


@lru_cache(None)
def multiplication(variables, cutoff):
    terms = monomials(variables, cutoff)
    lookup = {term: index for index, term in enumerate(terms)}
    return tuple(
        tuple(lookup.get(tuple(x + y for x, y in zip(left, right)), -1)
              for left in terms)
        for right in terms
    )


def relation_span(rows, variables, cutoff):
    size = len(monomials(variables, cutoff))
    basis = {}
    for row in rows:
        for shift in multiplication(variables, cutoff):
            vector = 0
            for position, coefficients in enumerate(row):
                for index in set_bit_positions(coefficients):
                    target = shift[index]
                    if target >= 0:
                        vector ^= 1 << (position * size + target)
            add_vector(basis, vector)
    return basis


def quotient_rank(rows, variables, rank, depth):
    """Compute e - dim(J/mJ) using the presentation's column image."""
    size = len(monomials(variables, depth))
    mask = (1 << size) - 1
    image_basis = {}
    constants = []
    for monomial, shift in enumerate(multiplication(variables, depth)):
        for position in range(rank):
            vector = 0
            for row_index, row in enumerate(rows):
                for coefficient in set_bit_positions(row[position] & mask):
                    target = shift[coefficient]
                    if target >= 0:
                        vector ^= 1 << (row_index * size + target)
            if monomial:
                add_vector(image_basis, vector)
            else:
                constants.append(vector)
    positive_degree_rank = len(image_basis)
    for vector in constants:
        add_vector(image_basis, vector)
    return rank - (len(image_basis) - positive_degree_rank)


@lru_cache(None)
def residue_subspaces(rank):
    """Enumerate reduced echelon bases, with largest subspaces first."""
    answer = []
    for dimension in range(rank, -1, -1):
        for pivots in combinations(range(rank), dimension):
            cells = [
                (row, column)
                for row, pivot in enumerate(pivots)
                for column in range(pivot + 1, rank)
                if column not in pivots
            ]
            for flags in product((0, 1), repeat=len(cells)):
                rows = [1 << pivot for pivot in pivots]
                for flag, (row, column) in zip(flags, cells):
                    if flag:
                        rows[row] ^= 1 << column
                answer.append(tuple(rows))
    return tuple(answer)


def embedding_rank(rows, variables, rank, depth):
    """Test injectivity by enumeration on the top homogeneous layer."""
    terms = monomials(variables, depth)
    size = len(terms)
    mask = (1 << size) - 1
    truncations = [tuple(value & mask for value in row) for row in rows]
    basis = relation_span(truncations, variables, depth)
    top = [index for index, term in enumerate(terms) if sum(term) == depth - 1]
    for subspace in residue_subspaces(rank):
        augmented = basis.copy()
        if all(
            add_vector(augmented, sum(1 << (j * size + i) for j in set_bit_positions(w)))
            for w in subspace for i in top
        ):
            return len(subspace)
    raise AssertionError("The zero subspace always embeds")


@lru_cache(None)
def line_type(rows, variables, rank, cutoff):
    # Encode each monomial by an integer digit string, leading digit
    # total degree, then all but the last exponent. This is additive
    # on products in every minor, with no carry. Over F_2 a polynomial
    # is a bitset, so translation and xor implement multiplication.
    base = rank * (cutoff - 1) + 2
    weight = base ** (variables - 1)
    codes = [
        sum(term) * weight + sum(v * base**i for i, v in enumerate(term[:-1]))
        for term in monomials(variables, cutoff)
    ]
    entries = [
        [tuple(codes[j] for j in set_bit_positions(value)) for value in row]
        for row in rows
    ]

    @lru_cache(None)
    def determinant(indices, columns):
        if not indices:
            return 1
        value = 0
        for i, col in enumerate(columns):
            if not entries[indices[0]][col]:
                continue
            sub = determinant(indices[1:], columns[:i] + columns[i + 1:])
            for shift in entries[indices[0]][col]:
                value ^= sub << shift
        return value

    exponents = []
    previous = 0
    for size in range(1, min(len(rows), rank) + 1):
        valuation = previous + cutoff
        for indices in combinations(range(len(rows)), size):
            for columns in combinations(range(rank), size):
                d = determinant(indices, columns)
                if d:
                    valuation = min(valuation, ((d & -d).bit_length() - 1) // weight)
        if valuation == previous + cutoff:
            break
        exponents.append(valuation - previous)
        previous = valuation
    determinant.cache_clear()
    return tuple(exponents + [cutoff] * (rank - len(exponents)))


def check(rows, variables, rank, cutoff, depth, *, expected_embedding=None,
          expected_quotient=None, expected_defect=None):
    defect = len(relation_span(rows, variables, cutoff))
    embedding = embedding_rank(rows, variables, rank, depth)
    quotient = quotient_rank(rows, variables, rank, depth)
    layer_size = comb(depth + variables - 2, variables - 1)
    loss = defect // comb(cutoff - depth + variables, variables)
    sample = (rows, variables, rank, cutoff, depth, defect, embedding, quotient)
    lambdas = line_type(tuple(rows), variables, rank, cutoff)
    assert sorted(lambdas) == list(lambdas), sample
    exceptional = sum(d < depth for d in lambdas)
    assert exceptional <= loss, (sample, lambdas)
    assert embedding >= rank - exceptional, (sample, lambdas)
    assert quotient >= rank - layer_size * exceptional, (sample, lambdas)
    size = lambda j: comb(j + variables - 1, variables) if j > 0 else 0
    assert sum(size(cutoff - d) for d in lambdas) <= defect, (sample, lambdas)
    length = rank * size(cutoff) - defect
    minimum = sum(size(d) for d in lambdas)
    assert length >= minimum, (sample, lambdas)
    if length == minimum:
        assert quotient == rank - exceptional, (sample, lambdas)

    def prefix_loss(j):
        if not j:
            return 0
        mask = (1 << size(j)) - 1
        prefix = [tuple(value & mask for value in row) for row in rows]
        return len(relation_span(prefix, variables, j))

    assert prefix_loss(depth) - prefix_loss(depth - 1) <= layer_size * exceptional, sample
    assert embedding >= max(0, rank - loss), sample
    assert quotient >= max(0, rank - layer_size * loss), sample
    assert embedding >= quotient, sample
    if expected_embedding is not None:
        assert embedding == expected_embedding, sample
    if expected_quotient is not None:
        assert quotient == expected_quotient, sample
    if expected_defect is not None:
        assert defect == expected_defect, sample


def exact_examples():
    count = 0
    for variables, rank, cutoff, depth in product((2, 3, 4), range(1, 6),
                                                  range(1, 5), range(1, 5)):
        if depth > cutoff:
            continue
        terms = monomials(variables, cutoff)
        top = [i for i, term in enumerate(terms) if sum(term) == depth - 1]
        cost_per_relation = comb(cutoff - depth + variables, variables)
        for loss in range(rank + 1):
            singletons = [
                tuple((1 << top[0]) if position == marked else 0 for position in range(rank))
                for marked in range(loss)
            ]
            check(singletons, variables, rank, cutoff, depth,
                  expected_embedding=rank - loss, expected_defect=loss * cost_per_relation)
            blocked = min(rank, len(top) * loss)
            blocks = [
                tuple((1 << top[position - start])
                      if start <= position < min(blocked, start + len(top)) else 0
                      for position in range(rank))
                for start in range(0, blocked, len(top))
            ]
            check(blocks, variables, rank, cutoff, depth,
                  expected_quotient=rank - blocked, expected_defect=len(blocks) * cost_per_relation)
            count += 2
    return count


def exhaustive_one_relation():
    count = 0
    for row in product(range(16), repeat=2):
        for depth in (1, 2, 3):
            check([row], 3, 2, 3, depth)
            count += 1
    return count


def nonconstant_basis():
    # Start with A_d + A_cutoff, then replace e1 by e1 + v*e2.
    # The relation tails can be nonzero in each of several degrees.
    count = 0
    for variables in (2, 3):
        cutoff = 4
        terms = monomials(variables, cutoff)
        for d in (0, 1, 2):
            eligible = [i for i, term in enumerate(terms) if 0 < sum(term) < cutoff - d]
            for seed in range(1 << min(6, len(eligible))):
                tail = [eligible[i] for i in set_bit_positions(seed)]
                if eligible[-1] not in tail:
                    tail.append(eligible[-1])
                rows = [
                    (1 << i, sum(1 << shift[j] for j in tail))
                    for i, shift in enumerate(multiplication(variables, cutoff))
                    if sum(terms[i]) == d
                ]
                assert line_type(tuple(rows), variables, 2, cutoff) == (d, cutoff)
                for depth in range(1, cutoff + 1):
                    check(rows, variables, 2, cutoff, depth,
                          expected_quotient=1 + int(d >= depth),
                          expected_embedding=1 + int(d >= depth))
                    count += 1
    # In three variables over F_2 the three residue directions can
    # each have a different annihilator. This case changes on extension.
    check([(2, 0), (0, 4), (8, 8)], 3, 2, 2, 2, expected_embedding=0)
    # x^2*y+x*y^2 vanishes on all rational lines but not the generic line.
    terms = monomials(2, 4)
    h = (1 << terms.index((1, 2))) ^ (1 << terms.index((2, 1)))
    assert line_type(((h,),), 2, 1, 4) == (3,)
    return count


def random_relations():
    rng = Random(62026)
    count = 0
    for _ in range(400):
        variables = rng.choice((2, 3, 4))
        rank = rng.randrange(1, 6)
        cutoff = rng.randrange(1, 5)
        rows = []
        for _ in range(rng.randrange(1, rank + 2)):
            lowest_degree = rng.randrange(cutoff)
            density = rng.choice((0.15, 0.4, 0.8))
            rows.append(tuple(
                sum(1 << i for i, term in enumerate(monomials(variables, cutoff))
                    if sum(term) >= lowest_degree and rng.random() < density)
                for _ in range(rank)
            ))
        for depth in range(1, cutoff + 1):
            check(rows, variables, rank, cutoff, depth)
            count += 1
    return count


if __name__ == "__main__":
    print(f"{exact_examples()} exact sharp construction checks")
    print(f"{exhaustive_one_relation()} exhaustive binary single-relation checks")
    print(f"{nonconstant_basis()} inhomogeneous split checks and two field tests")
    print(f"{random_relations()} mixed-degree random binary checks")
