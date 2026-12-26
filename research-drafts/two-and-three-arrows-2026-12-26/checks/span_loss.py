"""Enumerate spans and cyclic submodules over small prime fields."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def row_space(vectors, q, width):
    """Return a canonical reduced row-echelon basis."""
    rows = [list(vector) for vector in vectors if any(vector)]
    rank = 0
    for column in range(width):
        pivot = next((i for i in range(rank, len(rows)) if rows[i][column]), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inverse = pow(rows[rank][column], -1, q)
        rows[rank] = [(inverse * entry) % q for entry in rows[rank]]
        for i, row in enumerate(rows):
            if i != rank and row[column]:
                rows[i] = [(entry - row[column] * head) % q
                           for entry, head in zip(row, rows[rank])]
        rank += 1
        if rank == len(rows):
            break
    return tuple(tuple(row) for row in rows[:rank])


def planes(q, width, dimension):
    """Enumerate subspaces by their reduced row-echelon bases."""
    for pivots in combinations(range(width), dimension):
        free = [(i, j) for i, pivot in enumerate(pivots)
                for j in range(pivot + 1, width) if j not in pivots]
        for entries in product(range(q), repeat=len(free)):
            rows = [[0] * width for _ in pivots]
            for i, pivot in enumerate(pivots):
                rows[i][pivot] = 1
            for (i, j), entry in zip(free, entries):
                rows[i][j] = entry
            yield rows


def jordan_span(plane, q, width, block):
    """Span the plane and its positive iterates under the one Jordan block."""
    vectors = list(plane)
    for vector in plane:
        for shift in range(1, block):
            vectors.append(vector[shift:block] + [0] * (width - block + shift))
    return row_space(vectors, q, width)


@lru_cache(maxsize=None)
def maximal_jordan_fibers(q, width, b, block):
    """Count b-planes spanning each submodule of maximal dimension."""
    histogram = Counter(jordan_span(plane, q, width, block)
                        for plane in planes(q, width, b))
    maximum = max(map(len, histogram))
    return maximum, {count for space, count in histogram.items() if len(space) == maximum}


def check_jordan_spans():
    """Check both sides of each small one-block degeneration."""
    checked = 0
    for q, limit in ((2, 5), (3, 4)):
        for n in range(1, limit + 1):
            for d in range(1, n + 1):
                for e in range(1, d + 1):
                    for b in range(1, e + 1):
                        for size in (d, e):
                            block = size - b + 1
                            maximum, fibers = maximal_jordan_fibers(q, n, b, block)
                            intrinsic = maximal_jordan_fibers(q, size, b, block)
                            assert (maximum, fibers) == intrinsic == (size, {q ** (b * (size - b))}), (
                                q, n, d, e, b, size, maximum, fibers)
                        checked += 1
    print(f"Case A passed {checked} tuples (maximal dimensions and intrinsic fiber sizes)")


def cyclic_submodules(q, m, r, split):
    """Count nonzero generating vectors per cyclic submodule from the arrow actions."""
    width = m * (r + 1)
    bottom = [tuple(int(column == m * r + i) for column in range(width))
              for i in range(m)]
    generated = Counter()
    for vector in product(range(q), repeat=width):
        if not any(vector):
            continue
        arrows = [tuple(vector[(0 if split else i * r) + j] * entry for entry in bottom[i])
                  for i in range(m) for j in range(r)]
        generated[row_space([vector, *arrows], q, width)] += 1
    return generated


def cyclic_dimensions(generated):
    """Count distinct nonzero cyclic submodules by dimension."""
    return Counter(map(len, generated))


def weighted_generators(generated, q, a, dimension=None):
    """Weight each module by q^((1-a)e) times the fraction of generators."""
    return sum(Fraction(generators, q ** (a * len(module)))
               for module, generators in generated.items()
               if dimension is None or dimension == len(module))


def check_cyclic_counts():
    """Compare independently enumerated cyclic spans with the formulas."""
    for q, m, r in ((2, 2, 1), (2, 3, 2), (3, 2, 2)):
        generic = cyclic_submodules(q, m, r, split=False)
        split = cyclic_submodules(q, m, r, split=True)
        g, s = cyclic_dimensions(generic), cyclic_dimensions(split)
        assert g[1] == (q ** m - 1) // (q - 1)
        assert g[m] == m * q * (q ** r - 1) ** (m - 1) // (q - 1)
        assert s[1] == (q ** (m + (m - 1) * r) - 1) // (q - 1)
        assert all(s[e] == 0 for e in range(2, m + 1))
        assert all(count == (q - 1) * q ** (len(module) - 1)
                   for generated in (generic, split) for module, count in generated.items())
        generic_weights = [weighted_generators(generic, q, a) for a in range(3)]
        split_weights = [weighted_generators(split, q, a) for a in range(3)]
        assert generic_weights[0] == split_weights[0] == q ** (m * (r + 1)) - 1
        assert all(generic_weights[a] < split_weights[a] for a in (1, 2))
        print(f"Case B {(q, m, r)} counts {dict(sorted(g.items()))} -> {dict(sorted(s.items()))}")
        print(f"  weights for a=0,1,2: {list(map(str, generic_weights))} -> {list(map(str, split_weights))}")
        if (q, m, r) == (2, 2, 1):
            generic_at_m = weighted_generators(generic, q, 1, dimension=m)
            for e in range(1, m + 1):
                split_at_e = weighted_generators(split, q, 1, dimension=e)
                assert split_at_e < q ** (m - e) * generic_at_m
                print(f"  weighted counts at e={e}: {split_at_e} < {q ** (m - e) * generic_at_m}")

    # For fixed m and q, q^(m-1) S_{1,m}(M) / S_{1,1}(W) tends to m as r grows.
    # For q=2 and r=m its ratio to m is at least (1 - 2^(-m))^(m-1) > 1/2.
    for m in range(2, 21):
        q, r = 2, m
        normalized_ratio = Fraction(m * q ** m * (q ** r - 1) ** (m - 1),
                                    q ** (m + (m - 1) * r) - 1)
        assert normalized_ratio > Fraction(m, 2)
    print("Formula check for q=2, r=m: q^(m-1) S_{1,m}(M) / S_{1,1}(W) > m/2")


if __name__ == "__main__":
    check_jordan_spans()
    check_cyclic_counts()
