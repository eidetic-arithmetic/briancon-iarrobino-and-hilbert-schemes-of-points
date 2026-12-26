"""Exact orbit-rank and finite-field incidence checks over prime fields."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import prod
from random import Random


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def apply_row(row, matrix, q):
    return tuple(sum(a * b for a, b in zip(row, col, strict=True)) % q for col in transpose(matrix))


def normal_form(rows, n, q):
    echelon = {}
    for row in rows:
        reduced = list(row)
        for pivot, basis in sorted(echelon.items()):
            factor = reduced[pivot]
            if factor:
                reduced = [(a - factor * b) % q for a, b in zip(reduced, basis, strict=True)]
        pivot = next((i for i, value in enumerate(reduced) if value), None)
        if pivot is not None:
            inverse = pow(reduced[pivot], -1, q)
            reduced = tuple(value * inverse % q for value in reduced)
            for index, basis in echelon.items():
                factor = basis[pivot]
                if factor:
                    echelon[index] = tuple((a - factor * b) % q
                                           for a, b in zip(basis, reduced, strict=True))
            echelon[pivot] = reduced
    assert all(len(row) == n for row in echelon.values())
    return tuple(echelon[i] for i in sorted(echelon))


def subspaces(n, q, max_dimension=None):
    """Generate each RREF, filling only nonpivot columns right of its pivot."""
    limit = n if max_dimension is None else max_dimension
    for dimension in range(limit + 1):
        for pivots in combinations(range(n), dimension):
            free = tuple((row, col) for row, pivot in enumerate(pivots)
                         for col in range(pivot + 1, n) if col not in pivots)
            for values in product(range(q), repeat=len(free)):
                matrix = [[int(col == pivot) for col in range(n)] for pivot in pivots]
                for (row, col), value in zip(free, values, strict=True):
                    matrix[row][col] = value
                yield tuple(map(tuple, matrix))


def row_profiles(n, q, matrices, max_dimension):
    @cache
    def extend(space):
        images = (apply_row(row, matrix, q) for row in space for matrix in matrices)
        return normal_form((*space, *images), n, q)

    profiles = {}
    for space in subspaces(n, q, max_dimension):
        profile = [len(space)]
        current = space
        while len(profile) <= n:
            successor = extend(current)
            profile.append(len(successor))
            if successor == current:
                profile.extend([len(successor)] * (n + 1 - len(profile)))
                break
            current = successor
        profiles[space] = tuple(profile)
    return profiles


def probe_weight(q, b, r):
    return prod(q**b - q**i for i in range(r))


def check_statistics(q, n, b, rows, columns):
    """Count every ordered probe tuple and every vector via exact multiplicities."""
    probes = Counter()
    for space, profile in rows.items():
        if len(space) <= b:
            probes[profile] += probe_weight(q, b, len(space))
    assert sum(probes.values()) == q**(b * n)
    vectors = Counter()
    for space, profile in columns.items():
        vectors[profile] += probe_weight(q, 1, len(space))
    assert sum(vectors.values()) == q**n

    tuple_count = q**(b * n)
    tail_checks = 0
    for t in range(n + 1):
        rows_total = sum(count * q**(n - profile[t]) for profile, count in probes.items())
        cols_total = sum(count * q**(b * (n - profile[t])) for profile, count in vectors.items())
        assert rows_total == cols_total, (q, n, b, t, rows_total, cols_total)
        delay = sum(count * max(0, min(profile[-1], b * (t + 1)) - profile[t])
                    for profile, count in probes.items())
        assert delay * (q - 1) * q**n <= tuple_count * (q**n - 1)
        for s in range(b * (t + 1) + 1):
            event = sum(count for profile, count in probes.items()
                        if profile[t] < profile[-1] and profile[t] <= b * (t + 1) - s)
            assert event * (q - 1) * q**(s+n) <= tuple_count * q * (q**n-1)
            tail_checks += 1

    maxima = tuple(max(profile[t] for profile in probes) for t in range(n + 1))
    target = tuple(min(maxima[-1], b * (t + 1)) for t in range(n + 1))
    witnesses = [profile for profile in probes if all(a >= b for a, b in zip(profile, target, strict=True))]
    pointwise = all(a >= b for a, b in zip(maxima, target, strict=True))
    return maxima, target, bool(witnesses), maxima in probes, pointwise, tail_checks


def explicit_words(matrices, seed, n, q):
    """Independent literal word enumeration, including repeated generators."""
    layer = (seed,)
    accumulated = [seed]
    ranks = [len(normal_form(accumulated, n, q))]
    for _ in range(n):
        layer = tuple(apply_row(row, matrix, q) for row in layer for matrix in matrices)
        accumulated.extend(layer)
        ranks.append(len(normal_form(accumulated, n, q)))
    return tuple(ranks)


def make_matrix(n, transitions):
    rows = [[0] * n for _ in range(n)]
    for source, target, weight in transitions:
        rows[source][target] = weight
    return tuple(map(tuple, rows))


def polynomial_module(q):
    # The row basis is 1,x,y,xy in k[x,y]/(x^2,y^2).
    return (
        make_matrix(4, ((0, 1, 1), (2, 3, 1))),
        make_matrix(4, ((0, 2, 1), (1, 3, 1))),
    )


def named_cases():
    yield "nilpotent chain", 2, 4, (make_matrix(4, ((i, i + 1, 1) for i in range(3))),), (1, 2, 3)
    yield "chain plus singleton", 2, 4, (make_matrix(4, ((0, 1, 1), (1, 2, 1))),), (1, 2, 3)
    yield "noncommuting matrix units", 3, 3, (
        make_matrix(3, ((0, 1, 1), (1, 2, 2))),
        make_matrix(3, ((1, 0, 1), (2, 2, 1))),
    ), (0, 1, 2, 3, 4)
    for q in (2, 3, 5):
        yield "polynomial module", q, 4, polynomial_module(q), (1, 2, 3)
    yield "truncated free algebra", 2, 7, (
        make_matrix(7, ((0, 1, 1), (1, 3, 1), (2, 5, 1))),
        make_matrix(7, ((0, 2, 1), (1, 4, 1), (2, 6, 1))),
    ), (1, 2, 3)


def inspect(name, q, n, matrices, budgets, records, verbose=False):
    rows = row_profiles(n, q, matrices, max(budgets))
    columns = row_profiles(n, q, tuple(map(transpose, matrices)), 1)
    if verbose and n <= 4:
        for space, profile in rows.items():
            if len(space) == 1:
                assert explicit_words(matrices, space[0], n, q) == profile
    for b in budgets:
        result = check_statistics(q, n, b, rows, columns)
        note_result(name, q, n, b, matrices, result, records, verbose)


def note_result(name, q, n, b, matrices, result, records, verbose=False):
    maxima, target, witness, simultaneous_maxima, pointwise, tails = result
    records["budget cases"] += 1
    records["incidence identities"] += n + 1
    records["tail inequalities"] += tails
    records["strict examples"] += maxima != target
    assert pointwise, (name, q, n, b, matrices, result)
    if not witness:
        records["simultaneous target deviations"] += 1
    if not simultaneous_maxima:
        records["simultaneous maxima deviations"] += 1
    if verbose:
        print(f"{name}, q={q}, n={n}, b={b}: maxima={maxima}, lower target={target}, "
              f"simultaneous target={witness}, simultaneous maxima={simultaneous_maxima}", flush=True)
    if not pointwise or not witness or (not simultaneous_maxima and records["simultaneous maxima deviations"] == 1):
        print(f"WITNESS {name}, q={q} n={n} b={b} matrices={matrices} result={result}", flush=True)


def all_matrices(n, q):
    for flat in product(range(q), repeat=n * n):
        yield tuple(flat[i:i + n] for i in range(0, len(flat), n))


def exhaustive_graph(n, q, matrices, arity, records):
    """Reuse the small subspace lattice to exhaust unordered generator lists."""
    spaces = tuple(subspaces(n, q))
    index = {space: i for i, space in enumerate(spaces)}
    dimensions = tuple(map(len, spaces))
    joins = tuple(tuple(index[normal_form((*left, *right), n, q)] for right in spaces)
                  for left in spaces)

    def transfer(matrix):
        result = []
        for space in spaces:
            images = tuple(apply_row(row, matrix, q) for row in space)
            result.append(index[normal_form((*space, *images), n, q)])
        return tuple(result)

    rows_maps = tuple(map(transfer, matrices))
    cols_maps = tuple(transfer(transpose(matrix)) for matrix in matrices)

    def profiles(maps, generator_indices):
        transitions = maps[generator_indices[0]]
        for generator in generator_indices[1:]:
            next_map = maps[generator]
            transitions = tuple(joins[left][right] for left, right in zip(transitions, next_map, strict=True))
        result = {}
        for i, space in enumerate(spaces):
            profile = [dimensions[i]]
            current = i
            for _ in range(n):
                current = transitions[current]
                profile.append(dimensions[current])
            result[space] = tuple(profile)
        return result

    start = sum(records.values())
    for generator_indices in combinations_with_replacement(range(len(matrices)), arity):
        rows = profiles(rows_maps, generator_indices)
        columns = profiles(cols_maps, generator_indices)
        for b in range(1, n):
            result = check_statistics(q, n, b, rows, columns)
            note_result("exhaustive", q, n, b, tuple(matrices[i] for i in generator_indices), result, records)
    assert sum(records.values()) > start
    print(f"Exhausted n={n}, q={q}, generator library={len(matrices)}, arity={arity}", flush=True)


def random_matrices(random, n, q, arity, mode):
    return tuple(tuple(tuple(random.randrange(q) if (
        mode == "dense" or (mode == "triangular" and i < j) or
        (mode == "sparse" and random.randrange(4) == 0)
    ) else 0 for j in range(n)) for i in range(n)) for _ in range(arity))


def main():
    records = Counter()
    for name, q, n, matrices, budgets in named_cases():
        inspect(name, q, n, matrices, budgets, records, verbose=True)
    exhaustive_graph(2, 2, tuple(all_matrices(2, 2)), 3, records)
    exhaustive_graph(2, 3, tuple(all_matrices(2, 3)), 2, records)
    exhaustive_graph(3, 2, tuple(all_matrices(3, 2)), 2, records)

    random = Random(20261225)
    for n, q, count, budgets in ((4, 2, 180, (1, 2, 3)), (5, 2, 140, (1, 2, 3)),
                                 (6, 2, 60, (1, 2, 3)), (4, 3, 45, (1, 2, 3)),
                                 (4, 5, 24, (1, 2, 3))):
        for i in range(count):
            matrices = random_matrices(random, n, q, 1 + i % 3, ("sparse", "dense", "triangular")[(i // 3) % 3])
            inspect("random", q, n, matrices, budgets, records)
        print(f"Checked {count} seeded random actions at n={n}, q={q}", flush=True)
    print(dict(records), flush=True)


if __name__ == "__main__":
    main()
