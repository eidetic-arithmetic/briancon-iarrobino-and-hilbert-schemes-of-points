#!/usr/bin/env python3
"""Exhaustive checks of common-power recovery and Hall mass in three variables.

Run from the repository root:
    tools/lean/leancap/leancap.sh --run python3 -B \
        research/local-algebras/checks/common_power.py

Exhaustion uses every commuting nilpotent triple up to conjugacy and all
ordered generating lists for each representative. For the smallest cases we
also enumerate moment arrays directly, with no module or generation filter.
All ranks, solutions, counts and bounds are checked with exact arithmetic.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def add(left, right):
    return tuple(x + y for x, y in zip(left, right))


def transpose(matrix):
    return tuple(zip(*matrix))


class RowBasis:
    """Incremental row reduction over a prime field."""

    def __init__(self, q):
        self.q = q
        self.rows = {}

    def add(self, vector):
        row = list(vector)
        for pivot, basis in sorted(self.rows.items()):
            if row[pivot]:
                coefficient = row[pivot]
                row = [(x - coefficient * y) % self.q for x, y in zip(row, basis)]
        for pivot, coefficient in enumerate(row):
            if coefficient:
                inverse = pow(coefficient, -1, self.q)
                self.rows[pivot] = tuple(inverse * x % self.q for x in row)
                return True
        return False


def rank(rows, q):
    basis = RowBasis(q)
    return sum(basis.add(row) for row in rows)


def solve(equations, variables, q):
    """Solve a consistent augmented system, setting free coordinates to zero."""
    basis = RowBasis(q)
    for row in equations:
        basis.add(row)
    check(variables not in basis.rows, "inconsistent recovery system", equations)
    result = [0] * variables
    for pivot, row in sorted(basis.rows.items(), reverse=True):
        result[pivot] = (row[-1] - sum(x * y for x, y in zip(row[:-1], result))) % q
    return tuple(result)


def matmul(left, right, q):
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) % q
                       for col in zip(*right)) for row in left)


def matvec(matrix, vector, q):
    return tuple(sum(x * y for x, y in zip(row, vector)) % q for row in matrix)


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def power(matrix, exponent, q):
    result = identity(len(matrix))
    for _ in range(exponent):
        result = matmul(result, matrix, q)
    return result


def inverse(matrix, q):
    n = len(matrix)
    columns = (solve((row + (b,) for row, b in zip(matrix, col)), n, q)
               for col in identity(n))
    return transpose(columns)


@cache
def module_orbits(q, n):
    """Enumerate all labeled triples, then partition by simultaneous conjugacy."""
    vectors = tuple(product(range(q), repeat=n))
    matrices = tuple(product(vectors, repeat=n))
    zero = ((0,) * n,) * n
    nilpotents = tuple(m for m in matrices if power(m, n, q) == zero)
    commuting = {m: {p for p in nilpotents if matmul(m, p, q) == matmul(p, m, q)}
                 for m in nilpotents}
    remaining = {(x, y, t) for x in nilpotents for y in commuting[x]
                 for t in commuting[x] & commuting[y]}
    num_triples = len(remaining)
    group = [(g, inverse(g, q)) for g in matrices if rank(g, q) == n]
    check(len(group) == prod(q**n - q**i for i in range(n)), "GL count", q, n)
    classes = []
    while remaining:
        representative = min(remaining)
        orbit = set()
        stabilizer = 0
        for g, g_inv in group:
            moved = tuple(matmul(matmul(g, m, q), g_inv, q) for m in representative)
            orbit.add(moved)
            stabilizer += moved == representative
        check(orbit <= remaining, "conjugacy classes overlap", q, n, representative)
        check(len(group) == len(orbit) * stabilizer, "orbit-stabilizer", q, n)
        classes.append((representative, stabilizer, len(orbit)))
        remaining.difference_update(orbit)
    check(sum(size for _, _, size in classes) == num_triples, "orbit partition", q, n)
    return len(group), tuple(classes)


@cache
def monomials(cutoff):
    """Terms of total degree < cutoff, ordered by degree then monomial."""
    return tuple(sorted((exponents for exponents in product(range(cutoff), repeat=3)
                         if sum(exponents) < cutoff), key=lambda e: (sum(e), e)))


def generation_count(q, n, c, top):
    if top > c:
        return 0
    return q**(c * (n - top)) * prod(q**c - q**i for i in range(top))


def generating_lists(matrices, width, q):
    n = len(matrices[0])
    radical = tuple(col for matrix in matrices for col in transpose(matrix))
    top = n - rank(radical, q)
    # Here generation is tested independently by the spans of translates.
    powers = action_powers(matrices, n, q)
    translates = {v: tuple(matvec(m, v, q) for m in powers.values())
                  for v in product(range(q), repeat=n)}
    lists = [
        vectors for vectors in product(translates, repeat=width)
        if rank((w for v in vectors for w in translates[v]), q) == n
    ]
    check(len(lists) == generation_count(q, n, width, top), "generation", top, width)
    return top, lists


def action_powers(matrices, n, q):
    one = identity(n)
    powers = {e: one for e in monomials(1)}
    for e in monomials(n)[1:]:
        variable = next(i for i, value in enumerate(e) if value)
        previous = list(e)
        previous[variable] -= 1
        powers[e] = matmul(matrices[variable], powers[tuple(previous)], q)
    return powers


def moments(powers, inputs, outputs, q):
    values = []
    for matrix in powers.values():
        for vector in inputs:
            translated = matvec(matrix, vector, q)
            values.extend(sum(x * y for x, y in zip(translated, functional)) % q
                          for functional in outputs)
    return tuple(values)


class RecoveryCheck:
    def __init__(self, q, n, a, b):
        self.q, self.n, self.a, self.b = q, n, a, b
        self.keys = tuple((e, i, j) for e in monomials(n)
                          for i in range(a) for j in range(b))
        self.order = tuple(sorted(self.keys, key=lambda key: (key[0][2], sum(key[0][:2]), key)))
        self.term_lists = {
            width: tuple((e, i) for e in monomials(n) for i in range(width))
            for width in (a, b)
        }
        self.coverage = Counter()

    def hankel(self, values):
        entries = dict(zip(self.keys, values))
        return tuple(tuple(entries.get((add(e, f), i, j), 0)
                           for f, j in self.term_lists[self.b])
                     for e, i in self.term_lists[self.a])

    def downsets(self, rows, width):
        """Scan in reverse order modulo all rows of higher t-degree."""
        terms = self.term_lists[width]
        order = sorted(range(len(terms)), reverse=True,
                       key=lambda k: (terms[k][0][2], sum(terms[k][0][:2]), terms[k]))
        lists = [set() for _ in range(width)]
        basis = RowBasis(self.q)
        for k in order:
            if basis.add(rows[k]):
                e, i = terms[k]
                lists[i].add(e)
        for shape in lists:
            for e in shape:
                for variable, count in enumerate(e):
                    if count:
                        divisor = tuple(x - int(v == variable) for v, x in enumerate(e))
                        check(divisor in shape, "not a downset", e, divisor, shape)
        return tuple(map(frozenset, lists))

    @staticmethod
    def split(e, left, right):
        x, y, d = e
        for u, v in product(range(x + 1), range(y + 1)):
            beta, gamma = (u, v, d), (x - u, y - v, d)
            if beta not in left and gamma not in right:
                return beta, gamma
        return None

    @cache
    def recording_plan(self, left, right, h):
        records = []
        for e, i, j in self.order:
            split = self.split(e, left[i], right[j])
            records.append(((e, i, j), split))

        for d, h_d in enumerate(h):
            # Both ideals contain every S term of degree >= n-d, so no
            # product complement can persist to degree 2(n-d).
            full = 0
            bound = 2 * (self.n - d)
            for u, v in product(left, right):
                covolume = sum(self.split((x, y, d), u, v) is None
                               for x in range(bound) for y in range(bound - x))
                size_u = sum(e[2] == d for e in u)
                size_v = sum(e[2] == d for e in v)
                excess = covolume - size_u - size_v
                check(excess <= 0 or excess**2 <= 4 * size_u * size_v,
                      "product covolume bound", d, u, v, covolume)
                full += covolume
            # Exact comparison with h_d * (sqrt(a) + sqrt(b))**2.
            difference = full - h_d * (self.a + self.b)
            check(difference <= 0 or difference**2 <= 4 * h_d**2 * self.a * self.b,
                  "too many recorded moments", d, h_d, full)
        return tuple(records)

    @staticmethod
    def later_terms(cutoff, width, lead):
        """Terms later than the first S term, including all positive t terms."""
        x, y, position = lead
        lead_key = (x + y, x, y, position)
        return tuple((e, i) for e in monomials(cutoff) for i in range(width)
                     if e[2] or (sum(e[:2]), *e[:2], i) > lead_key)

    @cache
    def witness_plan(self, d, beta, i, gamma, j):
        # beta and gamma store the common layer d for lookup in the downsets.
        # Apply t^d exactly once when multiplying monomials in the pairing.
        first = (beta[0], beta[1], 0), i
        second = (gamma[0], gamma[1], 0), j
        unknowns = self.later_terms(self.n - d, self.a, (*beta[:2], i))
        tests = self.later_terms(self.n - d, self.b, (*gamma[:2], j))

        def pair(row, col):
            u, i = row
            v, j = col
            return add(add(u, v), (0, 0, d)), i, j

        equations = tuple(tuple(pair(u, z) for u in unknowns) + (pair(first, z),)
                          for z in tests)
        result = tuple(pair(u, second) for u in unknowns)
        return equations, result

    def recover(self, data, plan):
        known = dict(data)

        def value(key):
            return 0 if sum(key[0]) >= self.n else known[key]

        for (e, i, j), split in reversed(plan):
            if split is None:
                continue
            d = e[2]
            equations, result = self.witness_plan(d, split[0], i, split[1], j)
            augmented = (tuple(value(key) for key in row[:-1]) + (-value(row[-1]) % self.q,)
                         for row in equations)
            lift = solve(augmented, len(result), self.q)
            known[e, i, j] = -sum(c * value(key) for c, key in zip(lift, result)) % self.q
            if d and known[e, i, j]:
                self.coverage["positive-layer nonzero recovery"] += 1
                doubled = ((e[0], e[1], 2 * d), i, j)
                if sum(doubled[0]) >= self.n:
                    self.coverage["doubled exponent would vanish"] += 1
            if any(c and key[0][2] > d and value(key) for c, key in zip(lift, result)):
                self.coverage["higher t term used in recovery"] += 1
        return tuple(known[key] for key in self.keys)

    def verify(self, values, h_expected):
        pairing = self.hankel(values)
        dual = transpose(pairing)
        left, right = self.downsets(pairing, self.a), self.downsets(dual, self.b)
        for lists, side in ((left, pairing), (right, dual)):
            check(sum(map(len, lists)) == self.n, "wrong list size", lists)
            terms = self.term_lists[len(lists)]
            ranks = [rank((row for row, (e, _) in zip(side, terms) if e[2] >= d), self.q)
                     for d in range(self.n + 1)]
            h = tuple(ranks[d] - ranks[d + 1] for d in range(self.n))
            check(h == h_expected, "Hankel filtration versus action", h, h_expected)
            check(h == tuple(sum(e[2] == d for shape in lists for e in shape)
                             for d in range(self.n)), "two-list layer sizes", lists, h)
        plan = self.recording_plan(left, right, h_expected)
        entries = dict(zip(self.keys, values))
        data = tuple((key, entries[key]) for key, split in plan if split is None)
        check(self.recover(data, plan) == values, "reconstruction", data, left, right)
        self.coverage["different nonempty downset lists"] += (
            [shape for shape in left if shape] != [shape for shape in right if shape]
        )
        return left, right, data


def verify_case(q, n, a, b, raw=False):
    case = RecoveryCheck(q, n, a, b)
    group_order, classes = module_orbits(q, n)
    arrays = set()
    encodings = set()
    predicted, hall = Counter(), Counter()
    observed, labeled = Counter(), Counter()
    for matrices, aut, orbit_size in classes:
        u, inputs = generating_lists(matrices, a, q)
        v, outputs = generating_lists(tuple(map(transpose, matrices)), b, q)
        if not inputs or not outputs:
            continue
        top_socle = u, v
        hall[top_socle] += Fraction(1, aut)
        labeled[top_socle] += orbit_size
        expected = Fraction(generation_count(q, n, a, u) * generation_count(q, n, b, v), aut)
        predicted[top_socle] += expected
        powers = action_powers(matrices, n, q)
        ranks = [rank(power(matrices[-1], d, q), q) for d in range(n + 1)]
        h = tuple(ranks[d] - ranks[d + 1] for d in range(n))
        module_arrays = {moments(powers, left, right, q)
                         for left, right in product(inputs, outputs)}
        check(len(module_arrays) == expected, "Hall identity in one module", q, n, a, b)
        check(arrays.isdisjoint(module_arrays), "array in two isomorphism classes", q, n, a, b)
        arrays.update(module_arrays)
        observed[top_socle] += len(module_arrays)
        for values in module_arrays:
            encoding = case.verify(values, h)
            check(encoding not in encodings, "two arrays with equal encoded data", encoding)
            encodings.add(encoding)
    check(observed == predicted, "Hall identity in each exact top and socle stratum")
    check(labeled == Counter({k: group_order * value for k, value in hall.items()}),
          "labeled tuples versus Hall mass")
    if raw:
        all_rank_n = {values for values in product(range(q), repeat=len(case.keys))
                      if rank(case.hankel(values), q) == n}
        check(all_rank_n == arrays, "direct exhaustion versus module enumeration", q, n, a, b)
    print(f"F{q}, n={n}, {a}x{b}: {len(arrays)} arrays, "
          f"{sum(labeled.values())} labeled triples, Hall mass {sum(hall.values())}, "
          f"strata {dict(sorted(observed.items()))}")
    return case.coverage


def verify_exact_rectangular_example():
    # Direct sum of a three-term t-chain and the planar square-zero algebra.
    # It has top 2 and socle 3, with a nonzero t^2 action.
    n, q = 6, 2

    def action(edges):
        return tuple(tuple(int((j, i) in edges) for j in range(n)) for i in range(n))

    x = action({(3, 4)})
    y = action({(3, 5)})
    t = action({(0, 1), (1, 2), (3, 4), (3, 5)})
    matrices = x, y, t
    check(all(matmul(m, m_prime, q) == matmul(m_prime, m, q)
              for m, m_prime in product(matrices, repeat=2)), "fixture commutativity")
    e = identity(n)
    inputs = add(e[0], e[3]), e[0]
    outputs = add(e[2], e[4]), add(e[2], e[5]), e[2]
    powers = action_powers(matrices, n, q)
    case = RecoveryCheck(q, n, 2, 3)
    u = n - rank((c for m in matrices for c in transpose(m)), q)
    v = n - rank((row for m in matrices for row in m), q)
    check((u, v) == (2, 3), "fixture top and socle", u, v)
    case.verify(moments(powers, inputs, outputs, q), (3, 2, 1, 0, 0, 0))
    print("F2, n=6, 2x3: exact top and socle fixture with t^2 nonzero")
    return case.coverage


def verify_pure_power_extension():
    """Vary every lower moment in a 2-by-3 degree-cut construction."""
    q, a, b, d = 2, 2, 3, 1
    top = {((1, 0, 0), 1, 1): 1, ((0, 1, 0), 0, 2): 1}
    compressed_rank = min(a, 3 * b) + min(3 * a, b)
    for p in (1, 2):
        case = RecoveryCheck(q, d + p + 1, a, b)
        left, right = case.term_lists[a], case.term_lists[b]
        pure_extension = {((0, 0, d + p), 0, 0): 1}
        entries = top | pure_extension
        pairing = case.hankel(tuple(entries.get(key, 0) for key in case.keys))
        for j in (0, 1):
            rows = [i for i, (e, k) in enumerate(left)
                    if sum(e) == j and (e, k) != ((0, 0, j), 0)]
            cols = [i for i, (e, k) in enumerate(right)
                    if sum(e) == d - j and (e, k) != ((0, 0, d - j), 0)]
            check(rank((tuple(pairing[i][k] for k in cols) for i in rows), q)
                  == min(len(rows), len(cols)), "compressed complementary block", j)
        lower_keys = [key for key in case.keys if sum(key[0]) < d]
        for values in product(range(q), repeat=len(lower_keys)):
            entries = top | pure_extension | dict(zip(lower_keys, values))
            pairing = case.hankel(tuple(entries.get(key, 0) for key in case.keys))
            n = rank(pairing, q)
            check(n == compressed_rank + p, "rank of pure extension", p, values, n)
            check(rank((row for (e, _), row in zip(left, pairing) if sum(e)), q) == n - a,
                  "pure extension top", p, values)
            check(rank((row for (e, _), row in zip(right, transpose(pairing)) if sum(e)), q)
                  == n - b, "pure extension socle", p, values)
    print("F2, 2x3: all 128 lower-degree assignments at two pure-power extensions")


def main():
    coverage = Counter()
    for q, n, a, b, raw in (
        (2, 1, 2, 3, True),
        (2, 2, 1, 2, True),
        (2, 2, 2, 3, False),
        (2, 3, 1, 1, True),
        (2, 3, 1, 2, False),
        (2, 3, 2, 1, False),
        (3, 2, 1, 2, False),
    ):
        coverage.update(verify_case(q, n, a, b, raw))
    coverage.update(verify_exact_rectangular_example())
    verify_pure_power_extension()
    for feature in ("positive-layer nonzero recovery", "doubled exponent would vanish",
                    "higher t term used in recovery", "different nonempty downset lists"):
        check(coverage[feature] > 0, "coverage gap", feature)
    print("Recovery coverage:", dict(sorted(coverage.items())))


if __name__ == "__main__":
    main()
