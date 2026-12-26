#!/usr/bin/env python3
"""Exhaust the F2 punctual ideals and test the kernel-flag descent.

Run with tools/lean/leancap/leancap.sh --run python3 -B followed by this path.
The only arithmetic is bit-vector linear algebra over F2. Ideal extension
enumerates all hyperplanes of K/mK, starting at the unit ideal. Every
length-n ideal appears because its quotient has a one-dimensional socle
submodule. We work modulo m^(n+1), which also preserves minimal generator
counts for the plane ideals, including ideals containing all degree-n terms.
"""

import argparse
from collections import Counter, defaultdict
from functools import cache, lru_cache


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def positions(vector):
    while vector:
        bit = vector & -vector
        yield bit.bit_length()-1
        vector ^= bit


def pivot(row):
    return row & -row


@lru_cache(maxsize=1024)
def pivot_lookup(rows):
    indexed = {pivot(row): row for row in rows}
    return indexed, sum(indexed)


def reduce(rows, vector):
    indexed, pivots = pivot_lookup(rows)
    remaining = vector & pivots
    while remaining:
        bit = remaining & -remaining
        vector ^= indexed[bit]
        remaining ^= bit
    return vector


def rref(vectors):
    rows = {}
    pivots = 0
    for vector in vectors:
        remaining = vector & pivots
        while remaining:
            bit = remaining & -remaining
            vector ^= rows[bit]
            remaining ^= bit
        if vector:
            bit = pivot(vector)
            for old_bit, row in rows.items():
                if row & bit:
                    rows[old_bit] = row ^ vector
            rows[bit] = vector
            pivots |= bit
    return tuple(rows[bit] for bit in sorted(rows))


def linear_span(unit_vectors):
    result = [0]
    for vector in unit_vectors:
        result.extend([old ^ vector for old in result])
    return result


class Truncation:
    def __init__(self, limit):
        self.limit = limit
        self.layer_count = limit+1
        self.plane_terms = tuple((x, degree-x) for degree in range(limit+1)
                                 for x in range(degree+1))
        self.width = len(self.plane_terms)
        self.mask = (1 << self.width)-1
        self.layer_widths = tuple((limit-d+1)*(limit-d+2)//2
                                  for d in range(self.layer_count))
        self.offsets = tuple(sum(self.layer_widths[:d]) for d in range(self.layer_count))
        self.terms = tuple((*xy, d) for d in range(self.layer_count)
                           for xy in self.plane_terms[:self.layer_widths[d]])
        self.moves = self.multiplications(self.terms, 3)
        self.plane_moves = self.multiplications(self.plane_terms, 2)
        self.layers = tuple(d for _, _, d in self.terms)
        self.units = tuple(1 << i for i in range(len(self.terms)))

    @staticmethod
    def multiplications(terms, variables):
        index = {exponent: 1 << i for i, exponent in enumerate(terms)}
        return tuple(tuple(index.get(tuple(power+int(i == axis)
                                           for i, power in enumerate(exponent)), 0)
                           for exponent in terms) for axis in range(variables))

    @staticmethod
    def multiply(vector, moves):
        return sum(moves[k] for k in positions(vector))

    def slice(self, vector, layer):
        return (vector >> self.offsets[layer]) & ((1 << self.layer_widths[layer])-1)

    def quotient_basis(self, ideal, width):
        pivots = sum(map(pivot, ideal))
        return tuple(1 << i for i in range(width) if not ((1 << i) & pivots))

    def children(self, ideal):
        radical = rref(self.multiply(row, move) for row in ideal for move in self.moves)
        residues = tuple(reduce(radical, row) for row in ideal)
        quotient = rref(residues)
        for form in linear_span(map(pivot, quotient))[1:]:
            nonzero = [i for i, row in enumerate(residues) if (row & form).bit_count() % 2]
            eliminate = nonzero.pop()
            modified = set(nonzero)
            # The last nonzero pivot can be deleted without changing any
            # earlier remaining pivot, so the child is already in RREF.
            yield tuple(row ^ ideal[eliminate] if i in modified else row
                        for i, row in enumerate(ideal) if i != eliminate)

    def ideals(self):
        current = {self.units}
        for n in range(1, self.limit+1):
            current = {child for ideal in current for child in self.children(ideal)}
            yield n, current

    def grow(self, base, lower, t_annihilator):
        candidates = [v for v in t_annihilator if
                      all(not reduce(lower, self.multiply(v, move)) for move in self.moves[:2])]
        return rref((*base, *candidates))

    def flags(self, ideal):
        reps = linear_span(self.quotient_basis(ideal, len(self.terms)))
        annihilated = [v for v in reps if not reduce(ideal, self.multiply(v, self.moves[2]))]
        colon = rref((*ideal, *annihilated))
        flag = [ideal]
        while flag[-1] != colon:
            step = self.grow(ideal, flag[-1], annihilated)
            check(len(step) > len(flag[-1]), "socle flag stopped early")
            flag.append(step)
        yield "full", tuple(flag), (True,)*(len(flag)-1)

        # Use up to four socle lines and stop after at most two marked
        # steps, retaining the colon as an unmarked endpoint when proper.
        lines = [v for v in annihilated if v and
                 all(not reduce(ideal, self.multiply(v, move)) for move in self.moves[:2])]
        for line in lines[:4]:
            step = rref((*ideal, line))
            if step == colon:
                continue
            second = self.grow(ideal, step, annihilated)
            middle = (step, second) if second not in (step, colon) else (step,)
            yield "partial", (ideal, *middle, colon), (True,)*len(middle)+(False,)

    @cache
    def chart(self, ideal):
        rows_by_layer = [[] for _ in range(self.layer_count)]
        for row in ideal:
            rows_by_layer[self.layers[pivot(row).bit_length()-1]].append(row)
        planes, tables = [], []
        for i, rows in enumerate(rows_by_layer):
            pure = tuple(1 << j for j in range(self.layer_widths[i], self.width))
            planes.append(tuple(self.slice(row, i) for row in rows)+pure)
            # A row's coefficient at layer j is already normal modulo I_j.
            tables.append(tuple(sum(self.slice(row, j) << (k*self.width)
                                    for k, row in enumerate(rows))
                                for j in range(i+1, self.layer_count)))
        return tuple(planes), tuple(tables)

    @cache
    def info(self, plane):
        product_rows = rref(self.multiply(row, move)
                            for row in plane for move in self.plane_moves)
        mu = len(plane)-len(product_rows)
        standard = self.quotient_basis(plane, self.width)
        socle_rank = len(rref(
            reduce(plane, self.multiply(v, self.plane_moves[0])) |
            (reduce(plane, self.multiply(v, self.plane_moves[1])) << self.width)
            for v in standard
        ))
        return mu, len(standard)-socle_rank, product_rows

    def value(self, table, source, vector):
        result = 0
        i = 0
        while table and vector:
            bit = table & -table
            skip = (bit.bit_length()-1)//self.width
            i += skip
            table >>= skip*self.width
            if vector & pivot(source[i]):
                result ^= table & self.mask
            table >>= self.width
            i += 1
        return result

    def encode(self, flag):
        charts = tuple(self.chart(ideal) for ideal in flag)
        profile = tuple(planes for planes, _ in charts)
        shifts = tuple(tuple(tuple(tables[i][h-1] for i in range(self.layer_count-h))
                             for _, tables in charts)
                       for h in range(1, self.layer_count))
        check(all(profile[-1][i] == profile[0][i+1] for i in range(self.limit)),
              "colon t-coefficient planes")
        return profile, shifts

    def cover(self, profile, marked):
        for i in range(self.layer_count):
            for a, enabled in enumerate(marked, 1):
                lower, upper = profile[a-1][i], profile[a][i]
                check(all(not reduce(upper, row) for row in lower), "nested plane ideals")
                if enabled:
                    mu, _, product_rows = self.info(upper)
                    s = len(upper)-len(lower)
                    check(all(not reduce(lower, row) for row in product_rows),
                          "marked plane inclusion", i, a)
                    check(len(lower)-len(product_rows) == mu-s >= 0, "mu subtraction")
                    check(self.info(lower)[1] >= s, "socle subtraction")

    def identities(self, f, profile, h, marked, coverage):
        for a, planes in enumerate(profile):
            for i, table in enumerate(f[a]):
                j = i+h
                source, target = planes[i], planes[j]
                if table:
                    coverage["nonzero difference"] += 1
                    coverage["nonzero shift >= 2"] += h >= 2
                    for row in source:
                        value = self.value(table, source, row)
                        for move in self.plane_moves:
                            check(self.value(table, source, self.multiply(row, move)) ==
                                  reduce(target, self.multiply(value, move)),
                                  "S-linearity", h, i, a)
                if i+1 < len(f[a]):
                    for row in source:
                        check(self.value(f[a][i+1], planes[i+1], row) ==
                              reduce(planes[j+1], self.value(table, source, row)),
                              "multiplication by t", h, i, a)
                if a:
                    lower, lower_target = profile[a-1][i], profile[a-1][j]
                    below = f[a-1][i]
                    for row in lower:
                        check(self.value(table, source, row) ==
                              reduce(target, self.value(below, lower, row)),
                              "flag inclusion", h, i, a)
                    if marked[a-1]:
                        for row in source:
                            value = self.value(table, source, row)
                            for move in self.plane_moves:
                                check(self.value(below, lower, self.multiply(row, move)) ==
                                      reduce(lower_target, self.multiply(value, move)),
                                      "flag multiplication", h, i, a)
        check(f[-1] == f[0][1:]+(0,), "colon shift identity", h)

    def bounds(self, profile, h, i, a, marked):
        j = i+h
        lower, upper = profile[a-1][i], profile[a][i]
        lower_target, upper_target = profile[a-1][j], profile[a][j]
        s_i, s_j = len(upper)-len(lower), len(upper_target)-len(lower_target)
        if not marked:
            return self.info(lower)[0]*s_j, s_i*self.info(upper_target)[1]
        return (self.info(upper)[0]-s_i)*s_j, s_i*(self.info(lower_target)[1]-s_j)

    def fibers(self, options, profile, h, marked, coverage):
        total_down = total_up = 0
        for i in range(self.layer_count-h):
            paths = {tuple(f[a][i] for a in range(len(profile))) for f in options}
            if len(paths) < 2:
                continue
            down_cost = up_cost = 0
            for a, enabled in enumerate(marked, 1):
                down, up = self.bounds(profile, h, i, a, enabled)
                by_upper, by_lower = defaultdict(set), defaultdict(set)
                for path in paths:
                    by_upper[path[a]].add(path[a-1])
                    by_lower[path[a-1]].add(path[a])
                for direction, groups, cost in (("down", by_upper, down), ("up", by_lower, up)):
                    count = max(map(len, groups.values()))
                    check(count <= 1 << cost, "conditional edge count", h, i, a, direction,
                          count, cost)
                    if enabled and count > 1:
                        coverage[f"marked {direction} branching"] += 1
                        coverage[f"marked {direction} attaining bound"] += count == 1 << cost
                    if not enabled and count > 1:
                        coverage[f"unmarked {direction} branching"] += 1
                down_cost += down
                up_cost += up
            for endpoint, cost in ((0, up_cost), (-1, down_cost)):
                counts = Counter(path[endpoint] for path in paths)
                check(max(counts.values()) <= 1 << cost, "conditional full flag count")
            beta_i = max(self.info(planes[i])[0] for planes in profile)
            j = i+h
            beta_j = max(self.info(planes[j])[1] for planes in profile)
            q_i = len(profile[-1][i])-len(profile[0][i])
            q_j = len(profile[-1][j])-len(profile[0][j])
            saving = sum((len(profile[a][i])-len(profile[a-1][i]))*
                         (len(profile[a][j])-len(profile[a-1][j]))
                         for a, marked_step in enumerate(marked, 1) if marked_step)
            check(down_cost <= beta_i*q_j-saving and up_cost <= q_i*beta_j-saving,
                  "the two charges")
            total_down += down_cost
            total_up += up_cost
        # At the terminal slice the target is zero. In the opposite
        # direction, fix the whole first map before traversing the flag.
        check(all(not option[-1][-1] for option in options), "terminal map")
        check(len(options) <= 1 << total_down, "whole shift descending count")
        starts = Counter(option[0][0] for option in options)
        check(max(starts.values()) <= 1 << total_up, "whole shift ascending count")

    def audit(self, kernels, n):
        groups = defaultdict(set)
        flags = Counter()
        coverage = Counter()
        for ideal in kernels:
            check(len(ideal)+n == len(self.terms), "ideal colength")
            check(all(not reduce(ideal, self.multiply(row, move))
                      for row in ideal for move in self.moves), "ideal closure")
            for kind, flag, marked in self.flags(ideal):
                profile, shifts = self.encode(flag)
                flags[kind] += 1
                groups[kind, marked, profile].add(shifts)
        check(sum(map(len, groups.values())) == flags.total(), "flag encodings coincide")
        for (_, marked, profile), records in groups.items():
            self.cover(profile, marked)
            lengths = [self.width-len(plane) for plane in profile[0]]
            check(sum(lengths) == n and lengths == sorted(lengths, reverse=True),
                  "section lengths")
            if len(records) == 1:
                continue
            for h in range(1, self.layer_count):
                fixed_prefix = defaultdict(set)
                for record in records:
                    fixed_prefix[record[:h-1]].add(record[h-1])
                for options in fixed_prefix.values():
                    if len(options) < 2:
                        continue
                    coverage["varying shift fibers"] += 1
                    first = min(options)
                    for other in options-{first}:
                        difference = tuple(tuple(u ^ v for u, v in zip(left, right))
                                           for left, right in zip(first, other))
                        self.identities(difference, profile, h, marked, coverage)
                    self.fibers(options, profile, h, marked, coverage)
        print(f"length {n}: {len(kernels)} ideals, {dict(flags)}, {len(groups)} profiles")
        return coverage


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, default=6, choices=range(1, 7))
    args = parser.parse_args()
    truncation = Truncation(args.max_length)
    coverage = Counter()
    for n, kernels in truncation.ideals():
        coverage.update(truncation.audit(kernels, n))
    if args.max_length == 6:
        for required in ("nonzero shift >= 2", "marked down branching", "marked up branching"):
            check(coverage[required], "missing nontrivial coverage", required, coverage)
    print("Coverage:", dict(sorted(coverage.items())))


if __name__ == "__main__":
    main()
