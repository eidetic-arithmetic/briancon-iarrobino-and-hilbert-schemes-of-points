#!/usr/bin/env python3
"""Check finite socle deletion, curve transfer, and the two reconstruction tests.

Binary ideal enumeration comes from kernel_flags. All pressure calculations
use separate row reduction, also used on examples over F3 and F4 of rank two.
"""

from collections import Counter
from functools import cache
from itertools import combinations, product

from kernel_flags import Truncation, check


class Field:
    def __init__(self, order):
        self.order = order
        self.values = range(order)
        if order == 4:
            # 0, 1, a, 1+a, with a^2=a+1.
            self.mult = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
            self.add = tuple(tuple(i ^ j for j in self.values) for i in self.values)
        else:
            self.mult = tuple(tuple(i*j % order for j in self.values) for i in self.values)
            self.add = tuple(tuple((i+j) % order for j in self.values) for i in self.values)
        self.neg = tuple(row.index(0) for row in self.add)
        self.inverse = tuple(row.index(1) if any(row) else 0 for row in self.mult)

    def axpy(self, vector, scalar, row):
        if not scalar:
            return vector
        add, mult = self.add, self.mult[scalar]
        return tuple(add[v][mult[u]] for v, u in zip(vector, row))

    def rref(self, vectors):
        rows = {}
        for vector in vectors:
            for pivot, row in sorted(rows.items()):
                vector = self.axpy(vector, self.neg[vector[pivot]], row)
            if any(vector):
                pivot = next(i for i, value in enumerate(vector) if value)
                vector = tuple(self.mult[self.inverse[vector[pivot]]][value] for value in vector)
                for i, row in rows.items():
                    rows[i] = self.axpy(row, self.neg[row[pivot]], vector)
                rows[pivot] = vector
        return tuple(rows[i] for i in sorted(rows))

    @staticmethod
    def pivot(row):
        return next(i for i, value in enumerate(row) if value)

    @cache
    def echelon(self, basis):
        return tuple((self.pivot(row), row) for row in basis)

    def mod(self, vector, basis):
        for index, row in self.echelon(basis):
            vector = self.axpy(vector, self.neg[vector[index]], row)
        return vector

    def span_vector(self, coefficients, basis, width):
        vector = (0,) * width
        for coefficient, row in zip(coefficients, basis):
            vector = self.axpy(vector, coefficient, row)
        return vector

    def kernel(self, images, domain):
        """Return the kernel from the columns of the map on a domain basis."""
        if not domain:
            return ()
        equations = self.rref(zip(*images))
        pivots = {self.pivot(row): row for row in equations}
        result = []
        for index in range(len(domain)):
            if index not in pivots:
                coefficients = [0] * len(domain)
                coefficients[index] = 1
                for pivot, row in pivots.items():
                    coefficients[pivot] = self.neg[row[index]]
                result.append(self.span_vector(coefficients, domain, len(domain[0])))
        return self.rref(result)

    def subspaces(self, basis, dimension):
        """Enumerate all reduced row echelon matrices on the given basis."""
        width = len(basis)
        for pivots in combinations(range(width), dimension):
            free_entries = [(i, j) for i, pivot in enumerate(pivots)
                            for j in range(pivot+1, width) if j not in pivots]
            for values in product(self.values, repeat=len(free_entries)):
                rows = [[int(j == pivot) for j in range(width)] for pivot in pivots]
                for (i, j), value in zip(free_entries, values):
                    rows[i][j] = value
                yield tuple(self.span_vector(row, basis, len(basis[0])) for row in rows)


def gaussian(q, n, k):
    if not 0 <= k <= n:
        return 0
    numerator = denominator = 1
    for i in range(k):
        numerator *= q**(n-i)-1
        denominator *= q**(k-i)-1
    return numerator // denominator


class Module:
    def __init__(self, field, truncation, rank=1):
        self.field = field
        self.terms = tuple((block, *term) for block in range(rank)
                           for term in truncation.terms)
        self.index = {term: i for i, term in enumerate(self.terms)}
        self.width = len(self.terms)
        self.zero = (0,) * self.width
        self.units = tuple(tuple(int(i == j) for j in range(self.width))
                           for i in range(self.width))
        self.moves = tuple(tuple(self.index.get((block, *(power + int(axis == j)
                                                         for j, power in enumerate(term))))
                                 for block, *term in self.terms) for axis in range(3))

    def monomial(self, block, x=0, y=0, t=0):
        return self.units[self.index[block, x, y, t]]

    def var(self, vector, axis):
        result = [0] * self.width
        for value, target in zip(vector, self.moves[axis]):
            if value and target is not None:
                result[target] = value
        return tuple(result)

    def power(self, vector, exponent):
        for _ in range(exponent):
            vector = self.var(vector, 2)
        return vector

    def multiply(self, rows):
        return self.field.rref(self.var(row, axis) for row in rows for axis in range(3))

    @cache
    def radical(self, ideal):
        return self.multiply(ideal)

    def generate(self, generators):
        rows = self.field.rref(generators)
        while True:
            enlarged = self.field.rref((*rows, *self.multiply(rows)))
            if enlarged == rows:
                return rows
            rows = enlarged

    def normal_basis(self, basis):
        pivots = {self.field.pivot(row) for row in basis}
        return tuple(unit for i, unit in enumerate(self.units) if i not in pivots)

    def quotient(self, rows, modulus):
        return self.field.rref(self.field.mod(row, modulus) for row in rows)

    def z(self, vector, axis, coefficients):
        result = self.var(vector, axis)
        for degree, coefficient in enumerate(coefficients, 1):
            result = self.field.axpy(result, self.field.neg[coefficient],
                                     self.power(vector, degree))
        return result

    def annihilator(self, source, target, forms):
        forms = tuple(forms)
        return self.field.kernel(
            tuple(sum((self.field.mod(form(row), target) for form in forms), ())
                  for row in source), source)

    def curve(self, source, target, height, coefficients):
        x, y = coefficients
        return self.annihilator(source, target, (
            lambda row: self.power(row, height),
            lambda row: self.z(row, 0, x),
            lambda row: self.z(row, 1, y),
        ))

    @cache
    def socle(self, ideal):
        return self.curve(self.normal_basis(ideal), ideal, 1, ((), ()))

    def colength(self, ideal):
        return self.width-len(ideal)

    def connections(self, source, axis, target):
        return self.quotient((self.var(row, axis) for row in source), target)

    def test_reconstruction(self, smaller, larger, plane, stats):
        f = self.field
        larger_radical = self.radical(larger)
        smaller_radical = self.radical(smaller)
        s = len(larger)-len(smaller)
        c = len(larger)-len(larger_radical)
        d = len(larger_radical)-len(self.radical(larger_radical))
        check(len(plane) == c-s, "reconstruction codimension")
        check(f.rref((*plane, *larger_radical)) == smaller, "reconstruction plane")
        stack = tuple(sum((f.mod(self.var(row, axis), smaller) for axis in range(3)), ())
                      for row in self.socle(larger))
        injective = len(f.rref(stack)) == len(self.socle(larger))
        direct_colon = f.rref((*smaller, *self.socle(smaller)))
        check(injective == (direct_colon == larger), "colon test", f.order, s, c)
        span = self.quotient(self.multiply(plane), self.radical(larger_radical))
        defect = len(larger_radical)-len(smaller_radical)
        for threshold in range(d+1):
            check((len(span) >= d-threshold) == (defect <= threshold), "defect test")
        actual_joint_image = self.quotient(
            self.multiply(self.quotient(larger, smaller)), smaller_radical)
        check(len(actual_joint_image) == defect, "joint image and defect")
        stats["reconstruction tests"] += 1
        stats["colon accepted"] += injective
        stats["colon rejected"] += not injective
        stats["zero defect accepted"] += injective and not defect
        stats["positive defect accepted"] += injective and defect > 0
        stats["positive defect rejected"] += not injective and defect > 0
        return injective, defect

    def test_deletion(self, smaller, space, stats, coefficients):
        f = self.field
        larger = f.rref((*smaller, *space))
        radical, new_radical = self.radical(smaller), self.radical(larger)
        socle, new_socle = self.socle(smaller), self.socle(larger)
        k = len(space)
        b = len(self.quotient(self.multiply(space), radical))
        check(self.colength(larger) == self.colength(smaller)-k, "deletion length")
        check(len(new_radical)-len(radical) == b, "deletion benefit")
        g, new_g = len(smaller)-len(radical), len(larger)-len(new_radical)
        check(new_g == g+k-b, "deletion generator identity")
        check(len(new_socle) <= len(socle)-k+3*k, "reverse fiber socle bound")
        plane = self.quotient(smaller, new_radical)
        self.test_reconstruction(smaller, larger, plane, stats)
        stats["deletions"] += 1
        stats["dimension >= 2"] += k >= 2
        stats["benefit exceeds dimension"] += b > k

        old_socle_image = self.quotient(socle, larger)
        for axis in range(3):
            transferred = self.connections(socle, axis, new_radical)
            check(transferred == self.connections(old_socle_image, axis, new_radical),
                  "transfer of each connection")
            check(len(transferred) >= len(self.connections(socle, axis, radical))-b,
                  "transfer rank loss")
        if len(self.connections(space, 2, radical)) != k:
            return larger

        stats["admissible deletions"] += 1
        source = self.normal_basis(smaller)
        lifted_socle = self.curve(source, larger, 1, ((), ()))
        t_lifts = self.quotient((self.var(row, 2) for row in lifted_socle), smaller)
        check(len(t_lifts) == len(new_socle)-len(old_socle_image), "lift injection")
        check(not self.quotient(t_lifts, space), "lift lands in deleted subspace")
        x_space = self.connections(space, 2, radical)
        for height in range(1, len(coefficients[0])+1):
            before = tuple(entries[:height-1] for entries in coefficients)
            after = tuple(entries[:height] for entries in coefficients)
            old_curve = self.curve(source, smaller, height, before)
            lifted_curve = self.curve(source, larger, height, before)
            new_curve = self.curve(self.normal_basis(larger), larger, height, before)
            check(self.quotient(lifted_curve, larger) == new_curve, "curve preimage")
            new_ends = self.quotient((self.power(row, height-1) for row in new_curve), larger)
            lift_ends = self.quotient((self.power(row, height) for row in lifted_curve), smaller)
            check(len(lift_ends) == len(self.quotient(new_ends, old_socle_image)),
                  "transferred endpoint dimension")
            check(not self.quotient(lift_ends, space), "endpoints land in deleted subspace")
            stats["curve levels"] += 1
            stats["positive lift at height >= 2"] += height >= 2 and bool(lift_ends)
            t_rows = tuple(f.mod(self.var(row, 2), smaller) for row in lifted_curve)
            check(not self.quotient(t_rows, old_curve), "one t lowers a lifted curve")
            for axis in range(2):
                for prefix in (before[axis], after[axis]):
                    for row, t_row in zip(lifted_curve, t_rows):
                        z_row = f.mod(self.z(row, axis, prefix), smaller)
                        error = f.mod(self.z(t_row, axis, prefix), radical)
                        check(error == f.mod(self.var(z_row, 2), radical),
                              "curve commutation")
                        check(not any(f.mod(error, x_space)), "error lies in D_t(W)")
                        stats["nonzero curve errors"] += any(error)
            clean_lifts = self.annihilator(lifted_curve, smaller, (
                lambda row: self.z(row, 0, after[0]), lambda row: self.z(row, 1, after[1])))
            clean_ends = self.quotient((self.power(row, height) for row in clean_lifts), smaller)
            next_curve = self.curve(source, smaller, height+1, after)
            next_ends = self.quotient((self.power(row, height) for row in next_curve), smaller)
            intersection = f.kernel(tuple(f.mod(row, space) for row in next_ends), next_ends)
            check(clean_ends == intersection, "next endpoints intersect deleted subspace")
        return larger


def binary_ideals():
    truncation = Truncation(4)
    module = Module(Field(2), truncation)
    stats = Counter()
    fibers = Counter()
    layers = {0: {module.units}}
    for n, kernels in truncation.ideals():
        layers[n] = {tuple(tuple((row >> i) & 1 for i in range(module.width))
                           for row in kernel) for kernel in kernels}
    for n, kernels in layers.items():
        for kernel in kernels:
            stats["kernels"] += 1
            socle = module.socle(kernel)
            for k in range(1, len(socle)+1):
                for space in module.field.subspaces(socle, k):
                    larger = module.test_deletion(kernel, space, stats, ((0, 0), (0, 0)))
                    check(larger in layers[n-k], "target in exhaustive enumeration")
                    fibers[larger, k] += 1
    for n, kernels in layers.items():
        for larger in kernels:
            generators = len(larger)-len(module.radical(larger))
            for k in range(1, min(generators, truncation.limit-n)+1):
                check(fibers[larger, k] == gaussian(2, generators, k),
                      "exact reverse incidence", n, k, generators)
                stats["reverse fibers"] += 1
    return stats


def rank_two_examples(q):
    module = Module(Field(q), Truncation(4), rank=2)
    f = module.field
    stats = Counter()
    for slopes in ((1, 1), (1, 2 if q > 2 else 0)):
        generators = []
        for block, slope in enumerate(slopes):
            generators.extend((
                f.axpy(module.monomial(block, x=1), f.neg[slope], module.monomial(block, t=1)),
                f.axpy(module.monomial(block, y=1), f.neg[1], module.monomial(block, t=2)),
                module.monomial(block, t=3),
            ))
        smaller = module.generate(generators)
        check(module.colength(smaller) == 6, "two length-three curve branches")
        stats["kernels"] += 1
        socle = module.socle(smaller)
        for k in range(1, len(socle)+1):
            for space in f.subspaces(socle, k):
                for slope in sorted(set(slopes)):
                    module.test_deletion(smaller, space, stats, ((slope, 0), (0, 1)))

    # Enumerate all planes of selected codimensions above a cyclic curve.
    larger = module.generate((module.monomial(0), module.monomial(1, x=1),
                              module.monomial(1, y=1), module.monomial(1, t=2)))
    radical = module.radical(larger)
    generators = module.quotient(larger, radical)
    for s in (0, 1, len(generators)-1):
        count = 0
        successful_defects = Counter()
        for plane in f.subspaces(generators, len(generators)-s):
            smaller = f.rref((*plane, *radical))
            injective, defect = module.test_reconstruction(smaller, larger, plane, stats)
            if injective:
                successful_defects[defect] += 1
            count += 1
        check(count == gaussian(q, len(generators), s), "all reconstruction planes")
        b = len(radical)-len(module.radical(radical))
        degree_bound = len(module.socle(larger))+b
        for h in successful_defects:
            number = sum(count for defect, count in successful_defects.items() if defect <= h)
            check(number*q**degree_bound >= q**(s*(len(generators)-s)),
                  "finite witness count")
        stats["complete reconstruction strata"] += 1

    # A functional taking value one on each square and zero on mixed
    # products gives a nondegenerate pairing and preserves every cubic.
    # The functional supported on x^2 fails both tests.
    quadrics = tuple(module.monomial(1, x=x, y=y, t=2-x-y)
                     for x in range(3) for y in range(3-x))
    square_zero = module.generate((module.monomial(0), *quadrics))
    radical = module.radical(square_zero)
    generators = module.quotient(square_zero, radical)
    x_square = module.monomial(1, x=2)
    other_squares = (module.monomial(1, y=2), module.monomial(1, t=2))
    coordinate_plane = tuple(row for row in generators if row != x_square)
    graph_plane = f.rref(f.axpy(row, f.neg[1], x_square) if row in other_squares else row
                         for row in coordinate_plane)
    for plane, expected in ((graph_plane, (True, 0)), (coordinate_plane, (False, 1))):
        chosen = f.rref((*plane, *radical))
        check(module.test_reconstruction(chosen, square_zero, plane, stats) == expected,
              "square-zero quotient reconstruction")
    return stats


def main():
    binary = binary_ideals()
    examples = {q: rank_two_examples(q) for q in (2, 3, 4)}
    for stats in (binary, *examples.values()):
        for required in ("deletions", "admissible deletions", "curve levels",
                         "colon accepted", "colon rejected", "positive defect accepted"):
            check(stats[required], "missing coverage", required)
    for stats in examples.values():
        for required in ("dimension >= 2", "positive lift at height >= 2",
                         "nonzero curve errors", "zero defect accepted"):
            check(stats[required], "missing rank-two coverage", required)
    print("F2, rank 1, every ideal through colength 4:", dict(sorted(binary.items())))
    for q, stats in examples.items():
        print(f"F{q}, rank 2:", dict(sorted(stats.items())))


if __name__ == "__main__":
    main()
