#!/usr/bin/env python3
"""Finite checks for interval recovery and the lower bound in fixed-fields.tex."""

from collections import Counter
from functools import cache, reduce as fold
from itertools import product
from math import comb
from operator import xor

from kernel_flags import Truncation, linear_span, pivot, positions, reduce, rref
from pressure import Field, gaussian


def binary_apply(vector, action):
    return fold(xor, (action[i] for i in positions(vector)), 0)


def binary_radical(rows, actions):
    return rref(binary_apply(row, action) for row in rows for action in actions)


def binary_socle(rows, actions, modulus=()):
    return tuple(row for row in linear_span(rows)
                 if all(not reduce(modulus, binary_apply(row, action)) for action in actions))


def binary_dual(actions, width):
    return tuple(tuple(sum(1 << i for i, column in enumerate(action) if column & (1 << j))
                       for j in range(width)) for action in actions)


def compact_quotient(ambient, ideal):
    standard = ambient.quotient_basis(ideal, len(ambient.units))
    actions = []
    for action in ambient.moves:
        images = (reduce(ideal, ambient.multiply(row, action)) for row in standard)
        actions.append(tuple(sum(1 << i for i, row in enumerate(standard) if row & value)
                             for value in images))
    return standard, tuple(actions)


def compact_action(actions, space):
    pivots = tuple(map(pivot, space))
    return tuple(tuple(sum(1 << i for i, bit in enumerate(pivots) if bit & image)
                       for image in (binary_apply(row, action) for row in space)) for action in actions)


@cache
def binary_subspaces(n):
    field = Field(2)
    basis = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    return tuple(tuple(sum(value << i for i, value in enumerate(row)) for row in space)
                 for dimension in range(n + 1) for space in field.subspaces(basis, dimension))


def supplementary_annihilator(actions, tail):
    """Lift a top basis of tail* and take the annihilator of its R-span."""
    width = len(actions[0])
    dual_actions = binary_dual(actions, width)
    tail_dual_actions = binary_dual(compact_action(actions, tail), len(tail))
    tail_units = tuple(1 << i for i in range(len(tail)))
    dual_radical = binary_radical(tail_units, tail_dual_actions)
    pivots = sum(map(pivot, dual_radical))
    generators = tuple(pivot(row) for i, row in enumerate(tail) if not (pivots & (1 << i)))
    dual_space = generators
    while True:
        enlarged = rref((*dual_space, *binary_radical(dual_space, dual_actions)))
        if enlarged == dual_space:
            break
        dual_space = enlarged
    annihilator = rref(row for row in range(1 << width)
                       if all((row & form).bit_count() % 2 == 0 for form in dual_space))
    assert len(annihilator) + len(dual_space) == width
    assert all(not reduce(annihilator, row) for row in binary_radical(annihilator, actions))
    return generators, annihilator


def check_interval(ambient, ideal, lower, standard, actions, upper_space, stats, records):
    upper = rref((*ideal, *(ambient.multiply(row, standard) for row in upper_space)))
    width = len(upper) - len(lower)
    tail = upper_space
    translates = tuple(ambient.multiply(row, standard) for row in upper_space)
    for h in range(1, 4):
        tail = binary_radical(tail, actions)
        translates = binary_radical(translates, ambient.moves)
        cut_lower = rref((*lower, *translates))
        cut_ideal = rref((*ideal, *cut_lower))
        assert all(not reduce(upper, row) for row in cut_lower)
        assert cut_ideal == rref((*ideal, *(ambient.multiply(row, standard) for row in tail)))
        assert len(cut_ideal) - len(ideal) == len(tail)
        socle = len(binary_socle(tail, actions)).bit_length() - 1
        assert (h + 3) * socle <= 3 * len(upper_space) <= 3 * width

        generators, annihilator = supplementary_annihilator(actions, tail)
        assert len(generators) == socle
        assert all(reduce(annihilator, row) for row in linear_span(tail)[1:])
        quotient_socle_preimage = binary_socle(tuple(1 << i for i in range(len(standard))),
                                              actions, annihilator)
        assert len(quotient_socle_preimage) <= 1 << (socle + len(annihilator))
        auxiliary = rref((*ideal, *(ambient.multiply(row, standard) for row in annihilator)))
        # The two kernels' sum and dimensions give the dimension of their intersection.
        assert len(cut_ideal) + len(auxiliary) - len(rref((*cut_ideal, *auxiliary))) == len(ideal)
        key = cut_ideal, auxiliary
        assert key not in records or records[key] == ideal
        records[key] = ideal
        stats["cuts"] += 1
        stats["nonzero tails"] += bool(tail)
        stats["nonzero tails at height at least two"] += h >= 2 and bool(tail)
        stats["proper nonzero auxiliary quotients"] += 0 < len(annihilator) < len(standard)


def interval_checks():
    ambient = Truncation(5)
    stats = Counter()
    records = {}
    fibers = {}
    counts = []
    for n, ideals in ambient.ideals():
        counts.append(len(ideals))
        for ideal in ideals:
            standard, actions = compact_quotient(ambient, ideal)
            lower = binary_radical(ideal, ambient.moves)
            for upper_space in binary_subspaces(n):
                if any(reduce(upper_space, row) for row in binary_radical(upper_space, actions)):
                    continue
                stats["intervals"] += 1
                check_interval(ambient, ideal, lower, standard, actions, upper_space, stats, records)
    for (cut_ideal, _), ideal in records.items():
        fibers.setdefault(cut_ideal, set()).add(ideal)
    stats["cut kernels with multiple originals"] = sum(len(originals) > 1 for originals in fibers.values())
    assert stats["nonzero tails at height at least two"]
    assert stats["proper nonzero auxiliary quotients"]
    assert stats["cut kernels with multiple originals"]
    print(f"F2 ideals by colength 1–5: {counts}")
    print(f"Interval recovery: {dict(stats)}, {len(records)} distinct ordered kernel records")


def lower_ambient(degree, rank, tail):
    terms = tuple((block, x, y, total - x - y) for total in range(degree + 1)
                  for block in range(rank) for x in range(total + 1) for y in range(total - x + 1))
    terms += tuple((0, 0, 0, total) for total in range(degree + 1, degree + 1 + tail))
    index = {term: i for i, term in enumerate(terms)}
    axes = tuple(tuple(index.get((block, x + int(axis == 0), y + int(axis == 1), t + int(axis == 2)))
                       for block, x, y, t in terms) for axis in range(3))
    units = tuple(tuple(int(i == j) for j in range(len(terms))) for i in range(len(terms)))
    hyperplane = tuple(unit for (block, x, y, t), unit in zip(terms, units, strict=True)
                       if x + y + t == degree and (block, x, y) != (0, 0, 0))
    previous = tuple(unit for (_, x, y, t), unit in zip(terms, units, strict=True)
                     if x + y + t == degree - 1)
    return terms, axes, units, hyperplane, previous


def translate(vector, axis):
    output = [0] * len(vector)
    for value, target in zip(vector, axis, strict=True):
        if target is not None:
            output[target] = value
    return tuple(output)


def lower_checks():
    stats = Counter()
    for q, (degree, rank), extra in product((2, 3, 4), ((2, 1), (1, 2)), (0, 2)):
        field = Field(q)
        c = rank * comb(degree + 2, 2)
        q_count = (q + 1) if rank == 1 else 1
        for socle in (2, 3, 4):
            tail = c - socle + extra
            terms, axes, units, hyperplane, previous = lower_ambient(degree, rank, tail)
            dimension = c - socle
            n = rank * comb(degree + 2, 3) + socle + tail
            assert rank * comb(degree + 3, 3) <= n < rank * comb(degree + 4, 3)
            assert c == len(hyperplane) + 1
            exceptional = 0
            count = 0
            for plane in field.subspaces(hyperplane, dimension):
                assert all(not any(translate(row, axis)) for row in plane for axis in axes)
                pivots = {field.pivot(row) for row in plane}
                normal = tuple(unit for i, unit in enumerate(units) if i not in pivots)
                columns = tuple(sum((field.mod(translate(vector, axis), plane) for axis in axes), ())
                                for vector in normal)
                actual_socle = len(normal) - len(field.rref(columns))
                previous_columns = tuple(sum((field.mod(translate(vector, axis), plane) for axis in axes), ())
                                         for vector in previous)
                excess = len(previous) - len(field.rref(previous_columns))
                assert actual_socle == socle + excess and excess in (0, 1)
                radical = field.rref((*plane, *(translate(unit, axis) for axis in axes for unit in units)))
                assert len(terms) - len(radical) == rank
                assert len(normal) == n
                exceptional += bool(excess)
                count += 1
            # Each admissible degree-(j−1) line has a 3-plane of multiples.
            # For j=2, e=1 two distinct such 3-planes span a 5-plane,
            # too large to lie in any relation plane used here.
            assert exceptional == q_count * gaussian(q, len(hyperplane) - 3, dimension - 3)
            assert count == gaussian(q, len(hyperplane), dimension)
            stats[q, "planes"] += count
            stats[q, "exceptional"] += exceptional
    for q in (2, 3, 4):
        print(f"F{q} lower construction: {stats[q, 'planes']} planes, "
              f"{stats[q, 'exceptional']} exceptional degree-(j−1) socle contributions")


def main():
    interval_checks()
    lower_checks()


if __name__ == "__main__":
    main()
