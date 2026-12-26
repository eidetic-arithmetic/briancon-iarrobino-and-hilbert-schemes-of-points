#!/usr/bin/env python3
"""Finite tests of generic-line contact and lexicographic boundary extensions."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb
from random import Random

from common_power import add, monomials
from kernel_flags import Truncation
from pressure import Field, Module


def profile_checks():
    tests = 0
    for r, numerator in product(range(3, 8), range(1, 22)):
        c = Fraction(numerator, 20)
        d = lambda j: comb(j+r-1, r-1)
        n = lambda j: comb(j+r-1, r)
        maximum = None
        for j in range(int(1/c) + 1):
            low, high = j*c, min(1, (j+1)*c)
            slope = d(j) - 1 - 2*j
            x = min(high, max(low, (1-slope*c)/2))
            value = x*(1-x) - c*c*(n(j)-j*j + slope*(x/c-j))
            maximum = value if maximum is None else max(maximum, value)
            if x == low or x == high:
                assert x/c == int(x/c) or x == 1
            else:
                assert 1-2*x == slope*c
        onset = Fraction(1, 4 if r == 3 else 2)
        assert (maximum == Fraction(1, 4)) == (c >= onset)
        if r == 3 and c == Fraction(1, 5):
            assert maximum == Fraction(6, 25)
        tests += 1
    for b, j in product(range(1, 8), range(1, 6)):
        for v in range(b+1):
            types = (j,) * (b-v) + (j+1,) * v
            dimension = sum(sum(max(0, target-source) <= sum(term) for term in monomials(target))
                            for source, target in product(types, repeat=2))
            cost = b*b*comb(j+2, 3) + (comb(j+2, 2)-1)*b*v + v*v
            assert dimension == cost
            tests += 1
    print(f"Profile maxima and mixed-type endomorphism dimensions: {tests} exact comparisons")


def polynomial_product(field, left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            term = add(a, b)
            result[term] = field.add[result.get(term, 0)][field.mult[x][y]]
    return {term: value for term, value in result.items() if value}


def smith_lengths(field, entries):
    def order(form):
        return min(map(sum, form), default=float("inf"))

    first = min(map(order, entries))
    if len(entries) == 1:
        return (first,)
    if first == float("inf"):
        return first, first
    a, b, c, d = entries
    ad = polynomial_product(field, a, d)
    bc = polynomial_product(field, b, c)
    det = {term: field.add[ad.get(term, 0)][field.neg[bc.get(term, 0)]]
           for term in ad.keys() | bc.keys()}
    return first, order(term for term, value in det.items() if value) - first


def band_nullity(field, entries, k, depth, positions):
    b = 1 if len(entries) == 1 else 2
    terms = tuple(term for term in monomials(depth) if sum(term) >= k)
    index = {term: i for i, term in enumerate(terms)}
    width = b * len(terms)
    rows = []
    for source, term in product(range(b), terms):
        row = [0] * width
        for target in range(b):
            for shift, value in entries[b * target + source].items():
                exponent = index.get(add(term, shift))
                if exponent is not None:
                    row[target * len(terms) + exponent] = value
        rows.append(tuple(row))
    return positions * (width - len(field.rref(rows)))


def band_checks():
    rng = Random(4307)
    samples = strict_lower = strict_upper = 0
    x, y = (1, 0, 0), (0, 1, 0)
    for q in (2, 3, 4):
        field = Field(q)
        terms = monomials(3)
        cases = [({},), ({x: 1},), ({x: 1}, {y: 1}, {}, {}),
                 ({add(x, x): 1}, {add(x, y): 1}, {add(x, y): 1}, {add(y, y): 1})]
        for b, order in product((1, 2), range(3)):
            for _ in range(6):
                cases.append(tuple({term: value for term in terms if sum(term) >= order
                                    and (value := rng.randrange(q))} for _ in range(b*b)))
        for entries, positions, (k, depth) in product(cases, (1, 2), ((0, 3), (1, 3), (2, 4), (1, 4))):
            lengths = smith_lengths(field, entries)
            a = sum(min(d, depth - k) for d in lengths)
            low = positions * comb(k + 2, 2) * a
            high = positions * comb(depth + 1, 2) * a
            actual = band_nullity(field, entries, k, depth, positions)
            assert low <= actual <= high, (q, entries, k, depth, lengths, actual, low, high)
            strict_lower += low < actual
            strict_upper += actual < high
            samples += 1
    assert strict_lower and strict_upper
    print(f"Band nullities: {samples} cases, {strict_lower} strict lower and {strict_upper} strict upper bounds")


def tail_checks():
    field = Field(2)
    x, y = (1, 0, 0), (0, 1, 0)
    squares = ({add(x, x): 1}, {add(x, y): 1}, {add(x, y): 1}, {add(y, y): 1})
    quadrics = tuple(term for term in monomials(3) if sum(term) == 2)
    cubics = tuple(term for term in monomials(4) if sum(term) == 3)
    checked = 0
    for a, d in zip(quadrics, reversed(quadrics), strict=True):
        # The degree-five determinant vanishes precisely for the planted
        # bottom-right cubic Yd, even though both residual pivots vary.
        first = {add(x, a): 1}
        second = {add(y, a): 1}
        third = {add(x, d): 1}
        surviving = []
        for coefficients in product(field.values, repeat=len(cubics)):
            fourth = {term: bit for term, bit in zip(cubics, coefficients, strict=True) if bit}
            entries = tuple(sq | higher for sq, higher in zip(squares, (first, second, third, fourth), strict=True))
            lengths = smith_lengths(field, entries)
            assert sum(min(i, 3) for i in lengths) == 5
            if sum(min(i, 4) for i in lengths) == 6:
                surviving.append(fourth)
            checked += 1
        assert surviving == [{add(y, d): 1}]
    print(f"Residual Smith block: {checked} cubic completions, one surviving coefficient in each of six fibers")


def boundary_case(q, l, initial, types, rng):
    field = Field(q)
    ambient = Module(field, Truncation(l + max(types)), rank=1)
    degree = {term: sum(term[1:]) for term in ambient.terms}
    layer = sorted((term for term in ambient.terms if degree[term] == l), reverse=True)
    plane = set(layer[:initial])
    upper_indices = tuple(i for i, term in enumerate(ambient.terms) if degree[term] > l or term in plane)
    upper = tuple(ambient.units[i] for i in upper_indices)
    indices = {i: j for j, i in enumerate(upper_indices)}
    actions = tuple(tuple(indices.get(axis[i]) for i in upper_indices) for axis in ambient.moves)
    cut_pivots = [set()]
    current = upper
    for _ in range(max(types)):
        current = ambient.multiply(current)
        cut_pivots.append({field.pivot(row) for row in current})
    # Check the two explicit summands in the m-adic layers of J.
    for s in range(len(cut_pivots) - 1):
        old = set(upper_indices) if s == 0 else cut_pivots[s]
        layer_indices = old - cut_pivots[s + 1]
        shadow = tuple(ambient.terms[i] for i in old if degree[ambient.terms[i]] == l+s)
        next_shadow = cut_pivots[s+1]
        assert len(layer_indices) == len(shadow) + sum(
            degree[term] == l+s+1 and i not in next_shadow for i, term in enumerate(ambient.terms))
        for term in shadow:
            if term[-1] >= s:
                assert (*term[:-1], term[-1] - s) in plane

    allowed = tuple(tuple(j for j, i in enumerate(upper_indices) if i not in cut_pivots[d]) for d in types)
    if types == (1,):
        lists = ((coefficients,) for coefficients in product(field.values, repeat=len(allowed[0])))
    else:
        lists = (tuple(tuple(rng.randrange(q) for _ in support) for support in allowed) for _ in range(36))
    expected = sum(comb(d + 2, 3) for d in types)
    stats = Counter()
    fibers = Counter()
    upper_socle = ambient.socle(upper)

    def contraction(row, axis):
        return tuple(row[target] if target is not None else 0 for target in axis)

    def check_mixed_fiber(first, second, record):
        radical = tuple(contraction(second, axis) for axis in actions)
        orbit = set()
        for alpha, beta, scalar in product(product((0, 1), repeat=3), product((0, 1), repeat=3), (0, 1)):
            a = field.axpy(first, 1, field.span_vector(alpha, radical, len(upper)))
            b = field.axpy(second, 1, field.span_vector(beta, radical, len(upper)))
            b = field.axpy(b, scalar, first)
            assert field.rref((a, b, *(contraction(b, axis) for axis in actions))) == record
            orbit.add((a, b))
        # Here End(k ⊕ R/m²) has dimension nine. Invertibility on
        # its two one-dimensional diagonal top blocks leaves 2⁷ maps.
        assert len(orbit) == 128

    # These are the matrices of the necessary socle tests, independent of the lists.
    socle_products = []
    for d in types:
        products = []
        for row in upper_socle:
            translations = (row,)
            for _ in range(d):
                translations = tuple(ambient.var(value, axis) for value in translations for axis in range(3))
            products.append(tuple(tuple(value[index] for index in upper_indices) for value in translations))
        socle_products.append(tuple(products))

    for values in lists:
        functionals = []
        translated = []
        for coefficients, support, d in zip(values, allowed, types, strict=True):
            vector = [0] * len(upper)
            for i, coefficient in zip(support, coefficients, strict=True):
                vector[i] = coefficient
            functional = tuple(vector)
            functionals.append(functional)
            layer = (functional,)
            for _ in range(d):
                translated.extend(layer)
                layer = tuple(contraction(row, axis) for row in layer for axis in actions)
            assert not any(any(row) for row in layer)
        record = field.rref(translated)
        stats["lists"] += 1
        if len(record) != expected:
            continue
        stats["injections"] += 1
        fibers[record] += 1
        ideal = field.kernel(tuple(zip(*record, strict=True)), upper)
        assert len(upper) - len(ideal) == expected
        actual_socle = ambient.socle(ideal)
        outside = ambient.quotient(actual_socle, upper)
        assert len(actual_socle) - len(outside) == len(types)

        def evaluation(form, value):
            result = 0
            for x, y in zip(form, value, strict=True):
                result = field.add[result][field.mult[x][y]]
            return result

        columns = tuple(tuple(evaluation(form, value) for form, tests in zip(functionals, socle_products, strict=True)
                              for value in tests[i]) for i in range(len(upper_socle)))
        allowed_socle = field.kernel(columns, upper_socle)
        assert all(not any(field.mod(row, allowed_socle)) for row in outside)
        stats["exact socles"] += len(actual_socle) == len(types)
        stats["necessary tests exclude all extras"] += not allowed_socle
        if q == 2 and types == (1, 2) and len(actual_socle) == 2 and not stats["mixed fibers"]:
            check_mixed_fiber(*functionals, record)
            stats["mixed fibers"] += 1
    if types == (1,):
        assert set(fibers.values()) == {q - 1}
    stats["kernels"] += len(fibers)
    return stats


def boundary_checks():
    rng = Random(5170)
    for q in (2, 3):
        stats = Counter()
        for initial, types in product((4, 6), ((1,), (1, 2))):
            stats.update(boundary_case(q, 2, initial, types, rng))
        assert stats["exact socles"] and stats["necessary tests exclude all extras"]
        print(f"F{q} lexicographic extensions: {dict(stats)}")


if __name__ == "__main__":
    profile_checks()
    band_checks()
    tail_checks()
    boundary_checks()
