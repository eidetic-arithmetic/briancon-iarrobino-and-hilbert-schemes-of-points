#!/usr/bin/env python3
"""Exact tests of Newton-region lattice counts and the local multiplicity bound."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, prod

from common_power import add, rank
from contact import polynomial_product
from pressure import Field


def rising(value, dimension):
    return prod((value+i) for i in range(dimension))/factorial(dimension)


def derivative(value, dimension):
    return sum(prod(value+i for i in range(dimension) if i != omit) for omit in range(dimension))/factorial(dimension)


def scalar_checks():
    checks = Counter()
    for m in range(1, 9):
        for step in range(1, 121):
            s = Fraction(step, 12)
            for z in (Fraction(1), Fraction(13, 12), Fraction(5, 4), Fraction(3, 2), Fraction(2)):
                p = z**m
                left = rising(s*z, m) + rising(max(Fraction(0), s-p), m+1)
                assert left >= rising(s, m+1)
                if z == 1 and s >= 1:
                    assert left == rising(s, m+1)
                if p < s:
                    assert s*z*derivative(s*z, m)/m >= derivative(s*z-1, m+1)
                    assert derivative(s*z-1, m+1) >= p*derivative(s-p, m+1)
                    checks["derivative cases"] += 1
                checks["scalar inequalities"] += 1
    print(f"Scalar induction: {dict(checks)}")


def integer_root_floor(value, dimension):
    low, high = 0, 1
    while high**dimension <= value:
        high *= 2
    while high - low > 1:
        middle = (high + low)//2
        if middle**dimension <= value:
            low = middle
        else:
            high = middle
    return low


def radius_upper(normalized_volume, dimension):
    numerator, denominator = normalized_volume.as_integer_ratio()
    a, b = integer_root_floor(numerator, dimension), integer_root_floor(denominator, dimension)
    if a**dimension == numerator and b**dimension == denominator:
        return Fraction(a, b)
    # The rational upper endpoint gives a certified comparison even
    # when the Newton radius itself is irrational.
    scale = 2**40
    return Fraction(integer_root_floor(scale**dimension*numerator//denominator, dimension)+1, scale)


def compare_lattice_count(size, normalized_volume, dimension):
    upper = radius_upper(normalized_volume, dimension)
    assert size >= rising(upper, dimension), (size, normalized_volume, dimension)
    return upper**dimension == normalized_volume and size == rising(upper, dimension)


def volume(equations):
    dimension = len(equations[0][0])
    if len(equations) == 1:
        coefficients, rhs = equations[0]
        return max(rhs, 0)**dimension/prod(coefficients)/factorial(dimension)
    if dimension == 1:
        return max(Fraction(0), *(rhs/a for (a,), rhs in equations))
    if dimension == 3:
        assert all(a == b for (a, b, _), _ in equations)
    # In dimension three our two horizontal coefficients agree, so a
    # cross-section perpendicular to z is a triangle of side width(z).
    lines = ((Fraction(0), Fraction(0)), *((rhs/row[0], -row[-1]/row[0]) for row, rhs in equations))
    knots = {Fraction(0)}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d and (cross := (c-a)/(b-d)) > 0:
            knots.add(cross)
    total = Fraction(0)
    points = sorted(knots)
    for low, high in zip(points, points[1:]):
        a, b = max(lines, key=lambda line: line[0]+(low+high)*line[1]/2)
        left, right = a+b*low, a+b*high
        if dimension == 2:
            total += (high-low)*(left+right)/2
        else:
            assert dimension == 3
            total += (high-low)*(left*left+left*right+right*right)/6
    return total


def face(equations, axis):
    return tuple((row[:axis]+row[axis+1:], rhs) for row, rhs in equations)


def erosion(equations, axis):
    return tuple((row, rhs-row[axis]) for row, rhs in equations)


def ceil(s):
    return -(-s.numerator//s.denominator)


def missing(equations):
    limits = tuple(max(0, *(ceil(rhs/a) for a, (_, rhs) in zip(column, equations, strict=True)))
                   for column in zip(*(row for row, _ in equations), strict=True))
    return sum(any(sum(a*x for a, x in zip(row, point, strict=True)) < rhs for row, rhs in equations)
               for point in product(*(range(limit) for limit in limits)))


@lru_cache(maxsize=None)
def stirling_row(dimension):
    if dimension == 0:
        return (1,)
    previous = stirling_row(dimension-1)
    return tuple(a+(dimension-1)*b for a, b in zip((0, *previous), (*previous, 0), strict=True))


def minimum_order(equations):
    # With at most two inequalities, a minimizing vertex has at most
    # two positive coordinates. First test all vertices on axes.
    dimension = len(equations[0][0])
    order = min(max(rhs/row[i] for row, rhs in equations) for i in range(dimension))
    if len(equations) == 2:
        (a, rhs), (b, other_rhs) = equations
        for i, j in combinations(range(dimension), 2):
            determinant = a[i]*b[j]-a[j]*b[i]
            if determinant:
                x = (rhs*b[j]-a[j]*other_rhs)/determinant
                y = (a[i]*other_rhs-rhs*b[i])/determinant
                if x >= 0 and y >= 0:
                    order = min(order, x+y)
    return order


def check_fractional(equations, full, areas, count, checks):
    dimension = len(areas)
    coordinates = range(dimension)
    stirling = stirling_row(dimension)
    marked_moments = [Fraction(0)] * dimension
    full_moment = Fraction(0)
    for j in range(1, dimension+1):
        face_volumes = {
            subset: factorial(j)*volume(tuple((tuple(row[i] for i in subset), rhs) for row, rhs in equations))
            for subset in combinations(coordinates, j)
        }
        covering_degree = comb(dimension-1, j-1)
        baseline = full**covering_degree
        assert prod(face_volumes.values()) >= baseline
        full_moment += stirling[j]*sum(face_volumes.values())/len(face_volumes)
        checks["uniform covers"] += 1
        for i in coordinates:
            pinned = tuple(value for subset, value in face_volumes.items() if i in subset)
            assert prod(pinned)**(dimension-1) * areas[i]**((dimension-j)*covering_degree) >= baseline**(dimension-1)
            marked_moments[i] += stirling[j]*sum(pinned)/len(pinned)
            checks["marked covers"] += 1
    normalized_count = factorial(dimension)*count
    assert normalized_count >= full_moment
    assert all(normalized_count >= bound for bound in marked_moments)
    checks["marked Stirling bounds"] += dimension

    l = minimum_order(equations)
    largest_area = max(areas)
    assert largest_area*l >= full
    upper = radius_upper(full, dimension)
    assert upper >= l
    constant = Fraction(comb(dimension, 2), (dimension-1)**2 if dimension > 2 else 1)
    lower_bound = (1+constant/l)*full + (stirling[dimension-1]-constant)*upper**(dimension-1)
    lower_bound += sum(stirling[j]*upper**j for j in range(1, dimension-1))
    assert normalized_count >= lower_bound, (equations, count, full, l)
    checks["strict facets" if min(areas)**dimension > full**(dimension-1) else "marked minimum facets"] += 1


def check_region(equations, fractional_checks):
    equations = tuple((tuple(map(Fraction, row)), Fraction(rhs)) for row, rhs in equations)
    dimension = len(equations[0][0])
    full = factorial(dimension)*volume(equations)
    areas = tuple(factorial(dimension-1)*volume(face(equations, i)) for i in range(dimension))
    assert prod(areas) >= full**(dimension-1)
    strongest = max(range(dimension), key=lambda i: areas[i])
    shifted = erosion(equations, strongest)
    assert factorial(dimension)*volume(shifted) >= full * max(0, 1-areas[strongest]/full)**dimension
    count = missing(equations)
    assert count == missing(face(equations, strongest)) + missing(shifted)
    check_fractional(equations, full, areas, count, fractional_checks)
    return compare_lattice_count(count, full, dimension)


def region_checks():
    checks = Counter()
    fractional_checks = Counter()
    for dimension in range(2, 6):
        for row in product(range(1, 4), repeat=dimension):
            for rhs in (1, 2, 4, 6):
                checks["single halfspaces"] += 1
                checks["exact equality"] += check_region(((row, rhs),), fractional_checks)
    for dimension in (2, 3):
        specs = tuple(product((1, 2, 3), (1, 2), (2, 4, 5)))
        for (a, b, c), (e, f, g) in combinations(specs, 2):
            rows = (((a, b), c), ((e, f), g)) if dimension == 2 else (((a, a, b), c), ((e, e, f), g))
            checks["intersections of two halfspaces"] += 1
            checks["exact equality"] += check_region(rows, fractional_checks)
    print(f"Newton volumes, lattice counts, and erosion: {dict(checks)}")
    print(f"Fractional covers, marked Stirling bounds, and stability: {dict(fractional_checks)}")


def associativity_checks():
    checks = 0
    for dimension in (2, 3):
        for x0, y0, box in product(range(1, 4), range(1, 4), product(range(1, 6), repeat=dimension+1)):
            a, b, *tail = box
            # The coordinate components of (x^x0 y^y0) have generic
            # lengths x0, y0. The box specifies an ideal of axis powers.
            count = sum(point[0] < x0 or point[1] < y0 for point in product(*(range(i) for i in box)))
            assert count == prod(box)-max(a-x0, 0)*max(b-y0, 0)*prod(tail)
            component_multiplicities = (b*prod(tail), a*prod(tail))
            normalized = Fraction(x0*component_multiplicities[0]+y0*component_multiplicities[1], x0+y0)
            assert normalized <= max(component_multiplicities) <= count
            compare_lattice_count(count, normalized, dimension)
            checks += 1
    print(f"Coordinate-component multiplicity with generic lengths: {checks} cases")


def plane_monomials(cutoff):
    return tuple((x, d-x) for d in range(cutoff) for x in range(d+1))


def nonmonomial_checks():
    initial_polygon = (((Fraction(1), Fraction(1)), Fraction(2)),
                       ((Fraction(3), Fraction(1)), Fraction(4)))
    assert missing(initial_polygon) == 5 and 2*volume(initial_polygon) == 6
    for q in (2, 3):
        field = Field(q)
        f, g = {(2, 0): 1, (0, 3): 1}, {(1, 1): 1}
        powers = ({(0, 0): 1},)
        for p in (1, 2, 3):
            powers = tuple(polynomial_product(field, h, f) for h in powers) + (
                polynomial_product(field, powers[-1], g),)
            terms = plane_monomials(4*p)
            index = {term: i for i, term in enumerate(terms)}
            rows = []
            for h, shift in product(powers, terms):
                row = [0] * len(terms)
                for term, value in h.items():
                    column = index.get(add(term, shift))
                    if column is not None:
                        row[column] = value
                if any(row):
                    rows.append(tuple(row))
            assert len(terms) - rank(rows, q) == 5*comb(p+1, 2)
    print("Nonmonomial parameter ideal (x²+y³,xy): powers 1–3 over F2/F3, e(I)=5; initial multiplicity 6")


if __name__ == "__main__":
    scalar_checks()
    region_checks()
    associativity_checks()
    nonmonomial_checks()
