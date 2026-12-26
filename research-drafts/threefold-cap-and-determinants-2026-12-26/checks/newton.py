#!/usr/bin/env python3
"""Exact scalar certificates and three-dimensional Newton erosion checks."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def polynomial(values):
    """Coefficients from consecutive integer values via forward differences."""
    values = tuple(map(Fraction, values))
    coefficients = [Fraction(0)] * len(values)
    binomial = (Fraction(1),)
    for k in range(len(values)):
        for i, coefficient in enumerate(binomial):
            coefficients[i] += values[0] * coefficient
        values = tuple(y-x for x, y in zip(values, values[1:]))
        binomial = tuple((a-k*b)/(k+1) for a, b in zip((0, *binomial), (*binomial, 0), strict=True))
    return tuple(coefficients)


def certificate_difference(number, j, d, x):
    s = j+d
    w = int(j >= 4)
    a = Fraction(j, 2) + 1 + (j-1)*d + d*d/2
    jt = a - Fraction(1, 2) - w
    phi = d*(1-d)
    if number == 10:
        b = (1+x)*(a-d)
        k = (1+x)*jt - (s-1)*x
        return (j+1)*(4*(k-s*d)*(b-s*s/(2*(j+1))) - j*s*phi)
    b = (1+x)*(a-d)-x
    k = (1+x)*jt-s*x
    return 4*(4*(k-s*d)*(b-s/4) - Fraction(3, 2)*(j*s-2*w)*phi)


def coefficients_in_z(number, j, x):
    return polynomial(tuple((1+z)**4*certificate_difference(number, j, Fraction(z, 1+z), x)
                            for z in range(5)))


def certificate_checks():
    endpoints = ((10, 0), (10, 1), (14, 0), (14, Fraction(-1, 2)))
    expected_low = (
        ((24, 56, 36, 6, 0), (44, 126, 135, 72, 16)),
        ((80, 252, 310, 180, 42), (124, 500, 808, 624, 192)),
        ((36, 90, 70, 20, 0), (56, 166, 188, 106, 24)),
        ((28, 65, 38, 4, 0), (40, 92, 64, 21, 6)),
    )
    expected_high = (
        ((42, 23, 3, 0), (96, 78, 17, 1), (70, 123, 42, 4), (20, 99, 44, 5), (0, 30, 16, 2)),
        ((0, 0, 0, 0), (8, 60, 17, 1), (148, 343, 123, 12), (310, 537, 200, 21), (170, 254, 94, 10)),
        ((48, 22, 2, 0), (118, 74, 10, 0), (94, 118, 24, 0), (28, 100, 26, 0), (0, 34, 10, 0)),
        ((44, 12, 0, 0), (93, 23, 0, 0), (50, 20, 2, 0), (4, 17, 4, 0), (0, 8, 2, 0)),
    )
    test_count = 0
    for (number, x), low, high in zip(endpoints, expected_low, expected_high, strict=True):
        assert tuple(coefficients_in_z(number, j, x) for j in (2, 3)) == low
        observed = tuple(polynomial(values) for values in zip(*(coefficients_in_z(number, j, x)
                                                               for j in range(4, 8)), strict=True))
        assert observed == high
        assert all(value >= 0 for row in (*low, *high) for value in row)
        test_count += sum(map(len, (*low, *high)))
    print(f"Polynomial certificates for both signs: {test_count} exact coefficients")


def ordinary(s):
    if s <= 0:
        return Fraction(0)
    j = s.numerator // s.denominator
    return s*s + comb(j, 3) + comb(j, 2)*(s-j)


def smith(s):
    j = s.numerator // s.denominator
    return j + (s-j)**2


def marked(s):
    return ordinary(s) - smith(max(Fraction(0), s))/2


def recurrence_checks():
    cases = Counter()
    sizes = (Fraction(2), *(j + Fraction(d, 5) for j in range(2, 13) for d in range(1, 6)),
             Fraction(49, 2), Fraction(100))
    roots = tuple(Fraction(i, 20) for i in range(12, 35)) + (Fraction(2), Fraction(3), Fraction(6))
    for s, pr, qr in product(sizes, roots, roots):
        p, q = pr*pr, qr*qr
        if not (p >= 1 and p >= q and p*q*q >= 1):
            continue
        h = p+q-2
        t = max(Fraction(0), s-p-q)
        if s == 2:
            continue
        j = (s.numerator + s.denominator - 1)//s.denominator - 1
        d = s-j
        phi = d*(1-d)
        u, v = p-1, q-1
        derivative_defect = Fraction(j, 2)+1+(j-1)*d+d*d/2
        power = int(s > 4)
        delta = smith(s*pr) - smith(s)
        assert 0 <= delta <= min(s*s*u/(j+1), s*d*u+j*s*u*u/4, s*u/2+phi)
        penalty = max(Fraction(0), p + 1/(p*q)-2)
        if v < 0:
            assert p+1/(p*q)-2+v == (h*h+(1-h)*u*abs(v))/(p*q)
        for kind, charge in (("unmarked", 0), ("first mark", delta/2-penalty),
                             ("other mark", (smith(s*qr)-smith(s))/2)):
            exposed = s*s*(p+q)/2
            option0 = ordinary(t)
            option1 = (s-(p+q)/2)/q - smith(s*pr)/2 + marked(t)-power*h
            a0 = h*(derivative_defect-d)-phi-charge
            a1 = h*(derivative_defect-Fraction(1, 2)-power) - (s-1-h/2)*v/q-delta/2-charge
            assert a0 <= exposed+option0-ordinary(s)-charge
            assert a1 <= exposed+option1-ordinary(s)-charge
            assert max(a0, a1) >= 0
            if kind == "unmarked" and p > 1:
                assert max(a0, a1) > 0
            assert exposed + max(option0, option1) >= ordinary(s) + charge, (s, p, q, kind)
            cases[kind] += 1
            cases["first alternative sufficient"] += exposed + option0 >= ordinary(s) + charge
            cases["second alternative needed"] += exposed + option0 < ordinary(s) + charge
    assert cases["second alternative needed"] and cases["first alternative sufficient"]
    print(f"Three-dimensional scalar recurrence: {dict(cases)}")


def sections(equations, t, other):
    """Volume and two areas for a pair of upper halfspaces symmetric in x,y."""
    lines = tuple(((c - (a+b if other else 2*a)*t)/a, -b/a) for a, b, c in equations)
    lines = ((Fraction(0), Fraction(0)), *lines)
    knots = {Fraction(0)}
    for (a, b), (c, d) in combinations(lines, 2):
        if b != d and (cross := (c-a)/(b-d)) > 0:
            knots.add(cross)
    points = sorted(knots)
    volume = area = Fraction(0)
    for low, high in zip(points, points[1:]):
        mid = (low+high)/2
        a, b = max(lines, key=lambda line: line[0]+mid*line[1])
        left, right = a+b*low, a+b*high
        area += (high-low)*(left+right)/2
        volume += (high-low)*(left*left+left*right+right*right)/6
    zero_area = max(a for a, _ in lines)**2/2
    return volume, area, zero_area if other else area


def erosion_checks():
    checks = changes = 0
    for first, second, other in product(product(range(1, 4), repeat=3), product(range(1, 4), repeat=3), (False, True)):
        equations = tuple(tuple(map(Fraction, triple)) for triple in (first, second))
        previous = None
        for step in range(9):
            volume, projection1, projection2 = sections(equations, Fraction(step, 12), other)
            if not volume:
                break
            # The cube of the sum of the two normalized areas. Comparing
            # cubes avoids taking a real cube root of the volume radius.
            weights_cubed = (2*(projection1+projection2))**3/(6*volume)**2
            if previous is not None:
                assert weights_cubed <= previous, (first, second, other, step)
                changes += weights_cubed < previous
                checks += 1
            previous = weights_cubed
    assert changes
    print(f"Two-halfspace erosion: {checks} exact comparisons, {changes} strict decreases")


if __name__ == "__main__":
    certificate_checks()
    recurrence_checks()
    erosion_checks()
