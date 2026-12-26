#!/usr/bin/env python3
"""Exact finite checks for the two- and three-layer lower bounds.

Run from the repository root with
    tools/lean/leancap/leancap.sh --run python3 -B \
        research/local-algebras/checks/layers.py
Only the standard library is used. Incidences are enumerated independently
as reduced row spaces over F2 and F3.
"""

from fractions import Fraction
from functools import cache
from itertools import combinations, product


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def center(e, x):
    return e * (x**3 - x) // 6


def boundary24(e, x):
    return e * (4*x**3 + 6*x*x - 4*x - 3)


def phase(e, n):
    x = 2
    while boundary24(e, x) < 24*n:
        x += 1
    return x


def exponent16(e, n, x):
    return 8*e*x*n + (e*e*(4*x*x - x**4)) // 3


def capacity(e, n, x, down=False):
    d = n - center(e, x)
    h4 = e*x*x
    D = e*x*(x-1)//2
    D_next = e*x*(x+1)//2
    upper = min(2*D+d, 2*D_next-d, max(D_next+d, D-d)//2)
    upper -= (upper-d) % 2
    if abs(d) > upper:
        return None
    s = h4//4 - (h4//4-d) % 2
    if not down:
        s = min(upper, max(abs(d), s))
        if s+2 <= upper and abs(4*(s+2)-h4) < abs(4*s-h4):
            s += 2
    check(abs(d) <= s <= upper, "capacity", e, n, x, s)
    u, v = (s-d)//2, (s+d)//2
    check(0 <= u <= D and 0 <= v <= D_next and
          (D_next >= 3*u+v or D >= u+3*v), "direction", e, n, x, u, v)
    f = u*(D-u) + v*(D_next-v-2*u)
    check(16*f == h4*h4+8*e*x*d-(4*s-h4)**2, "complete square", e, n, x)
    return f


def strict(e, n, count_exponent):
    return (16*count_exponent)**3 > e*e*(6*n)**4


def numerical_checks():
    tests = 0
    for e in (1, 2, 3, 4, 5, 6, 10**4+1, 10**12+3):
        for x in range(2, 41):
            lo = max(1, boundary24(e, x-1)//24+1 if x > 2 else 1)
            hi = boundary24(e, x)//24
            if e <= 6:
                lengths = range(lo, hi+1)
            else:
                lengths = {lo, lo+1, hi-1, hi, (lo+hi)//2, center(e, x)}
            for n in lengths:
                check(phase(e, n) == x, "phase", e, n, x)
                check(abs(4*(n-center(e, x))) <= e*x*x, "radius", e, n, x)
                f = capacity(e, n, x, down=True)
                envelope = exponent16(e, n, x)
                check(0 <= envelope-16*f <= 49, "rounding", e, n, x)
                check(envelope >= exponent16(e, n, x+1) and
                      (x == 2 or envelope >= exponent16(e, n, x-1)),
                      "phase maximization", e, n, x)
                tests += 1

    # Exact small cases left by the inequalities in the note.
    for t, value, margin in (
        (Fraction(15, 8), Fraction(15, 8), Fraction(1, 4)),
        (Fraction(49, 8), Fraction(33, 4), Fraction(1, 2)),
        (Fraction(111, 8), Fraction(95, 4), Fraction(1, 2)),
        (Fraction(15, 8), Fraction(15, 8), Fraction(3, 20)*Fraction(15, 8)),
    ):
        check((16*(value-margin))**3 > (6*t)**4, "endpoint margin", t, margin)
    failures = set()
    for e in range(1, 7):
        for n in range(1, 69):
            x = phase(e, n)
            needs_check = ((x == 2 and e*n <= 6) or (x == 3 and e <= 3) or
                           (x == 4 and e <= 2) or (x in (5, 6, 7) and e == 1))
            if not needs_check:
                continue
            f = max(result for xx in range(max(2, x-1), x+2)
                    if (result := capacity(e, n, xx)) is not None)
            if not strict(e, n, f):
                failures.add((e, n))
                if n > 1:
                    check(strict(e, n, (e+1)*n-2), "curvilinear repair", e, n)
    check(failures == {(1, 1), (1, 3), (1, 7), (2, 1), (2, 5)},
          "small exceptions", failures)
    # At (2,1), the target is strictly between 1.08 and 1.09.
    check((Fraction(108, 100)*16)**3 < 4*6**4 < (Fraction(109, 100)*16)**3,
          "length-one comparison")
    check(6**100 > 5**109 and 8**25 < 7**27, "length-one field threshold")
    print(f"{tests} exact phase checks. Small failures before the curvilinear repair:",
          sorted(failures))


@cache
def monomials(degree, e):
    return tuple((i, j, degree-i-j, component)
                 for i in range(degree+1) for j in range(degree-i+1)
                 for component in range(e))


@cache
def multiplication(degree, e, alpha):
    target = {term: index for index, term in enumerate(monomials(degree+sum(alpha), e))}
    return tuple(target[(i+alpha[0], j+alpha[1], k+alpha[2], component)]
                 for i, j, k, component in monomials(degree, e))


def multiply(row, degree, e, alpha):
    output = [0] * len(monomials(degree+sum(alpha), e))
    for index, coefficient in zip(multiplication(degree, e, alpha), row):
        output[index] = coefficient
    return tuple(output)


@cache
def grassmannian(q, dimension, size):
    spaces = []
    for pivots in combinations(range(dimension), size):
        slots = tuple((row, col) for row in range(size)
                      for col in range(pivots[row]+1, dimension) if col not in pivots)
        for coefficients in product(range(q), repeat=len(slots)):
            rows = [[int(col == pivot) for col in range(dimension)] for pivot in pivots]
            for (row, col), coefficient in zip(slots, coefficients):
                rows[row][col] = coefficient
            spaces.append((pivots, tuple(map(tuple, rows))))
    return tuple(spaces)


def contains(space, vector, q):
    pivots, rows = space
    return all((value-sum(vector[pivot]*row[col] for pivot, row in zip(pivots, rows))) % q == 0
               for col, value in enumerate(vector) if col not in pivots)


def two_layer_field_checks():
    checked = 0
    for q, e, x in ((2, 1, 2), (2, 2, 2), (2, 1, 3), (3, 1, 2)):
        k = x-2
        D, D_next = len(monomials(k, e)), len(monomials(k+1, e))
        for u, v in product(range(D+1), range(D_next+1)):
            if not (D_next >= 3*u+v or D >= u+3*v):
                continue
            incident = 0
            for _, P in grassmannian(q, D, u):
                shadow = tuple(multiply(row, k, e, var[:3])
                               for row, var in product(P, monomials(1, 1)))
                incident += sum(all(contains(Q, w, q) for w in shadow)
                                for Q in grassmannian(q, D_next, D_next-v))
            f = u*(D-u)+v*(D_next-v-2*u)
            check(incident*q**(u*v) >= q**f, "finite incidence", q, e, x, u, v, incident)
            checked += 1
    print(f"{checked} exact finite-field counts of two-layer strata.")


def three_layer_exponent(e, x, p, middle, v):
    D0 = e*(x-1)*(x-2)//2
    D1 = e*x*(x-1)//2
    D2 = e*x*(x+1)//2
    if not (0 <= p <= D0 and 0 <= v <= D2-6*p and 3*p <= middle <= D1-3*v):
        return None
    return p*(D0-p) + middle*(D1-middle) + v*(D2-v) - 2*p*(D1-middle) - 2*middle*v + p*v


def three_layer_checks():
    for e, x in product((8, 16, 24, 10**6), range(4, 51)):
        p = v = e//2
        middle = e*x*x//4-e//8
        n = center(e, x)-p-middle+v
        G = three_layer_exponent(e, x, p, middle, v)
        check(24*n == boundary24(e, x-1), "three-layer tie", e, x)
        check(16*G == exponent16(e, n, x) + 15*e*e//4, "three-layer gain", e, x)
    for e, x, p, middle, v in product(range(1, 6), range(3, 8), range(5), range(50), range(5)):
        G = three_layer_exponent(e, x, p, middle, v)
        if G is None:
            continue
        n = center(e, x)-p-middle+v
        c4 = e
        z4 = e*x*x-4*middle+4*(p-v)
        check(16*G-exponent16(e, n, x) == 16*e*p-16*p*v-z4*z4, "three-layer upper identity")
        check(16*G-exponent16(e, n, x-1) == 16*e*v-16*p*v-(c4-z4)**2,
              "three-layer lower identity")
        check(64*G-4*max(exponent16(e,n,x), exponent16(e,n,x-1)) <= 15*e*e,
              "three-layer gain limit")

    # Binary example: P is a line in degree one, Q is its degree-two
    # shadow, and W is a hyperplane annihilating its degree-three shadow.
    graph_count = 0
    for _, P in grassmannian(2, 3, 1):
        shadow = tuple(multiply(P[0], 1, 1, var[:3]) for var in monomials(1, 1))
        second_shadow = tuple(multiply(P[0], 1, 1, var[:3]) for var in monomials(2, 1))
        middle_plane = next(Q for Q in grassmannian(2, 6, 3)
                            if all(contains(Q, row, 2) for row in shadow))
        complement = tuple(i for i in range(6) if i not in middle_plane[0])
        num_incident = 0
        for functional in product(range(2), repeat=10):
            if not any(functional):
                continue

            def evaluates(row):
                return sum(x*y for x, y in zip(functional, row)) % 2

            if any(evaluates(row) for row in second_shadow):
                continue
            num_incident += 1
            for coefficients in product(range(2), repeat=3):
                image = [0]*6
                for index, coefficient in zip(complement, coefficients):
                    image[index] = coefficient
                tests = tuple(evaluates(multiply(image, 2, 1, var[:3]))
                              for var in monomials(1, 1))
                graph_count += sum(values == tests for values in product(range(2), repeat=3))*2
        check(num_incident == 15, "binary top plane count", P)
    check(graph_count == 1680 and graph_count >= 2**three_layer_exponent(1,4,1,3,1),
          "binary three-layer count", graph_count)
    print(f"Three-layer gain identities and {graph_count} binary graph lifts verified.")


if __name__ == "__main__":
    numerical_checks()
    two_layer_field_checks()
    three_layer_checks()
