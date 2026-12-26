#!/usr/bin/env python3
"""Exhaust small flags over a quadratic extension and check expansion."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

from pressure import Field, gaussian
from probe_checks import subspaces


class F9(Field):
    """F3[alpha] with alpha^2 = -1, encoding a+b*alpha as a+3*b."""

    def __init__(self):
        self.order = 9
        self.values = range(9)
        self.mult = tuple(
            tuple(((x % 3) * (y % 3) - (x // 3) * (y // 3)) % 3
                  + 3 * (((x % 3) * (y // 3) + (x // 3) * (y % 3)) % 3)
                  for y in self.values)
            for x in self.values
        )
        self.add = tuple(
            tuple((x % 3 + y % 3) % 3 + 3 * ((x // 3 + y // 3) % 3)
                  for y in self.values)
            for x in self.values
        )
        self.neg = tuple(row.index(0) for row in self.add)
        self.inverse = tuple(row.index(1) if any(row) else 0 for row in self.mult)


@cache
def all_planes(width, q):
    return tuple(subspaces(width, q))


def as_extension(row, q):
    return tuple(row[i] + q * row[i + 1] for i in range(0, len(row), 2))


def as_base(row, q):
    return tuple(digit for value in row for digit in (value % q, value // q))


def check_flags(q, m, extension):
    base = Field(q)
    width = 2 * m
    alpha = q
    vectors = tuple(product(range(q), repeat=width))
    alpha_times = {
        row: as_base(tuple(extension.mult[alpha][x] for x in as_extension(row, q)), q)
        for row in vectors
    }
    planes = all_planes(width, q)
    core_dims = {}
    for plane in planes:
        core_size = sum(
            not any(base.mod(alpha_times[base.span_vector(coefficients, plane, width)], plane))
            for coefficients in product(range(q), repeat=len(plane))
        )
        core_dim = next(a for a in range(m + 1) if q**(2 * a) == core_size)
        core_dims[plane] = core_dim
        extension_span_dim = len(extension.rref(as_extension(row, q) for row in plane))
        assert extension_span_dim == len(plane) - core_dim, (q, m, plane)

    unit_images = {}
    for row in vectors:
        source = as_extension(row, q)
        images = []
        for i, j, scalar in product(range(m), range(m), (1, alpha)):
            image = [0] * m
            image[i] = extension.mult[scalar][source[j]]
            images.append(as_base(image, q))
        unit_images[row] = images

    counts = Counter()
    for outer in planes:
        b = core_dims[outer]
        residues = {image: base.mod(image, outer) for image in vectors}
        for coefficients in all_planes(len(outer), q):
            inner = tuple(base.span_vector(row, outer, width) for row in coefficients)
            d = len(inner)
            a = core_dims[inner]
            u = len(outer) - d
            ell = b - u
            z = m - d
            counts[d, u, a, ell] += 1
            image_columns = (
                tuple(value for row in inner for value in residues[unit_images[row][j]])
                for j in range(2 * m * m)
            )
            codimension = len(base.rref(image_columns))
            expected = d * (2 * m - d - u) - 2 * a * (z + ell)
            assert codimension == expected, (q, m, inner, outer, codimension, expected)

    for (d, u, a, ell), count in counts.items():
        z = m - d
        bound = (gaussian(q**2, m, a) * gaussian(q, 2 * m - 2 * a, d - 2 * a)
                 * gaussian(q**2, z + a, z + ell) * gaussian(q, d - 2 * ell, u))
        assert count <= bound, (q, m, d, u, a, ell, count, bound)
    sign_counts = Counter()
    for (_, _, _, ell), count in counts.items():
        sign_counts[(ell > 0) - (ell < 0)] += count
    print(f"q={q} m={m}: {len(planes)} planes, {sum(counts.values())} flags, "
          f"{len(counts)} classes, l<0/l=0/l>0 flags "
          f"{tuple(sign_counts[i] for i in (-1, 0, 1))}", flush=True)


def check_growth(matrix):
    extension = Field(4)
    base = Field(2)
    m = len(matrix)
    scalar = tuple(tuple(2 * int(i == j) for j in range(m)) for i in range(m))
    transposes = [tuple(zip(*operator)) for operator in (scalar, matrix)]

    def apply(operator, row):
        return as_base(extension.span_vector(as_extension(row, 2), operator, m), 2)

    profiles = {d: Counter() for d in range(1, m + 1)}
    for plane in all_planes(2 * m, 2):
        d = len(plane)
        if 1 <= d <= m:
            images = (apply(operator, row) for operator in transposes for row in plane)
            growth = len(base.rref((*plane, *images))) - d
            assert max(3*d - 2*growth, 0)**2 <= 5*d*d, (plane, growth)
            profiles[d][growth] += 1
    print(f"F4 m={m}: T={scalar}, S={matrix}")
    print(f"growth histograms by d: { {d: dict(sorted(counts.items())) for d, counts in profiles.items()} }",
          flush=True)


def rare_flags(q, h):
    """Count the same flags with the ground plane or its K-span first."""
    m, d, u, a, ell = (i*h for i in (42, 42, 16, 19, 13))
    # After choosing the core, the k-basis of the quotient must be K-independent.
    ordered = prod(q**(2*(m-a)) - q**(2*i) for i in range(d-2*a))
    bases = prod(q**(d-2*a) - q**i for i in range(d-2*a))
    assert ordered % bases == 0 and 2*(u+ell) == d+u
    flags = gaussian(q**2, m, a) * (ordered // bases) * gaussian(q**2, a, ell)
    codim = d*(2*m-d-u) - 2*a*ell
    mean = Fraction(flags, q**(2*codim))
    # K-span codimensions are a and ell. Each K-linear map must send
    # the first span to the second. Include the two operators.
    spans = gaussian(q**2, m, a) * gaussian(q**2, a, ell)
    bound = Fraction(spans, q**(4*(m-a)*ell))
    # In a fixed (m-a)-space over K choose the K-core and a k-plane
    # of dimension d-2a whose basis spans the entire remaining quotient over K.
    assert d-2*a == m-2*a
    spanning = prod(q**(2*(m-2*a)) - q**(2*i) for i in range(d-2*a))
    assert spanning % bases == 0
    multiplicity = gaussian(q**2, m-a, a) * (spanning // bases)
    assert mean == multiplicity * bound
    normalized = mean / q**(2*h*h)
    scaled_bound = bound * q**(166*h*h)
    assert Fraction(1, 4) <= normalized <= 4**3
    assert 1 <= scaled_bound <= 4**2
    if h == 1:
        print(f"q={q}, h=1: mean {float(mean):.6g}, "
              f"probability at most {float(bound):.6g}, "
              f"{multiplicity} refinements per K-flag")


def check_competitors():
    tested = 0
    for h in range(1, 17):
        for i, j in product(range(19*h + 1), range(13*h + 1)):
            if i + j == 0:
                continue
            both = i*(42*h-i) + j*(42*h-j) - 3*(13*h*i + (23*h-i)*j)
            quotient = i*(19*h-i) + j*(13*h-j) - 3*i*(13*h-j)
            if 2*j >= i:
                assert 4*both <= -19*h*j
            else:
                assert 4*quotient <= -35*h*i
            tested += 1
    print(f"{tested} competitor dimensions checked")


if __name__ == "__main__":
    check_flags(2, 2, Field(4))
    check_flags(2, 3, Field(4))
    check_flags(3, 2, F9())
    check_growth(((0, 2), (1, 1)))
    check_growth(((0, 0, 1), (1, 0, 1), (0, 1, 0)))
    for q in (2, 3, 4, 5):
        for h in (1, 2, 4, 8):
            rare_flags(q, h)
    check_competitors()
