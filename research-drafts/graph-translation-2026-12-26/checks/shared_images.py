"""Replay shared-images.tex over prime fields. No numerical linear algebra.

Run from the repository root with
leancap-run python3 -B research/local-algebras/checks/shared_images.py
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product

from fixed_span import gaussian
from graph_blocks import cubic_arrows, dual_relations, graph_weight
from span_loss import planes, row_space


def add(q, *vs):
    return tuple(sum(col) % q for col in zip(*vs, strict=True))


def sub(q, v, w):
    return tuple((a - b) % q for a, b in zip(v, w, strict=True))


def mat(q, cols, x, dim):
    return tuple(sum(v[i] * c for v, c in zip(cols, x, strict=True)) % q
                 for i in range(dim))


def basis(dim):
    return [tuple(int(i == j) for j in range(dim)) for i in range(dim)]


def reduce_mod(q, v, rows):
    for row in rows:
        pivot = next(i for i, x in enumerate(row) if x)
        v = tuple((x - v[pivot] * r) % q for x, r in zip(v, row, strict=True))
    return tuple(v)


def count_order(q, matrices, shift, left, right):
    """Exact quotient in section 2. Matrices have columns first."""
    dim = len(shift[0])
    first = [tuple(m[j] for j in left) for m in matrices]
    images = {row_space([add(q, v, shift[j]) for v, j in zip(p, left)], q, dim)
              for p in first}
    combined = Counter()
    peak = 0
    for rows in images:
        # Recompute the quotient for this particular image.
        second = [tuple(reduce_mod(q, m[j], rows) for j in right) for m in matrices]
        def flat(cols):
            return sum(cols, ())

        private = row_space((flat(s) for p, s in zip(first, second)
                             if not any(flat(p))), q, dim * len(right))
        labels = [reduce_mod(q, flat(s), private) for s in second]
        fibers = defaultdict(set)
        for p, label in zip(first, labels):
            fibers[p].add(label)
        assert all(len(values) == 1 for values in fibers.values())
        zero = sum(not any(flat(p) + flat(s)) for p, s in zip(first, second))
        first_counts = Counter()
        second_counts = Counter()
        for p, label in set(zip(first, labels)):
            if row_space([add(q, v, shift[j]) for v, j in zip(p, left)], q, dim) == rows:
                first_counts[label] += 1
        for s, label in set(zip(second, labels)):
            rank = len(row_space(list(rows) + [add(q, v, shift[j]) for v, j in zip(s, right)],
                                 q, dim))
            second_counts[label, rank] += 1
        live = Counter()
        for (label, rank), n in second_counts.items():
            if first_counts[label]:
                combined[rank] += first_counts[label] * n * zero
                live[rank] += 1
        peak = max(peak, *live.values())
    return combined, peak


def check_orders(q, matrices, shift):
    expected = Counter(len(row_space([add(q, col, v) for col, v in zip(m, shift)],
                                     q, len(shift[0]))) for m in matrices)
    peaks = []
    for _ in range(2):
        width = len(shift)
        middle = width // 2
        left, right = tuple(range(middle)), tuple(range(middle, width))
        for first, second in ((left, right), (right, left)):
            counts, peak = count_order(q, matrices, shift, first, second)
            assert counts == expected
            peaks.append(peak)
        matrices = [list(zip(*m)) for m in matrices]
        shift = list(zip(*shift))
    return dict(sorted(expected.items())), tuple(peaks)


def cubic(q):
    """Use the actual fixed graph fiber, then its reflected dual."""
    arrows = cubic_arrows(q, False)
    matrices = [[mat(q, a[1:], v, 3) for a in arrows]
                for v in product(range(q), repeat=3)]
    for split in (False, True):
        constant = [a[0] for a in cubic_arrows(q, split)]
        counts, peaks = check_orders(q, matrices, constant)
        assert sum(v for k, v in counts.items() if k <= 2) == (1 if split else q*q+q+1)
        # The reflected planes have intersection dimension zero with
        # the one-dimensional subobject and project onto the full quotient.
        dual = dual_relations(q, cubic_arrows(q, split))
        direct = Counter()
        for f in product(range(q), repeat=3):
            rows = [add(q, arrow[j+1], tuple(f[j]*x for x in arrow[0]))
                    for arrow in dual for j in range(3)]
            direct[len(row_space(rows, q, 9))-6] += 1
        assert direct == counts
        print(f"F_{q} cubic split={split}, ranks {counts}, peak classes {peaks}.")

def trial(q, data, shifts):
    """Full plane histogram vs. both borders, including all graph lifts."""
    A, B, C, D = data
    a = len(A)
    units = basis(a)
    zero = (0,) * a
    zero2 = zero + zero

    def apply(op, x):
        return mat(q, op, x, a)

    def arrows(x, y):
        base = [(sub(q, zero, apply(C, x)), y + zero),
                (sub(q, zero, apply(D, x)), zero + y),
                (x, sub(q, zero2, apply(A, y) + apply(B, y)))]
        return [upper + add(q, low, mat(q, shift, x, 2*a))
                for (upper, low), shift in zip(base, shifts)]

    actual = Counter()
    for t in range(2*a + 1):
        for plane in planes(q, 2*a, t):
            images = [col for v in plane for col in arrows(tuple(v[:a]), tuple(v[a:]))]
            actual[t, len(row_space(images, q, 3*a))] += 1

    def phi(f, x, y):
        fx, fy = apply(f, x), apply(f, y)
        fz = apply(f, add(q, apply(C, x), apply(D, y)))
        return sub(q, fx + fy, apply(A, fz) + apply(B, fz))

    arguments = [(e, zero) for e in units] + [(zero, e) for e in units]
    relations = [(x, y, add(q, apply(C, x), apply(D, y))) for x, y in arguments]
    constant = [add(q, *(mat(q, shift, v, 2*a) for shift, v in zip(shifts, triple)))
                for triple in relations]
    fs = [tuple(row[i:i+a] for i in range(0, len(row), a))
          for row in product(range(q), repeat=a*a)]
    outputs = [[phi(f, x, y) for x, y in arguments] for f in fs]
    counts, peaks = check_orders(q, outputs, constant)
    bordered = Counter()
    spaces = [list(planes(q, a, i)) for i in range(a+1)]
    for j, ell in product(range(a+1), repeat=2):
        multiplicity = q**(a*(j+ell)-j*ell)
        for J, H in product(spaces[j], spaces[ell]):
            lower = [tuple(sum(v[i]*row[i] for i in range(a)) % q
                           for v in triple for row in J) for triple in relations]
            side = [col[a:] + (0,)*(3*j) for h in H for col in arrows(zero, tuple(h))]
            for output in outputs:
                center = [add(q, z, col) + tail for z, col, tail in zip(constant, output, lower)]
                s = a - 3*j + len(row_space(center + side, q, 2*a + 3*j))
                bordered[a+ell-j, s] += Fraction(1, multiplicity)
    assert bordered == actual
    print(f"F_{q}, a={a}, {sum(actual.values())} planes, ranks {counts}, peak classes {peaks}.")
    return actual


def verify_profiles(q, a, split, extension):
    total = 0
    for t in range(2*a + 1):
        for s in range(3*a + 1):
            relations = max(0, 3*t-s)
            lhs = sum(n for (i, j), n in extension.items() if i == t and j <= s)
            incidence = sum(n*gaussian(q, 3*t-j, relations)
                            for (i, j), n in split.items() if i == t and j <= s)
            assert lhs <= incidence
            total += 1
    for z in range(a//3 + 1):
        d = 2*a+3*z
        lower = q**(a*(2*a-3*z)+2*a*z-z*z)
        mass = sum(n*graph_weight(q, 3*a, t, s, a, d) for (t, s), n in split.items())
        assert mass >= lower
    return total


def flag_check():
    # Tail optimization from section 5 in integer units. Include arbitrary
    # infeasible data when only the relaxed budget is used in the estimate.
    cases = 0
    for a in range(1, 24):
        for u in range(2*a//3+1):
            for p in range(a-u+1):
                for d, e in product(range(a+1), range(3*p+1)):
                    value = (-u*u+(-4*a+8*u)*p-p*p + 3*p*d-d*d
                             + (3*p-3*u)*e-e*e - 2*u*max(0, 3*p-d-e))
                    assert 8*value <= -u*u
                    cases += 1
    print(f"{cases:,} integer tests of the tail inequality.")


if __name__ == "__main__":
    total = 0
    for q in (2, 3):
        cubic(q)
        # Multiplication by a quadratic generator and its conjugate.
        c, b = next((c, b) for c, b in product(range(q), repeat=2)
                    if all((x*x+b*x+c) % q for x in range(q)))
        gen = [(0, 1), (-c % q, -b % q)]
        conjugate = [(-b % q, -1 % q), (c, 0)]
        identity = basis(2)
        no_shift = [[(0,)*4]*2]*3
        for ops in ((gen, conjugate, conjugate, gen),
                    (gen, [(1, 0), (1, 1)], [(0, 1), (1, 0)], identity)):
            ref = trial(q, ops, no_shift)
            for shift in ((basis(4)[:2], basis(4)[2:], no_shift[2]),
                          ([basis(4)[0], (0,)*4], [(0,)*4, basis(4)[3]], no_shift[2])):
                total += verify_profiles(q, 2, ref, trial(q, ops, shift))
    # Include all nonempty integral lower-bound ranges for these small
    # ambient sizes, independently of the theorem's asymptotic cutoff.
    for a in range(1, 9):
        for z in range(a//3+1):
            for v in range(z-a, z+1):
                count = gaussian(2, a, a+v-z)*gaussian(2, a, z)*2**(z*(z-v))
                B = a*(2*z-v)-z*(z-v)-v*v
                assert count >= 2**B
                for ell in range(max(0, v), min(a, a+v)+1):
                    j = ell-v
                    assert ((2*a+j+ell)*(z+j)-(z+j)**2
                            -a*(j+ell)+j*ell-j*j-ell*ell == B)
    print(f"{total} cumulative incidence inequalities, all weighted lower bounds passed.")
    flag_check()
