"""Exact interpolation and coefficient checks for smith-balance.md."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def D(l):
    return comb(l+2, 2) if l >= 0 else 0


def rank2(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def binary():
    # A plane is the kernel of one linear form. Keep the coefficient
    # of the parameter on each node, also in degrees exceeding q.
    forms = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    pts = list(product(range(2), repeat=3))[1:]
    planes = [{a for a in pts if sum(x*y for x, y in zip(a, f)) % 2 == 0}
              for f in forms]
    nodes = set()
    for A, B in combinations(planes, 2):
        assert len(A & B) == 1
        nodes |= A & B
    assert len(nodes) == 6
    for l in range(4):
        exps = [(a, b, l-a-b) for a in range(l+1) for b in range(l-a+1)]
        rows = [sum((x**a*y**b*z**c) << i for i, (a, b, c) in enumerate(exps))
                for x, y, z in nodes]
        assert rank2(rows) == min(6, D(l))
    # In degree three expand formal products, without reducing X^2 to X.
    cubics = []
    for omit in range(4):
        terms = {(0, 0, 0)}
        for h, f in enumerate(forms):
            if h == omit:
                continue
            new = set()
            for term in terms:
                for i in range(3):
                    if f[i]:
                        new ^= {tuple(a + (i == j) for j, a in enumerate(term))}
            terms = new
        mask = sum(1 << exps.index(t) for t in terms)
        assert all((mask & row).bit_count() % 2 == 0 for row in rows)
        cubics.append(mask)
    assert rank2(cubics) == 4

def coefficients():
    for j in range(2, 51):
        m, psi = j+2, Q(j+3, 2)
        assert 1+sum(Q(j+1-i, j) for i in range(1, m)) == psi
        assert 2 < psi < m
        for l in range(j+1, j+42):
            assert 1+l*psi+(m-psi)*(l-j)+D(l-m) == D(l)
        for v in range(21):
            s = j + Q(v, 20)
            M = j+(s-j)**2
            G = s*s+comb(j, 3)+comb(j, 2)*(s-j)
            assert psi/2*s*s-(psi/2-1)*M-sum(
                1+l*psi-D(l) for l in range(j+1)) == G


if __name__ == "__main__":
    binary()
    coefficients()
    print("Six binary nodes and four independent cubic residues verified.")
    print("49 arrangements, 2009 higher layers and 1029 contact identities verified.")
