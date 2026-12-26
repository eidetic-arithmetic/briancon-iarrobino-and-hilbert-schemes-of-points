"""Exact checks of the scalar optimization and arbitrary-support comparison.

Use python3 -B checks/unrestricted_three.py from research/local-algebras.
The split test uses length fractions with rational cube root.
"""
from fractions import Fraction as Q
from math import comb


def piece(s, j):
    return s*s + comb(j, 3) + comb(j, 2)*(s-j)


def profile(c):
    """Maximize on successive closed pieces until the right derivative permits stopping."""
    best = Q(0)
    j = 0
    while True:
        root = (1/c - comb(j, 2))/2
        s = max(Q(j), min(root, Q(j+1)))
        best = max(best, c*s - c*c*piece(s, j))
        if root <= j+1:
            return best
        j += 1


def mixed_two():
    """Check the tangent exclusions, two costs and arithmetic example in mixed-two.tex."""
    lo, hi = Q(3, 17), Q(1, 5)
    assert 6 < 63**2 * lo**3
    assert (Q(9, 2) + 4)*lo - Q(1, 2) == 1
    assert (Q(9, 2) + 10)*lo - Q(1, 2) > 2
    assert (Q(9, 2) + 20)*lo - Q(1, 2) > 3
    assert 2 * lo * comb(5, 2) > 1
    assert Q(13, 6) - Q(13, 2)*hi > 0
    for i in range(101):
        c = lo + i*(hi-lo)/100
        v = (1-5*c)/2
        slope = (9*c-1)/2
        gap = profile(c) + c*c + (slope+2*c)*(Q(1, 3)-c) - Q(1, 4) - Q(1, 9)
        assert gap == -13*c*c/4 + (13*c-1)/6 - Q(1, 9) > 0
        assert slope+8*c == 2-5*v
        assert profile(c) == v*(1-v) + c*(2-5*v) - 4*c*c
    c = Q(9, 50)
    v = (1-5*c)/2
    assert (4*c, 2-5*v, v*(1-v), c*(2-5*v)-4*c*c) == (
        Q(72, 100), Q(7, 4), Q(475, 10000), Q(1854, 10000))
    print("mixed interval exclusions and 101 tangent and cost checks")


def main():
    mixed_two()
    assert profile(Q(9, 50)) == Q(2329, 10000)
    assert profile(Q(1, 5)) == Q(6, 25)
    assert profile(Q(1, 4)) == profile(Q(3)) == Q(1, 4)
    tests = 0
    for j in range(60):
        assert piece(j+1, j) == piece(j+1, j+1) == comb(j+3, 3)
        for k in range(17):
            s = j + Q(k, 16)
            derivative = 2*s + comb(j, 2)
            gap = 3*piece(s, j) - s*derivative
            assert gap == s*s + j*(j-1)*(s-j-1)
            assert (gap > 0) == (s > 0)
            tests += 1
    print(tests, "one-sided derivative checks")
    splits = 0
    for c in [Q(1, k) for k in range(1, 61)] + [Q(9, 50), Q(1, 1000)]:
        previous = 0
        for i in range(1, 17):
            u = Q(i, 16)
            # x=u^3, so x^(4/3) B(c/x^(2/3)) / x = u B(c/u^2).
            ratio = u*profile(c/(u*u))
            assert previous < ratio
            previous = ratio
            splits += 1
        assert previous == profile(c)
    print(splits, "strict comparisons per unit of length")


if __name__ == "__main__":
    main()
