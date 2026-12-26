"""Exact first mixed cap, exceptional coset and uniform mixing calculations."""
from fractions import Fraction as Q
from math import comb


def D(h):
    return comb(h+2, 2)


def positive(x):
    return max(0, x)


def check(c):
    v = (1-5*c)/2
    assert 0 < v < c and 7*v < 1
    assert 1-3*v > c
    assert 1-v < 6*c
    assert 10*c**2-7*c*(c-v)+(c-v)**2 == (2*c+v)**2 + c*v
    assert v*(1-v) + c*(2-5*v)-4*c*c == 2*c-4*c*c+v*v
    assert 1-v > 6*v+positive(1-10*v)
    for t in range(1, 7):
        for r in range(1, t+1):
            loss = (1-r) + (7*r-t-1)*v - (6-t)*c
            assert loss == (1-r)*(1-7*v) - (6-t)*(c-v)
            assert (loss == 0) if (t, r) == (6, 1) else (loss < 0)
    low = 4*c
    ratios = []
    for h in range(3, 50):
        low += min(1, D(h-1)*v) + positive(1-D(h)*v)
        high = 4*c + h-3 + 1-v
        assert low == 4*c + h-3 + 6*v + positive(1-D(h)*v)
        assert high > low
        ratios.append((high-low)/D(h))
    return max(ratios)


if __name__ == "__main__":
    for i in range(1, 200):
        check(Q(1, 7)+i*Q(2, 35)/200)
    assert check(Q(9, 50)) == Q(13, 420)
    print("200 mixed caps, 4200 exceptional strata, 9400 depth comparisons verified.")
