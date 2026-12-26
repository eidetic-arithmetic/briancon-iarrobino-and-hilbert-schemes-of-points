#!/usr/bin/env python3
"""Cross-check capped.tex by enumerating lists, subspaces and acting matrices."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod

from comparison import combination, coordinates, images, subspaces
from pressure import Field


def cases():
    e1, e2, e3 = identity = coordinates(3)
    z = (0,) * 3
    yield "scalar", (identity,), (identity,)
    yield "two supports", (identity, (e1, z, z)), ((e1, z, z), (z, e2, e3))
    yield "chain", (identity, (e2, z, z)), (identity,)
    yield "two arrows", (identity, (e2, z, z), (e3, z, z)), (identity,)
    yield "plane dual", (identity, (z, e1, z), (z, z, e1)), (identity,)
    yield "cube", (identity, (e2, e3, z), (e3, z, z)), (identity,)


def weights_by_top(field, maps, projectors, budget):
    q = field.order
    top_sizes = Counter()
    for space in subspaces(field, 3):
        if field.rref(images(field, maps, space)) != space:
            continue
        if len(projectors) == 1:
            radical = field.rref(images(field, maps[1:], space))
            sizes = (len(space) - len(radical),)
        else:
            sizes = tuple(len(field.rref(images(field, (p,), space))) for p in projectors)
            assert sum(sizes) == len(space)
        top_sizes[sizes] += 1
    return sum(count * prod(1 - Fraction(q**i, q**budget) for s in sizes for i in range(s))
               for sizes, count in top_sizes.items() if max(sizes) <= budget)


def weights_by_lists(field, maps, budget):
    q = field.order
    vectors = tuple(product(field.values, repeat=3))
    counts = Counter(field.rref(images(field, maps, cols))
                     for cols in product(vectors, repeat=budget))
    return sum(Fraction(c, q**(budget * len(u))) for u, c in counts.items())


def nullities(field, maps, budget):
    """Expand every matrix over the acting algebra as a plain block matrix."""
    matrices = tuple(combination(field, coeffs, maps)
                     for coeffs in product(field.values, repeat=len(maps)))
    rows = [tuple(sum(block, ()) for block in zip(*piece, strict=True))
            for piece in product(matrices, repeat=budget)]
    return [3*budget - len(field.rref(sum(parts, ())))
            for parts in product(rows, repeat=budget)]


def main():
    samples = 0
    comparisons = 0
    for q in (2, 3, 4):
        field = Field(q)
        for budget in (1, 2):
            traces = {}
            for name, maps, projectors in cases():
                if q**(budget**2 * len(maps)) > 70000:
                    continue
                by_top = weights_by_top(field, maps, projectors, budget)
                by_lists = weights_by_lists(field, maps, budget)
                values = nullities(field, maps, budget)
                weights = tuple(q**v for v in values)
                assert Fraction(sum(weights), len(weights)) == by_top == by_lists
                traces[name] = weights
                samples += len(weights)
                comparisons += 1
            if "two arrows" in traces:
                # Transposing the b-by-b array permutes samples.
                assert sorted(traces["two arrows"]) == sorted(traces["plane dual"])
                left, right = traces["cube"], traces["plane dual"]
                assert len(left) == len(right)
                assert sum(x*y for x, y in zip(left, right, strict=True))**2 <= (
                    sum(x*x for x in left)*sum(y*y for y in right))
            assert sum(traces["chain"]) <= q**(budget**2) * sum(traces["scalar"])
            print(f"F{q}, b={budget}: {len(traces)} complete matrix spaces")
    print(f"Three independent counts agree on {comparisons} tests, {samples} matrices.")


if __name__ == "__main__":
    main()
