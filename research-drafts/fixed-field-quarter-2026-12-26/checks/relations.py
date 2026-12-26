#!/usr/bin/env python3
"""Check power-divisible lex rounding and exact relation extensions."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb
from random import Random

from common_power import add, monomials
from pressure import Field


@cache
def homogeneous(degree):
    return tuple((a, b, degree-a-b) for a in range(degree, -1, -1) for b in range(degree-a, -1, -1))


def lex_layer(frames, degree):
    return tuple((block, term) for block in range(frames) for term in homogeneous(degree))


def shadow(plane, power):
    return {(block, add(term, multiplier)) for (block, term), multiplier in product(plane, homogeneous(power))}


def in_power(term, generators, power):
    block, exponent = term
    d = sum(exponent)
    return any(block == other and sum(divisor) <= d - power
               and all(a <= b for a, b in zip(divisor, exponent, strict=True))
               for other, divisor in generators)


def rounded(frames, k, power, target):
    layer = lex_layer(frames, k)
    total = frames * comb(k + power + 3, 3)
    colengths = [(total - len(shadow(layer[:i], power)), i) for i in range(len(layer) + 1)]
    assert max(a - b for (a, _), (b, _) in zip(colengths, colengths[1:])) <= len(homogeneous(power))
    length, size = max((length, i) for length, i in colengths if length <= target)
    p = target - length
    assert p < len(homogeneous(power))
    assert not p or size < len(layer)
    plane = layer[:size]
    retained = set(lex_layer(frames, k + 1))
    if p:
        retained.remove((frames - 1, (0, 0, k + 1)))
        retained.add((frames - 1, (0, 0, k + p + 1)))
    return (*plane, *sorted(retained)), plane, p


def rounding_checks():
    stats = Counter()
    positive = []
    for frames, k, power in product((1, 2), (1, 2), (1, 2)):
        lower = frames * comb(k + power + 2, 3)
        upper = frames * comb(k + power + 3, 3)
        for target in range(lower, upper):
            generators, plane, p = rounded(frames, k, power, target)
            if p and frames == k == 1 and power == 2:
                positive.append((frames, k, power, target))
            for a in range(power + 2):
                upper_shadow = shadow(plane, a)
                actual = 0
                for degree in range(k+a, k+a+p+2):
                    for term in lex_layer(frames, degree):
                        if degree == k+a:
                            predicted = term in upper_shadow
                        else:
                            predicted = not (term == (frames-1, (0, 0, degree)) and degree <= k+a+p)
                        observed = in_power(term, generators, a)
                        assert observed == predicted, (frames, k, power, target, a, term)
                        actual += not observed
                if a == power:
                    assert frames * comb(k+a+2, 3) + actual == target
                stats["power tests"] += 1
            stats["target lengths"] += 1
            stats["positive adjustments"] += bool(p)
    assert positive
    print(f"Lexicographic rounding: {dict(stats)}")
    return positive[0]


def quotient_coordinates(generators, frames, cutoff, power):
    return tuple((block, term) for block, term in product(range(frames), monomials(cutoff))
                 if not in_power((block, term), generators, power))


def act(row, multiplier, basis, index):
    result = [0] * len(basis)
    for value, (block, term) in zip(row, basis, strict=True):
        target = index.get((block, add(term, multiplier)))
        if target is not None:
            result[target] = value
    return tuple(result)


def relation_case(q, rounding, types, rng):
    frames, k, power, target = rounding
    field = Field(q)
    generators, _, p = rounded(*rounding)
    cutoff = k + 2 + p + power
    basis = quotient_coordinates(generators, frames, cutoff, power+1)
    index = {term: i for i, term in enumerate(basis)}
    j_positions = tuple(i for i, term in enumerate(basis) if in_power(term, generators, power))
    supports = tuple(tuple(i for i, term in enumerate(basis) if i not in j_positions
                           and in_power(term, generators, power-d)) for d in types)
    j_layer = tuple(tuple(int(i == j) for i in range(len(basis))) for j in j_positions)
    assert len(basis) - len(j_layer) == target
    w = sum(comb(d+2, 3) for d in types)
    stats = Counter()
    fibers = {}
    for _ in range(64):
        starts = []
        for support in supports:
            row = [0] * len(basis)
            for i in support:
                row[i] = rng.randrange(q)
            starts.append(tuple(row))
        products = tuple(act(row, multiplier, basis, index)
                         for row, d in zip(starts, types, strict=True) for multiplier in homogeneous(d))
        assert all(not any(value for i, value in enumerate(row) if i not in j_positions) for row in products)
        translated = tuple(act(row, multiplier, basis, index)
                           for row, d in zip(starts, types, strict=True) for multiplier in monomials(d))
        records = field.rref(field.mod(row, j_layer) for row in translated)
        preimage = field.rref((*j_layer, *records))
        socle_products = tuple(act(row, multiplier, basis, index)
                               for row, d in zip(starts, types, strict=True) for multiplier in homogeneous(d-1))
        socle_image_rank = len(field.rref((*j_layer, *socle_products))) - len(j_layer)
        injection = len(preimage) - len(j_layer) == w
        assert injection == (socle_image_rank == sum(len(homogeneous(d-1)) for d in types))
        radical = field.rref(act(row, multiplier, basis, index)
                             for row, multiplier in product(preimage, homogeneous(1)))
        assert all(not any(field.mod(row, preimage)) for row in radical)
        stats["lists"] += 1
        if not injection:
            continue
        stats["injections"] += 1
        assert len(basis) - len(preimage) == target - w
        assert all(not any(row[i] for i, (_, term) in enumerate(basis) if not any(term)) for row in preimage)
        assert preimage not in fibers or fibers[preimage] == records
        fibers[preimage] = records
        rank_test = len(field.rref(products)) == len(j_layer)
        generator_number = len(preimage) - len(radical)
        assert rank_test == (generator_number == len(types))
        stats["exact relation counts"] += rank_test
        stats["extra relations"] += not rank_test
        if p:
            stats["padded exact relation counts"] += rank_test
    stats["kernels"] += len(fibers)
    return stats


def relation_checks(positive):
    rng = Random(12513)
    for q in (2, 3, 4):
        stats = Counter()
        for rounding, types in product(((1, 1, 2, comb(5, 3)), positive),
                                       ((1, 1, 1, 1), (1, 1, 2), (1, 2))):
            stats.update(relation_case(q, rounding, types, rng))
        assert stats["injections"] and stats["padded exact relation counts"] and stats["extra relations"]
        print(f"F{q} boundary injections: {dict(stats)}")


if __name__ == "__main__":
    relation_checks(rounding_checks())
