#!/usr/bin/env python3
"""Exact finite checks of block graphs, their plane fibers and Koszul edge costs."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb
from random import Random

from common_power import rank
from kernel_flags import Truncation
from pressure import Field, Module


def contains(field, outer, inner):
    return all(not any(field.mod(row, outer)) for row in inner)


def intersection(field, rows, keep_first, split):
    projected = tuple(row[split:] if keep_first else row[:split] for row in rows)
    return field.kernel(projected, rows)


def graph_images(field, graph, source, swap=False):
    """Recover images as remainders in the target coordinate block."""
    width = len(graph[0]) // 2
    basis = field.rref(row[width:] + row[:width] if swap else row for row in graph)
    result = []
    for vector in source:
        block = vector[width:] if swap else vector[:width]
        reduced = field.mod(block + (0,) * width, basis)
        assert not any(reduced[:width])
        result.append(tuple(field.neg[x] for x in reduced[width:]))
    return tuple(result)


def graph_planes(field, b, target_dimension, l, rng):
    if l == 0:
        yield from product(field.values, repeat=b * target_dimension)
        return
    yield (0,) * (b * target_dimension)
    for _ in range(12):
        yield tuple(rng.randrange(field.order) for _ in range(b * target_dimension))


def graph_checks():
    rng = Random(181)
    stats = Counter()
    for q, l in product((2, 3), (0, 1)):
        field = Field(q)
        module = Module(field, Truncation(3), rank=2)
        split = module.width // 2
        left_units = module.units[:split]
        degree = tuple(sum(term[1:]) for term in module.terms)
        tail = tuple(row for i, row in enumerate(module.units) if i >= split and degree[i] > l)
        boundary = tuple(row for i, row in enumerate(module.units) if i >= split and degree[i] == l)
        ideals = (
            module.generate((module.monomial(0, x=1), module.monomial(0, y=1), module.monomial(0, t=2))),
            tuple(row for i, row in enumerate(left_units) if degree[i] >= 2),
        )
        for ideal in ideals:
            left_standard = tuple(row for i, row in enumerate(left_units)
                                  if i not in {field.pivot(g) for g in ideal})
            socle = module.annihilator(left_standard, ideal,
                                       (lambda row, a=a: module.var(row, a) for a in range(3)))
            colon = field.rref((*ideal, *socle))
            radical = module.multiply(ideal)
            generators = module.quotient(ideal, radical)
            for kind, source, target, lower in (
                    ("socle", boundary, socle, (*ideal, *tail)),
                    ("generators", generators, boundary, (*radical, *tail))):
                seen = set()
                graphs = set()
                b, d = len(source), len(target)
                for coefficients in graph_planes(field, b, d, l, rng):
                    images = tuple(field.span_vector(coefficients[i*d:(i+1)*d], target, module.width)
                                   for i in range(b))
                    graph = field.rref((*lower, *(field.axpy(src, 1, dst)
                                                  for src, dst in zip(source, images, strict=True))))
                    if coefficients in seen:
                        continue
                    seen.add(coefficients)
                    assert graph not in graphs
                    graphs.add(graph)
                    assert contains(field, graph, module.multiply(graph))
                    left_kernel = intersection(field, graph, True, split)
                    right_kernel = intersection(field, graph, False, split)
                    image_rank = len(field.rref(images))
                    if kind == "socle":
                        assert left_kernel == ideal and len(right_kernel) == len(tail) + b - image_rank
                        assert graph_images(field, graph, source, swap=True) == tuple(row[:split] for row in images)
                        middle = field.rref((*colon, *tail, *boundary))
                        top = field.rref((*graph, *module.socle(graph)))
                        assert contains(field, middle, graph) and contains(field, top, middle)
                        assert len(middle) - len(graph) == len(socle)
                        stats["strict colon gaps"] += len(top) > len(middle)
                    else:
                        assert len(left_kernel) == len(ideal) - image_rank and right_kernel == tail
                        assert field.rref(row[:split] for row in graph) == tuple(row[:split] for row in ideal)
                        assert graph_images(field, graph, source) == tuple(row[split:] for row in images)
                        bottom = module.multiply(graph)
                        middle = field.rref((*radical, *tail))
                        assert contains(field, middle, bottom) and contains(field, graph, middle)
                        assert len(graph) - len(middle) == len(generators)
                        stats["strict radical gaps"] += len(middle) > len(bottom)
                    stats[kind] += 1
                    stats["nonzero maps"] += bool(image_rank)
    assert stats["strict colon gaps"] and stats["strict radical gaps"]
    print(f"Graph recovery and endpoint inclusions: {dict(stats)}")


def generator_plane_checks():
    stats = Counter()
    for q in (2, 3):
        field = Field(q)
        # Quotient by mJ, with J=mL. These examples include a socle
        # direction of F/J outside L/J, and both passing and failing planes.
        ambient = Module(field, Truncation(5))
        cases = (
            tuple(unit for term, unit in zip(ambient.terms, ambient.units, strict=True)
                  if sum(term[1:]) >= 2 and term != (0, 0, 0, 2) and term != (0, 0, 0, 3)),
            ambient.generate(tuple(ambient.monomial(0, **{axis: 2}) for axis in ("x", "y", "t"))),
        )
        for parent in cases:
            j = ambient.multiply(parent)
            mj = ambient.multiply(j)
            socle = ambient.socle(j)
            j_top = ambient.quotient(j, mj)
            stats["socle extending parent"] += len(socle) > len(parent) - len(j)
            # Work in the canonical quotient coordinates for the direct
            # preimage calculation, independently of reduction modulo mJ.
            pivots = {field.pivot(row) for row in mj}
            normal = tuple(i for i in range(ambient.width) if i not in pivots)

            def project(row):
                reduced = field.mod(row, mj)
                return tuple(reduced[i] for i in normal)

            actions = tuple(tuple(project(ambient.var(ambient.units[i], a)) for i in normal) for a in range(3))
            j_bar = tuple(tuple(row[i] for i in normal) for row in j_top)
            socle_dimension = len(socle)
            first_size = socle_dimension - (1 if q == 3 and socle_dimension > 4 else 2)
            for size in range(first_size, socle_dimension + 1):
                for plane in field.subspaces(socle, size):
                    tested = ambient.quotient((ambient.var(row, a) for row in plane for a in range(3)), mj)
                    plane_bar = tuple(map(project, plane))
                    preimage = field.rref((*j_bar, *plane_bar))
                    radical = field.rref(field.span_vector(row, action, len(normal))
                                         for row in preimage for action in actions)
                    assert contains(field, j_bar, radical)
                    actual_g = len(preimage) - len(radical)
                    assert actual_g == size + len(j_top) - len(tested)
                    assert (actual_g == size) == (radical == j_bar) == (len(tested) == len(j_top))
                    stats["planes"] += 1
                    stats["exact generator planes"] += actual_g == size
                    stats["extra generators"] += actual_g > size
    assert stats["exact generator planes"] and stats["extra generators"]
    assert stats["socle extending parent"]
    print(f"Exact generator plane test: {dict(stats)}")


def shift(term, axis, step=1):
    return tuple(value + step * (i == axis) for i, value in enumerate(term))


def downsets(variables, limit):
    zero = (0,) * variables
    current = {frozenset((zero,))}
    for size in range(1, limit + 1):
        yield from current
        if size == limit:
            break
        following = set()
        for shape in current:
            for term in shape:
                for axis in range(variables):
                    candidate = shift(term, axis)
                    if candidate not in shape and all(not value or shift(candidate, j, -1) in shape
                                                       for j, value in enumerate(candidate)):
                        following.add(shape | {candidate})
        current = following


@cache
def koszul_homology(wedges, variables, q):
    """Build the signed differential directly from the surviving wedges."""
    layers = tuple(tuple(mask for mask in wedges if mask.bit_count() == j) for j in range(variables + 1))
    ranks = [0]
    for j in range(1, variables + 1):
        rows = []
        for source in layers[j]:
            row = []
            for target in layers[j-1]:
                bit = source ^ target
                sign = -1 if (source & (bit - 1)).bit_count() % 2 else 1
                row.append(sign if bit.bit_count() == 1 and source & bit else 0)
            rows.append(tuple(row))
        ranks.append(rank(rows, q))
    ranks.append(0)
    betti = tuple(len(layer) - ranks[j] - ranks[j+1] for j, layer in enumerate(layers))
    assert min(betti) >= 0
    return betti


def check_edges(shape, variables):
    weight = Fraction(0)
    alive = defaultdict(Fraction, {(0,) * variables: Fraction(1)})
    exits = defaultdict(Fraction)
    for term in sorted(shape, key=sum):
        for i in range(variables):
            successor = shift(term, i)
            probability = alive[term] * Fraction(successor[i], sum(term) + variables)
            if successor in shape:
                alive[successor] += probability
            else:
                weight += Fraction(successor[i], sum(successor))
                exits[sum(successor)] += probability
    assert sum(exits.values()) == 1
    assert len(shape) == sum(comb(h + variables - 1, variables) * p for h, p in exits.items())
    assert weight == sum(comb(h + variables - 1, variables - 1) * p for h, p in exits.items())

    degrees = defaultdict(set)
    for term, mask in product(shape, range(1 << variables)):
        alpha = tuple(value + bool(mask & (1 << i)) for i, value in enumerate(term))
        degrees[alpha].add(mask)
    totals = {2: [0] * (variables + 1), 3: [0] * (variables + 1)}
    for alpha, wedges in degrees.items():
        cancellation = [Fraction(0) for _ in range(variables + 1)]
        if sum(alpha):
            for i, exponent in enumerate(alpha):
                if exponent:
                    bit = 1 << i
                    for mask in wedges:
                        if mask & bit and (mask ^ bit) not in wedges:
                            cancellation[mask.bit_count()] += Fraction(exponent, sum(alpha))
        for q, total in totals.items():
            betti = koszul_homology(tuple(sorted(wedges)), variables, q)
            for j in range(1, variables + 1):
                assert betti[j] <= cancellation[j], (alpha, j, q)
                total[j] += betti[j]
    for total in totals.values():
        assert all(total[j] <= comb(variables - 1, j - 1) * weight for j in range(1, variables + 1))
        bound, depth = interpolated_bounds(variables, 1, len(shape))
        split = all(sum(term) < depth for term in shape)
        for j in range(1, variables + 1):
            edge_bound = sum(exit_value(variables, j, h) * p for h, p in exits.items())
            assert total[j] <= edge_bound <= bound[j-1]
            assert (total[j] == bound[j-1]) == split
    return len(degrees), totals


def exit_value(variables, j, depth):
    if depth == 0:
        return 0
    return Fraction(comb(variables - 1, j - 1) * comb(depth + variables - 1, variables - 1) * depth,
                    depth + j - 1)


def interpolated_bounds(variables, frames, size):
    depth = 0
    while frames * comb(depth + variables, variables) <= size:
        depth += 1
    degrees = comb(depth + variables - 1, variables - 1)
    lower = frames * comb(depth + variables - 1, variables)
    fraction = Fraction(size - lower, frames * degrees)
    values = tuple(frames * ((1 - fraction) * exit_value(variables, j, depth)
                             + fraction * exit_value(variables, j, depth+1))
                   for j in range(1, variables + 1))
    return values, depth


def edge_checks():
    cases = multidegrees = 0
    for variables in (2, 3, 4):
        for shape in downsets(variables, 7):
            count, _ = check_edges(shape, variables)
            cases += 1
            multidegrees += count
        for d in range(2, 7):
            shape = frozenset(term for term in product(range(d), repeat=variables) if sum(term) < d)
            count, totals = check_edges(shape, variables)
            for total in totals.values():
                assert total[1:] == [comb(d+variables-1, d+j-1)*comb(d+j-2, j-1)
                                     for j in range(1, variables + 1)]
            cases += 1
            multidegrees += count
    print(f"Weighted edges and direct Koszul homology over F2/F3: {cases} staircases, {multidegrees} multidegrees")


def interpolation_checks():
    slopes = frame_sums = 0
    for variables in range(2, 9):
        for j in range(1, variables + 1):
            previous = None
            for depth in range(20):
                denominator = comb(depth + variables - 1, variables - 1)
                difference = exit_value(variables, j, depth+1) - exit_value(variables, j, depth)
                slope = Fraction(difference, denominator)
                assert slope > 0 and (previous is None or slope < previous)
                previous = slope
                slopes += 1
        for depths in product(range(6), repeat=3):
            size = sum(comb(d + variables - 1, variables) for d in depths)
            bound, lower = interpolated_bounds(variables, len(depths), size)
            consecutive = all(d in (lower, lower + 1) for d in depths)
            for j in range(1, variables + 1):
                total = sum(exit_value(variables, j, d) for d in depths)
                assert total <= bound[j-1] and (total == bound[j-1]) == consecutive
            frame_sums += 1
    print(f"Strict concavity and interpolation equality: {slopes} slopes, {frame_sums} sums of truncations")


def homogeneous_quotient_betti(ambient, ideal):
    """Rank the action on the actual quotient, graded by total degree."""
    field = ambient.field
    pivots = {field.pivot(row) for row in ideal}
    basis = tuple(i for i in range(ambient.width) if i not in pivots)
    actions = tuple(tuple(field.mod(ambient.var(ambient.units[i], a), ideal) for i in basis)
                    for a in range(3))
    layers = defaultdict(list)
    for i, mask in product(range(len(basis)), range(8)):
        j = mask.bit_count()
        degree = sum(ambient.terms[basis[i]][1:]) + j
        layers[degree, j].append((i, mask))
    result = [0] * 4
    for degree in {d for d, _ in layers}:
        ranks = [0]
        for j in range(1, 4):
            target = layers[degree, j-1]
            rows = []
            for i, mask in layers[degree, j]:
                row = []
                for other, rest in target:
                    bit = mask ^ rest
                    if bit.bit_count() != 1 or not mask & bit:
                        row.append(0)
                        continue
                    value = actions[bit.bit_length()-1][i][basis[other]]
                    row.append(field.neg[value] if (mask & (bit-1)).bit_count() % 2 else value)
                rows.append(tuple(row))
            ranks.append(len(field.rref(rows)))
        ranks.append(0)
        for j in range(4):
            result[j] += len(layers[degree, j]) - ranks[j] - ranks[j+1]
    assert min(result) >= 0
    return tuple(result)


def constant_layer_plane(ambient, plane, degree):
    field = ambient.field
    layer = tuple(term[1:] for term in ambient.terms if term[0] == 0 and sum(term[1:]) == degree)
    frames = 1 + max(term[0] for term in ambient.terms)
    support = field.rref(tuple(row[ambient.index[(pos, *term)]] for pos in range(frames))
                         for row in plane for term in layer)
    return len(plane) == len(layer) * len(support)


def layer_checks():
    rng = Random(609)
    stats = Counter()
    for q, depth in ((2, 1), (3, 1), (2, 2)):
        field = Field(q)
        ambient = Module(field, Truncation(depth), rank=2)
        layer = tuple(row for term, row in zip(ambient.terms, ambient.units, strict=True)
                      if sum(term[1:]) == depth)
        if q == 2 and depth == 1:
            planes = (space for size in range(len(layer) + 1) for space in field.subspaces(layer, size))
        else:
            prefix = ((), layer)
            diagonal = tuple(field.axpy(row, 1, ambient.units[ambient.index[(1, *term[1:])]])
                             for term, row in zip(ambient.terms, ambient.units, strict=True)
                             if term[0] == 0 and sum(term[1:]) == depth)
            random_planes = (field.rref(field.span_vector(tuple(rng.randrange(q) for _ in layer),
                                                          layer, ambient.width)
                                        for _ in range(size))
                             for size in range(1, len(layer)) for _ in range(8))
            planes = iter((*prefix, field.rref(diagonal), *random_planes))
        for plane in planes:
            n = ambient.colength(plane)
            bound, _ = interpolated_bounds(3, 2, n)
            numbers = homogeneous_quotient_betti(ambient, plane)
            constant = constant_layer_plane(ambient, plane, depth)
            for j, actual in enumerate(numbers[1:]):
                assert actual <= bound[j] and (actual == bound[j]) == constant, (q, depth, plane, numbers, bound)
            nonmonomial = any(sum(bool(x) for x in row) > 1 for row in plane)
            stats["layer planes"] += 1
            stats["nonmonomial planes"] += nonmonomial
            stats["equality planes"] += constant
            stats["nonmonomial equality planes"] += nonmonomial and constant
    assert stats["nonmonomial equality planes"] and stats["nonmonomial equality planes"] < stats["nonmonomial planes"]
    print(f"Exact bounds for two-position layer planes in three variables: {dict(stats)}")


def typical_examples():
    rng = Random(3540)
    stats = Counter()
    for q, depth in product((2, 3), (2, 3)):
        field = Field(q)
        ambient = Module(field, Truncation(depth))
        layer = tuple(row for term, row in zip(ambient.terms, ambient.units, strict=True) if sum(term[1:]) == depth)
        width = len(layer)
        fat = homogeneous_quotient_betti(ambient, layer)
        fat += (0,)
        for size in ((width // 3), (width // 2), (2 * width // 3)):
            selected = set()
            for _ in range(72):
                plane = field.rref(field.span_vector(tuple(rng.randrange(q) for _ in layer), layer, ambient.width)
                                   for _ in range(size))
                if len(plane) == size:
                    selected.add(plane)
            for plane in selected:
                numbers = homogeneous_quotient_betti(ambient, plane)
                tail = width - size
                # Exact finite prediction when the connecting ranks are
                # maximal, using the Betti table of the fat quotient.
                finite = tuple(max(0, fat[j] - comb(3, j-1)*tail)
                               + max(0, comb(3, j)*tail - fat[j+1]) for j in range(1, 4))
                assert all(actual >= expected for actual, expected in zip(numbers[1:], finite, strict=True))
                stats["sampled planes"] += 1
                if numbers[1:] == finite:
                    stats["maximal connecting ranks"] += 1
                    stats["high-s examples"] += numbers[3] == tail and 2*tail >= width
                    stats["high-g examples"] += numbers[1] == size and 2*size >= width
    assert stats["high-s examples"] and stats["high-g examples"]
    print(f"Finite fat-layer analogue of the typical table: {dict(stats)}")


if __name__ == "__main__":
    graph_checks()
    generator_plane_checks()
    edge_checks()
    interpolation_checks()
    layer_checks()
    typical_examples()
