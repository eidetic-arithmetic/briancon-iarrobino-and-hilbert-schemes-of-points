"""Binary replay of the two stopping rules and the translated ball charge."""
from itertools import combinations, product
from joint_survival import span


def add(x, y):
    return tuple(i ^ j for i, j in zip(x, y))


def rank(x):
    return len(span(x))


def diagonal(bits, last=0):
    return tuple(int(b) << i for i, b in enumerate(bits)) + (last,)


def linear_hull(generators):
    space = {zero}
    for x in generators:
        space |= {add(x, y) for y in space}
    return space


def minor(x, rows, cols):
    mask = sum(1 << i for i in rows)
    return int(len(span(x[j] & mask for j in cols)) == len(cols))


def walk():
    # A closed walk in the parent through every reachable point.
    tour = [zero]
    seen = {zero}

    def visit(x):
        for jump in generators:
            y = add(x, jump)
            if y not in seen:
                tour.append(y)
                seen.add(y)
                visit(y)
                tour.append(x)

    visit(zero)
    assert seen == E and all(rank(add(x, y)) <= 2 for x, y in zip(tour, tour[1:]))
    return tour


def charge(center, successes, tour):
    ball = [y for y in successes if rank(add(center, y)) <= 3]
    basis, paid = {}, set()
    for time, step in enumerate(tour):
        values = [add(add(step, center), y) for y in ball]
        for rows, cols in product(combinations(range(5), 4), combinations(range(6), 4)):
            f = sum(minor(x, rows, cols) << i for i, x in enumerate(values))
            v = f
            while v and v.bit_length() in basis:
                v ^= basis[v.bit_length()]
            if not v:
                continue
            basis[v.bit_length()] = v
            for i, y in enumerate(ball):
                if y in paid or not (f >> i & 1):
                    continue
                assert time > 0
                previous = add(tour[time-1], center)
                record = add(previous, y)
                assert record in E and 2 <= rank(record) <= 3
                assert add(previous, record) == y
                paid.add(y)
        if len(paid) == len(ball):
            break
    assert paid == set(ball)
    return len(paid)


if __name__ == "__main__":
    zero = (0,) * 6
    generators = [diagonal("11000"), diagonal("00110"),
                  diagonal("10100", 1), diagonal("00001", 1)]
    E = linear_hull(generators)
    marked = {x for x in E if not x[-1]}
    P = linear_hull(x for x in marked if rank(x) <= 2)
    d = diagonal("10101")
    hits = {x for x in marked if rank(x) == 3}
    assert len(E) == 16 and len(marked) == 8 and len(P) == len(hits) == 4
    assert max(map(rank, P)) == 4 and hits == {add(d, p) for p in P}
    assert max(rank(add(x, y)) for x, y in combinations(hits, 2)) == 4
    assert all(add(x, y) in P for x, y in product(hits, repeat=2))
    tour = walk()
    assert all(max(rank(add(x, p)) for p in tour) > 3 for x in E)
    # Check every marked center in each distinct diagonal translate.
    cosets = {frozenset(add(x, diagonal(bits)) for x in marked)
              for bits in product("01", repeat=5)}
    n = 0
    for coset in cosets:
        successes = {x for x in coset if rank(x) == 3}
        for x in coset:
            n += charge(x, successes, tour)
            assert all(rank(add(add(x, d), y)) <= 3 for y in successes if add(x, y) in P)
    print(len(cosets), "diagonal translates,", n, "translated ball records checked")
