"""First witnesses on marked binary cells, with high and band records."""
from itertools import combinations, product
from math import comb
from joint_survival import span, sumxor, gaussian


def minor(x, rows, cols):
    mask = sum(1 << i for i in rows)
    return int(len(span(x[j] & mask for j in cols)) == len(cols))


def add(x, y):
    return tuple(i ^ j for i, j in zip(x, y))


def encode(B, path, violation, diameter):
    used, first, basis = set(), {}, {}
    c = max(map(violation, path))
    for time, step in enumerate(path):
        for x in B:
            vals = [add(add(x, y), step) for y in B]
            for rows in combinations(range(3), 2):
                for cols in combinations(range(3), 2):
                    fn = sum(minor(v, rows, cols) << i for i, v in enumerate(vals))
                    u = fn
                    while u and u.bit_length() in basis:
                        u ^= basis[u.bit_length()]
                    if not u:
                        continue
                    pos = len(basis)
                    basis[u.bit_length()] = u
                    for i, y in enumerate(B):
                        if not (fn >> i & 1) or y in first:
                            continue
                        p = path[max(0, time-1)]
                        record = add(add(x, p), y)
                        rank = len(span(record))
                        assert record[2] < 4 and add(add(x, p), record) == y
                        if time:
                            assert rank == 1 and violation(record) <= c
                        else:
                            assert not diameter and rank == 2 and not violation(record)
                        assert (pos, record) not in used
                        used.add((pos, record))
                        first[y] = int(time == 0)
    assert len(basis) <= comb(6, 3) and len(first) == len(B)
    return len(first)-sum(first.values()), sum(first.values())


if __name__ == '__main__':
    # Fix the (3,3) entry of a rank-one matrix to 1. Mark lines on either side.
    A = [x for x in product(range(8), repeat=3) if x[2] >= 4 and len(span(x)) == 1]
    path = [(0, 0, 0), (1, 0, 0), (1, 2, 0)]
    total_low = total_high = 0
    for j, l in product(range(2), repeat=2):
        num = 0
        for R, D in product(range(1, 8) if j else [0], range(1, 8) if l else [0]):
            def violation(x):
                return int(bool(sumxor(v for i, v in enumerate(x) if R >> i & 1))) + int(
                    any((v & D).bit_count() % 2 for v in x))
            B = [x for x in A if not violation(x)]
            num += len(B)
            if not B:
                continue
            low, high = encode(B, path, violation, False)
            total_low += low
            total_high += high
            cluster = [x for x in B if x[2] == B[0][2]]
            low, high = encode(cluster, path, violation, True)
            total_low += low
            assert not high
        assert num == len(A)*gaussian(2, j)*gaussian(2, l)
    assert total_low and total_high
    print(total_low, 'band records and', total_high, 'high records including repeated marks')
