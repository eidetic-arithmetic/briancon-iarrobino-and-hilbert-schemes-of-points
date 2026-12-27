"""Exact finite checks for off-diagonal.tex.

leancap-run python3 -B research/local-algebras/checks/off_diagonal.py
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product

from fixed_span import gaussian
from rank_updates import mv, rank, transpose, vectors
from span_loss import planes


def transversality(q, h):
    """Tabulate GL orbits of ordered subspace pairs by vector sets."""
    spaces = []
    for d in range(h+1):
        for P in planes(q, h, d):
            columns = transpose(P)
            # Vector sets are bit masks, with the zero vector at bit zero.
            mask = 0
            for v in vectors(q, d):
                index = sum(x*q**i for i, x in enumerate(mv(q, columns, v)))
                mask |= 1 << index
            assert mask.bit_count() == q**d
            spaces.append((d, mask))
    assert len(set(spaces)) == len(spaces) == sum(gaussian(q, h, d) for d in range(h+1))
    dims = {q**i: i for i in range(h+1)}
    orbit, reps = Counter(), {}
    types = []
    for a, X in spaces:
        row = []
        for b, Y in spaces:
            key = a, b, dims[(X & Y).bit_count()]
            orbit[key] += 1
            reps[key] = ((a, X), (b, Y))
            row.append(key)
        types.append(row)
    for (a, b, j), count in orbit.items():
        assert count == (gaussian(q, h, a)*gaussian(q, a, j)*gaussian(q, h-a, b-j)
                         * q**((a-j)*(b-j)))

    def allowed(d, mask):
        return [i for i, (a, X) in enumerate(spaces)
                if dims[(X & mask).bit_count()] == max(0, a+d-h)]

    worst = Fraction(1)
    for L, J in reps.values():
        first, second = allowed(*L), allowed(*J)
        good = Counter(types[i][j] for i in first for j in second)
        for key, count in orbit.items():
            worst = min(worst, Fraction(good[key], count))
    assert worst > Fraction(1, 16)
    print(f"q={q}, h={h}, {len(reps)**2} pairs of orbits, minimum {worst}", flush=True)


def profiles(size):
    """All dimensions up to size, including zero-width rectangles and ties."""
    stats = Counter()
    blocks = [(m, n, j) for m, n in product(range(size+1), repeat=2)
              if m+n for j in range(min(m, n)+1)]
    for h in range(1, 3*size+1):
        # Drop the terms independent of b.
        opts = {(m, n, j): [(b, b*(n-m+h+j-b), min(m, h-b+j))
                            for b in range(j, min(h, n)+1)]
                for m, n, j in blocks if j <= h}
        for t in (2, 3):
            for profile in combinations_with_replacement(opts, t):
                M = sum(m for m, n, j in profile)
                N = sum(n for m, n, j in profile)
                if M < N or N < h or max(m+n for m, n, j in profile) > M+N-h:
                    continue
                best, winners = None, []
                for point in product(*(opts[b] for b in profile)):
                    B = sum(b for b, f, a in point)
                    if B < h:
                        continue
                    score = (sum(f for b, f, a in point), -B)
                    if best is None or score > best:
                        best, winners = score, [point]
                    elif score == best:
                        winners.append(point)
                assert winners
                stats['tight' if -best[1] == h else 'slack'] += 1
                stats['ties'] += len(winners) > 1
                for winner in winners:
                    assert sum(a for b, f, a in winner) >= h
                    for (m, n, j), (b, f, a) in zip(profile, winner):
                        if -best[1] == h:
                            assert b <= M-m+j
                        else:
                            lower = min(2*m, 2*h, max(0, h+m-n))
                            assert 2*a >= lower
                            assert lower == 2*h or lower >= m-n+min(h, m+n)
    print("optimal rank profiles", dict(stats), flush=True)


def completions():
    """Check the dominant-block lemma, including h=m'+n'."""
    checks = 0
    for m, n in ((2, 3), (3, 3), (4, 4), (4, 5)):
        for h in range(2, min(m, n)+2):
            previous = None
            for r in range(min(m, n)+1):
                A = tuple(tuple(int(i == j < r) for j in range(n)) for i in range(m))
                counts = [0, 0]
                for X, Y, B in product(vectors(2, m), vectors(2, n), (0, 1)):
                    matrix = tuple(row+(x,) for row, x in zip(A, X)) + (Y+(B,),)
                    counts[B] += rank(2, matrix) <= h
                if previous is not None:
                    assert sum(counts) <= previous
                previous = sum(counts)
                assert all(previous <= 8*c <= 512*previous for c in counts)
                checks += 2
    print(f"{checks} completion comparisons", flush=True)


def coupled():
    """All binary cosets with diagonal constraints on 2 by 2 blocks
    for two choices of Psi. Classify all matrices into the 16 cosets.
    """
    for mixed in (False, True):
        hist = defaultdict(Counter)
        for row in vectors(2, 16):
            matrix = tuple(row[i:i+4] for i in range(0, 16, 4))
            a, b, c, d = row[0], row[1], row[4], row[5]
            if mixed:
                d ^= a
            key = a ^ row[10], b ^ row[11], c ^ row[14], d ^ row[15]
            hist[key][rank(2, matrix)] += 1
        assert len(hist) == 16 and all(sum(H.values()) == 2**12 for H in hist.values())
        center = hist[(0,)*4]
        ratios = [Fraction(sum(H[j] for j in range(h+1)), center[h])
                  for h in range(5) for H in hist.values()]
        assert max(ratios) <= 2**36
        print(f"coupled diagonal test, mixed={mixed}, largest ball/shell {max(ratios)}")


if __name__ == '__main__':
    completions()
    for q, limit in ((2, 5), (3, 4), (5, 3)):
        for h in range(1, limit+1):
            transversality(q, h)
    profiles(5)
    coupled()
