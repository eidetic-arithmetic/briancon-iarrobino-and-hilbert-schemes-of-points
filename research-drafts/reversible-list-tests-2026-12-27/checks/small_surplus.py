"""Replay small-surplus.tex with
leancap-run python3 -B research/local-algebras/checks/small_surplus.py

The algebra in the finite module check has basis 1,A,B,AB, with A²=B²=BA=0.
Use every strictly upper triangular binary action of A and B in dimension 4.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product

from fixed_span import gaussian
from graph_blocks import binary_subspaces, graph_weight


def numerical():
    paid = prices = comparisons = 0
    for q, p, mu in product((2, 3, 5), range(1, 7), range(1, 16)):
        for r in range(mu+1):
            w = (p*p-1)*r
            for v in range(min(w, mu-r)+1):
                assert 4*p*p*v*(w-v) <= (p*p-1)**2*mu**2
        for t in range((mu+p-1)//p, p*mu+1):
            assert 4*p*(p*t-mu)*(p*mu-t) <= (p*p-1)**2*mu**2
            for s in range(mu, min(p*t, mu+6)+1):
                for i in range((t+p-1)//p, s+1):
                    price = (p*t-s)*(s-i)-(p*t-mu+1)*(s-mu-max(0, i-mu))
                    assert p*price <= (p*t-mu)*(p*mu-t)
                    comparisons += 1
    for p, a in product(range(2, 8), range(13)):
        for r in range(a+1):
            for j in range(a-r+1):
                for w in {p, (p*p-1)*r}:
                    ell = min(a-r-j, w)
                    for z in range(1, ell+1):
                        # Twice the cost after the length tilt.
                        value = 2*(w-ell)*z-(p*p-1)*(a*a-(a-z)**2)-2*(p+4)*z
                        assert value <= -2*(4+(p*p-1)*j)*z
                        paid += 1
    for q, y, b in product((2, 3, 4, 5), range(11), range(11)):
        for d, t in product(range(b+1, b+9), range(b+1)):
            mu, k = d-b, y-d+t
            for j in range(y+1):
                price = graph_weight(q, y, t, j, b, d)
                if j > d-t:
                    assert not price
                else:
                    low = Fraction(q)**(b*k-max(k, 0)*max(0, j-mu))
                    assert low <= price <= 8*low
                prices += 1
    assert graph_weight(2, 3, 1, 3, 4, 5) == Fraction(1, 16)
    print("Length tilt, relation marks and prices", paid, comparisons, prices)


def blocks():
    # All translates, even those not arising as module relations.
    examples = severe = 0
    for m,n in ((2,2), (2,3), (3,2)):
        def rank(v):
            span = {0}
            for j in range(n):
                x = (v >> (m*j)) & ((1 << m)-1)
                span |= {a ^ x for a in span}
            return len(span).bit_length()-1
        ranks = list(map(rank, range(1 << (m*n))))
        for space in binary_subspaces(m*n):
            center = Counter(ranks[x] for x in space)
            visited = set()
            for v in range(len(ranks)):
                if v in visited:
                    continue
                coset = {v^x for x in space}
                visited.update(coset)
                shift = Counter(ranks[x] for x in coset)
                for h in range(n+1):
                    bound = sum(gaussian(2,n-i,n-h)*c for i,c in center.items() if i <= h)
                    assert shift[h] <= bound
                    severe += shift[h] > center[h]
                    examples += 1
    print("Exact affine inequalities and exact increases", examples, severe)
    assert severe


N = 4
V = list(range(1 << N))
ZERO = (0,)*len(V)
SUB = list(map(frozenset, binary_subspaces(N)))


def dim(s):
    return len(s).bit_length()-1


@cache
def join(s,t):
    return frozenset(i^j for i in s for j in t)


@cache
def table(rows):
    out = [0]
    for r in rows:
        out += [z^r for z in out]
    return tuple(out)


def actions():
    pool = list(map(table, product(*(range(1 << i) for i in range(N)))))
    def compose(A,B):
        return tuple(A[x] for x in B)
    for A,B in product(pool, repeat=2):
        if compose(A,A) == compose(B,B) == compose(B,A) == ZERO:
            yield A,B,compose(A,B)


def diagonal(A, cuts):
    base = 0
    rows = []
    for i in range(N):
        if (1 << i) & cuts:
            base = i
        rows.append((A[1 << i] >> base) << base)
    return table(tuple(rows))


@cache
def modules(action):
    # Count ordinary submodules independently of the list recurrence.
    result = {}
    for s in SUB:
        if all(A[i] in s for i in s for A in action):
            rad = frozenset({0})
            for A in action:
                rad = join(rad, frozenset(A[i] for i in s))
            result[s] = dim(s)-dim(rad)
    return result


@cache
def lists(action, b):
    result = Counter()
    if not b:
        return Counter({frozenset({0}): 1})
    for v in V:
        cyclic = frozenset({0, v})
        for A in action:
            cyclic = join(cyclic, frozenset({0,A[v]}))
        for s, count in lists(action, b-1).items():
            result[join(s, cyclic)] += count
    return result


@cache
def counts(action, b):
    n = modules(action)
    f = lists(action, b)
    assert sum(f.values()) == len(V)**b
    assert set(f) == {s for s,g in n.items() if g <= b}
    lengths, weighted = Counter(), Counter()
    for s,c in f.items():
        assert 2**(dim(s)*b) <= 4*c <= 4*2**(dim(s)*b)
        lengths[dim(s)] += c
        weighted[dim(s)] += 2**(dim(s)*b)
    return lengths, weighted


def flags():
    triples = nonsquare = comparisons = strict = 0
    for action in actions():
        triples += 1
        nonsquare += action[2] != ZERO
        for cuts in range(2,1 << N,2):
            split = tuple(diagonal(A, cuts) for A in action)
            assert tuple(split[0][x] for x in split[1]) == split[2]
            for b in range(N+1):
                a,x = counts(action,b)
                c,y = counts(split,b)
                before = after = left = right = 0
                for e in range(N+1):
                    mu = max(0,e-b)
                    before += x[e]
                    after += y[e]
                    if e <= b:
                        assert x[e] <= y[e]
                    strict += a[e] > c[e]
                    # P(a)=4a²+7a for p=3. Scale all terms at the largest index.
                    factor = 2**(4*(N*N-mu*mu)+7*(N-mu))
                    left += a[e]*factor
                    right += c[e]*factor
                    assert left <= 4*16**mu*right
                    assert before <= 16**mu * 2**(4*mu**2+7*mu) * after
                    comparisons += 1
    print("Actions, nonzero AB, flag budgets, exact list decreases",
          triples, nonsquare, comparisons, strict)
    assert nonsquare and strict


def slots():
    tests = short = 0
    zero = frozenset({0})
    for action in actions():
        if action[2] == ZERO:
            continue
        # Explicit list enumeration with and without k-linear independence.
        for b in range(4):
            frames = Counter()
            for xs in product(V, repeat=b):
                linear = zero
                for x in xs:
                    linear = join(linear, frozenset({0,x}))
                if dim(linear) < b:
                    continue
                s = linear
                for A in action:
                    s = join(s, frozenset(A[x] for x in linear))
                frames[s] += 1
            for W in modules(action):
                all_lists, good = Counter(), Counter()
                for s,n in lists(action,b).items():
                    D = join(W,s)
                    all_lists[D] += n
                    good[D] += frames[s]
                for D,n in all_lists.items():
                    if dim(D) >= b:
                        assert 4*good[D] >= len(D)**b
                    else:
                        short += 1
                for t in range(b,N+1):
                    a = sum(n for D,n in all_lists.items() if dim(D) <= t)
                    c = sum(n for D,n in good.items() if dim(D) <= t)
                    assert a <= 8*c
                    tests += 1
    assert short
    print("Independent replacements and short groups", tests, short)


def heads():
    # Here J/J² has basis B,A and left multiplication by A reads off
    # the coefficient of B. Test every kernel H of the form ker(A|R_*),
    # which bounds the head dimension of every submodule of R_*.
    checked = 0
    for action in actions():
        A,B,C = action
        if C == ZERO:
            continue
        for U in modules(action):
            soc = frozenset(x for x in U if not (A[x] or B[x]))
            rad = join(frozenset(A[x] for x in U), frozenset(B[x] for x in U))
            assert frozenset(C[x] for x in U) <= rad
            base = join(soc, rad)
            r = dim(rad)
            g = dim(U)-dim(base)
            for G in SUB:
                if dim(G) != g or join(base,G) != U:
                    continue
                # The relation evaluation on the A,AB summands has kernel
                # of dimension 2g - dim(AG + ABG).
                assert join(frozenset(A[x] for x in G),
                            join(frozenset(B[x] for x in G),
                                 frozenset(C[x] for x in G))) == rad
                k = 2*g-dim(join(frozenset(A[x] for x in G), frozenset(C[x] for x in G)))
                assert k <= g+r <= 3*r
                checked += 1
    print("Relation kernel tests on active complements", checked)
    assert checked


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("keep assertions enabled")
    numerical()
    blocks()
    flags()
    slots()
    heads()
