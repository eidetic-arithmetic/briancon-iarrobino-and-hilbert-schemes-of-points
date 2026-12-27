"""Integer and finite-field checks for square-zero.tex.

Run leancap-run python3 -B research/local-algebras/checks/square_zero.py.
The integer profiles include some with f,g not realized by a single N.
"""

from itertools import product
from collections import Counter
from rank_updates import add, elementary, mul, rank, transpose, unit
from fixed_span import gaussian


def move(state, params):
    u, v, x, y, h, r, f, g, z = params
    I, J, C, D, c, d = state
    a = u - f
    b = v - g
    X = x - r + f
    Y = y - r + g
    L = z - c - d
    i = z - c + C
    j = z - d + D
    beta = I + i
    alpha = J + j
    w = h - r - beta - alpha
    assert min(I, J, C, D, c, d, L, w, X - I, Y - J, a - z - C, b - z - D) >= 0
    assert j <= f + i + c and alpha + w <= u
    gi = w + X - I
    gj = w + Y - J
    gC = w + X + a - b - C + j
    gD = w + Y + b - a - D + i
    gc = a - z - C + L
    gd = b - z - D + L
    grad = gi, gj, gC, gD, gc - gC, gd - gD

    def shifted(typ, tI=0, tJ=0, tC=0, tD=0, tc=0, td=0):
        dd = (tI, tJ, tC, tD, tc, td)
        dot = sum(a * b for a, b in zip(grad, dd))
        assert dot >= 0, (typ, state, params, dd, grad, dot)
        return tuple(a + b for a, b in zip(state, dd)), typ, dot

    if beta + w > v + max(0, h - u - v - r):
        assert alpha < u
        if w and J < Y:
            return shifted("wJ", tJ=1)
        if j == b:
            assert w == 0 and J < Y
            if I:
                return shifted("IJ", tI=-1, tJ=1)
            if L:
                return shifted("LJ", tJ=1, tc=1)
            return shifted("CJ", tC=-1, tJ=1)
        assert j < b
        if not I and not w:
            if d:
                return shifted("d-c", tc=1, td=-1)
            return shifted("CD", tC=-1, tD=1)
        tight = j == f + i + c
        blocked = D == b - z
        tI = min(0, w - 1 - int(tight))
        return shifted(
            ("w" if w else "I") + ("C" if tight else "") + ("L" if blocked else "D"),
            tI=tI,
            tC=int(tight),
            tD=int(not blocked),
            td=-int(blocked),
        )
    if i > g + j + d + 1 + max(0, h - u - v - r):
        assert D < b - z and C >= 2
        if w:
            return shifted("wD2", tD=1)
        if alpha < u:
            return shifted("CD2", tC=-1, tD=1)
        return shifted("JD2", tJ=-1, tD=1)
    return None


def exponent(state, params):
    u, v, x, y, h, r, f, g, z = params
    I, J, C, D, c, d = state
    a = u - f
    b = v - g
    X = x - r + f
    Y = y - r + g
    L = z - c - d
    i = z - c + C
    j = z - d + D
    beta = I + i
    alpha = J + j
    w = h - r - beta - alpha
    e = (h - r) * (beta + alpha) - beta * alpha + beta * (X - I) + alpha * (Y - J)
    e += (
        i * (a - b - i + j)
        + j * (b - a - j)
        - (a - i - c) * (z - c)
        - (z - d) * (b - j)
        + L * d
    )
    # Cross-check count using unsimplified expression.
    K = (a - i - c) * (i + c - z) + c * (z - c) + c * (i + c - z)
    H = L * d + (j - z + d) * (b - j)
    fe = h * (r + beta) + (h - r - beta) * (r + alpha)
    ext = beta * (X - I) + alpha * (Y - J)
    completion = h * (u + v) - v * (f + i) - u * (g + j) + (f + i) * (g + j)
    constant = h * (2 * r + u + v) - r * r - v * f - u * g + f * g
    assert K + H + fe + ext + completion == constant + e
    return e


def generator(limit):
    for m in range(1, limit + 1):
        for n in range(1, m + 1):
            for u, v in product(range(n // 2 + 1), range(m // 2 + 1)):
                x = n - 2 * u
                y = m - 2 * v
                for r in range(min(u + x, v + y) + 1):
                    for f in range(max(0, r - x), min(u, r) + 1):
                        for g in range(max(0, r - y), min(v, r) + 1):
                            for z in range(min(u - f, v - g) + 1):
                                a = u - f
                                b = v - g
                                X = x - r + f
                                Y = y - r + g
                                for I, J, C, D in product(
                                    range(X + 1),
                                    range(Y + 1),
                                    range(a - z + 1),
                                    range(b - z + 1),
                                ):
                                    for c in range(z + 1):
                                        for d in range(z - c + 1):
                                            i = z - c + C
                                            j = z - d + D
                                            if j > f + i + c:
                                                continue
                                            beta = I + i
                                            alpha = J + j
                                            for h in range(
                                                r + beta + alpha, min(n, r + beta + u) + 1
                                            ):
                                                yield (
                                                    (I, J, C, D, c, d),
                                                    (u, v, x, y, h, r, f, g, z),
                                                )


def run(limit):
    steps = Counter()
    losses = Counter()
    count = 0
    for state, params in generator(limit):
        count += 1
        shifted = move(state, params)
        if shifted is None:
            continue
        base = exponent(state, params)
        length = 0
        while shifted:
            after, typ, dot = shifted
            back = tuple(2 * x - y for x, y in zip(state, after, strict=True))
            # Test the derivative independently by the symmetric difference.
            assert exponent(after, params) - exponent(back, params) == 2 * dot
            loss = exponent(state, params) - exponent(after, params)
            steps[typ] += 1
            losses[typ] = max(losses.get(typ, -100000), loss)
            assert loss <= 10
            length += 1
            assert length <= 2 * params[4]
            state = after
            shifted = move(state, params)
        assert exponent(state, params) >= base - 20 * params[4]
    print(limit, count, steps, losses, flush=True)


def blocks(A, B, C, D):
    return tuple(x + y for x, y in zip(A + C, B + D, strict=True))


def flatten(matrices):
    return tuple(x for a in matrices for row in a for x in row)


def negative(q, A):
    return tuple(tuple(-x % q for x in row) for row in A)


def triple(q, a):
    I = unit(a)
    O = ((0,) * a,) * a
    P = blocks(O, I, O, O)
    R = tuple(tuple(int(i + 1 == j and i % 2 == 0) for j in range(a)) for i in range(a))
    T = tuple(tuple(int((i + 1) % a == j) for j in range(a)) for i in range(a))
    U, V = blocks(R, I, O, O), blocks(O, T, I, O)

    def equation(G):
        return add(
            q,
            G,
            negative(q, mul(q, mul(q, U, G), V)),
            negative(q, mul(q, mul(q, transpose(P), G), P)),
        )

    full = list(elementary(2 * a, 2 * a))
    assert rank(q, [flatten([equation(G)]) for G in full]) == 3 * a * a
    basis = [blocks(C, mul(q, mul(q, R, C), T), O, C) for C in elementary(a, a)]
    assert all(not any(flatten([equation(G)])) for G in basis)
    assert all(mul(q, P, G) == mul(q, G, P) for G in basis)
    assert rank(q, [flatten([mul(q, P, G)]) for G in basis]) == a * a
    assert set(rank(q, G) for G in basis) == {2, 3}
    # Determine the entire intertwining algebra by solving its equations.
    left = [flatten(mul(q, H, G) for G in basis) for H in full]
    right = [flatten(mul(q, G, H) for G in basis) for H in full]
    assert rank(q, left + right) == 8 * a * a - 2
    print(
        "triple",
        q,
        a,
        "dual dimension",
        len(basis),
        "commuting pairs dimension",
        2,
        flush=True,
    )


def monic(n, modulus, r):
    size = 1 << n

    def multiply(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a >= size:
                a ^= modulus
        return c

    # Directly verify that this modulus gives the indicated field.
    elements = range(size)
    table = [[multiply(a, b) for b in elements] for a in elements]
    assert all(len(set(table[a])) == size for a in range(1, size))
    powers = [list(elements)]
    for _ in range(r):
        powers.append([table[x][x] for x in powers[-1]])
    for leading in (0, 1):
        kernels = set()
        for coeffs in product(elements, repeat=r):
            roots = []
            for x in elements:
                z = powers[-1][x] if leading else 0
                for i, a in enumerate(coeffs):
                    z ^= table[a][powers[i][x]]
                if not z:
                    roots.append(x)
            if len(roots) >= 2**r:
                assert len(roots) == (2**r if leading else size)
                assert tuple(roots) not in kernels
                kernels.add(tuple(roots))
        assert len(kernels) == (gaussian(2, n, r) if leading else 1)
    print("degree", n, "kernel dimension", r, "monic count", len(kernels), flush=True)


if __name__ == "__main__":
    for p in (2, 3, 5):
        for a in (2, 3, 4):
            triple(p, a)
    monic(3, 0b1011, 1)
    monic(4, 0b10011, 2)
    monic(5, 0b100101, 3)
    run(12)
