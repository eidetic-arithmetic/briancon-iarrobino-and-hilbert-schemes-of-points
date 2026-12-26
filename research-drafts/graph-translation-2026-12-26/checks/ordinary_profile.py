"""Replay ordinary-profile.tex with integer arithmetic.

Run from the root with
leancap-run python3 -B research/local-algebras/checks/ordinary_profile.py
"""
from collections import Counter
from fractions import Fraction
from itertools import product

from span_loss import planes, row_space


# A unit of length is 24, to include half-, third-, fourth- and eighth-units.
U = 24


def G(n, y, t, p):
    return U*(n*t+y*p)-(t+p)**2


def optimum(n, y, b, e):
    low = max(0, (e-y)*U, (e-b)*8)
    high = min(n, b, e)*U
    assert low <= high
    t0 = (n+y)*3+(e-y)*12
    t = min(high, max(low, t0))
    return G(n, y, t, (y-e)*U+t), t, t0


def budgets(n, y, b):
    return range(min(n+y, b+y, b+3*min(n, b))+1)


def endpoints(limit):
    checked = Counter()
    for n, y in product(range(limit+1), repeat=2):
        a, c = 6*(n+y), 12*(n-y)
        for b in range(n+y+2):
            last = -1
            for e in budgets(n, y, b):
                best, tau, t0 = optimum(n, y, b, e)
                assert best+b*e*U**2 >= last
                last = best+b*e*U**2
                if tau == t0:
                    case = "stationary"
                elif tau < t0:
                    case = "upper endpoint"
                elif tau == max(0, e-y)*U:
                    case = "bottom"
                else:
                    case = "generators"
                    assert tau == (e-b)*8 and tau <= a
                checked[case] += 1
                t = tau//U
                e1 = min(e, b+3*t)
                assert 0 <= e-e1 <= 2
                assert 0 <= t <= min(b, n, e1) and e1-t <= y
                assert abs(best-G(n, y, U*t, U*(y-e1+t))) <= 16*(n+y)*U**2
                first = max((e-b+2)//3, e-y, 0)
                for t in range(first, min(n, b, e)+1):
                    p = y-e+t
                    T, P = t*U, p*U
                    value = G(n, y, T, P)
                    assert value <= best
                    if case == "stationary":
                        assert best == a*a + c*(T-P)
                    elif case == "upper endpoint":
                        assert T+P <= a
                        assert (2*T+a <= U*y) or (2*P+a <= U*n)
                    elif case == "bottom":
                        assert abs(T-P) >= a
                        assert best == a*a+c*(T-P)-(abs(T-P)-a)**2
                    else:
                        eps, mark = T-tau, a-tau
                        assert 0 <= mark <= P
                        r = U*(e-b)  # smallest permissible rank
                        assert 3*T-r == 3*eps
                        # Charge the movable mark, then restore the actual bottom.
                        paid = a*a + c*(T-mark)-mark*(U*y-r+T-mark)+(U*e-r)*P
                        assert paid == value+eps**2+(P-mark)*(3*T-r)
                        assert paid <= best
                    # The cost of large frame defect agrees with the difference
                    # between the target and the virtual full-bottom exponent.
                    s = e-t
                    if s < 3*t and t >= p:
                        threshold = p*(n-t+p-(3*t-s))
                        assert threshold == p*(n+y-4*t)
                        assert value == U**2*((t-p)*(n-t+p)+threshold)
    print("Optimal profiles by case", dict(checked))


def random_sign(limit):
    checked = 0
    for i, j, k, l in product(range(limit+1), repeat=4):
        r, z = i+j, k+l
        if r < z:
            continue
        h, g = i-j, l-k
        Q = z*z+abs(h)*(r-z)+h*h+g*g-3*h*g
        assert Q >= (abs(h)-z)**2 + (h-g)**2
        # Maximize successively at u=min(i,j), u+v=2w-r-z
        # and w=z. This verifies the polynomial identity at the vertex.
        for w in (z-1, z, z+1):
            u = min(i, j)
            v = 2*w-r-z-u
            F = -w*w+u*r+v*z-i*i-j*j-k*k-l*l+3*(i*l+j*k)
            assert 2*F == -2*(w-z)**2-Q <= 0
            checked += 1
    print(f"Rectangular profile inequalities {checked:,}")


def annihilates(x, w, matrices):
    """The split bilinear form in two summands of equal size."""
    total = 0
    n, y = len(x)//2, len(w)//2
    for i, rows in enumerate(matrices):
        for j, row in enumerate(rows):
            total += w[i*y+j]*sum(a*b for a, b in zip(row, x[i*n:i*n+n]))
    return not (total % 2)


def random_split(n, y):
    top = [(t, c) for t in range(2*n+1) for c in planes(2, 2*n, t)]
    bot = [(p, d) for p in range(2*y+1) for d in planes(2, 2*y, p)]
    arrows = [tuple(data[i*n:i*n+n] for i in range(y))
              for data in product(range(2), repeat=n*y)]
    for t, C in top:
        i = t-len(row_space([v[n:] for v in C], 2, n))
        j = t-len(row_space([v[:n] for v in C], 2, n))
        for p, D in bot:
            k = p-len(row_space([w[y:] for w in D], 2, y))
            l = p-len(row_space([w[:y] for w in D], 2, y))
            count = sum(all(annihilates(v, w, a) for v in C for w in D)
                        for a in product(arrows, repeat=2))
            assert count == 2**(2*n*y-(t*p-i*l-j*k))
    print(f"Split bilinear tests at {(n, y)} on {len(top)*len(bot):,} pairs of planes.")


def direct_profiles(n, y):
    """Enumerate all subspaces and every binary arrow system in these sizes."""
    N = n+y
    cap = [dict() for _ in range(N+1)]
    for b in range(N+1):
        for e in budgets(n, y, b):
            val, _, _ = optimum(n, y, b, e)
            cap[b][e] = val//U**2
    spaces = [(e, tuple(tuple(v) for v in E),
               len(row_space([v[:n] for v in E], 2, n)))
              for e in range(N+1) for E in planes(2, N, e)]
    types = Counter()
    for flat in product(range(2), repeat=3*n*y):
        def image(i, vector):
            return (0,)*n + tuple(sum(flat[(i*y+j)*n+h]*vector[h] for h in range(n)) % 2
                                  for j in range(y))
        maps = {u: [image(i, u) for i in range(3)] for u in product(range(2), repeat=n)}
        by_type = Counter()
        for e, E, t in spaces:
            rows = [row for v in E for row in maps[v[:n]]]
            radical = row_space(rows, 2, N)
            if len(row_space(E+radical, 2, N)) == e:
                by_type[e, e-len(radical), t] += 1
        types[tuple(sorted(by_type.items()))] += 1
    assert sum(types.values()) == 2**(3*n*y)
    for typ in types:
        ordinary = Counter()
        for (e, mu, t), count in typ:
            ordinary[t, y-e+t] += count
        # Round every tilted length weight up to the next integral power.
        tilted = sum(count*Fraction(2)**(((y-n)*(t-p)+1)//2)
                     for (t, p), count in ordinary.items())
        for b in range(N+1):
            weighted = Fraction(0)
            for e in range(N+1):
                exact = sum(count for (size, mu, t), count in typ if size == e and mu <= b)
                weighted = weighted/2**b + exact
                if e not in cap[b]:
                    assert exact == 0
                    continue
                val = cap[b][e]
                assert weighted >= Fraction(2)**(val-N)
                assert exact <= tilted*Fraction(2)**(val-(N*N//16)+N)
    print(f"All {sum(types.values()):,} binary triples at {(n, y)} give {len(types)} count tables.")


if __name__ == "__main__":
    endpoints(24)
    random_sign(20)
    for pair in ((1, 1), (2, 1), (1, 2)):
        random_split(*pair)
    for pair in ((0, 4), (4, 0), (1, 3), (3, 1), (2, 2)):
        direct_profiles(*pair)
