"""Binary tests for whole-list survival. No third-party packages."""
from itertools import product
from random import Random
from math import prod

def span(rows):
    b = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in b:
                b[j] = x
                break
            x ^= b[j]
    return tuple(b.values())

def restrict(rows, kernel):
    # Images of a basis of the kernel, by simultaneous column reduction.
    piv, out = {}, []
    for x, y in zip(kernel, rows):
        while x and x.bit_length() in piv:
            a, b = piv[x.bit_length()]
            x, y = x ^ a, y ^ b
        if x:
            piv[x.bit_length()] = x, y
        else:
            out.append(y)
    return out

def table(cols):
    return [tuple(sumxor(col[i] for j, col in enumerate(cols) if x >> j & 1)
                  for i in range(3)) for x in range(1 << len(cols))]

def sumxor(xs):
    v = 0
    for x in xs:
        v ^= x
    return v

def gaussian(n, j):
    if j == 0:
        return 1
    if j > n:
        return 0
    return gaussian(n-1, j-1) + (1 << j) * gaussian(n-1, j)

def counts(R, S, Z, g, d, m):
    # First top coordinate of S supplies y. Last list slot supplies lambda.
    P = span(S[0])
    R, S, Z = map(table, (R, S, Z))
    F, V = [0]*(d+m+1), [0]*(d+m+1)
    for a in product(range(len(R)), repeat=g):
        top = sum((R[i] for i in a), ())
        shift = sum((Z[i] for i in a), ())
        ra = len(span(top))
        # First g-1 slots span the part on which lambda vanishes.
        qdim = 3 - ra + len(span(top[:-3]))
        for f in product(range(len(S)), repeat=g):
            bottom = [x ^ z for x,z in zip(sum((S[i] for i in f), ()), shift)]
            M = restrict(bottom, top)
            rank = len(span(M))
            assert rank + ra == len(span(x | (y << d) for x,y in zip(top,bottom)))
            F[rank+ra] += 1
            N = restrict(bottom[:-3], top[:-3])
            r = len(span((*P,*N))) - len(P)
            u = len(span(N)) - r
            l = qdim - (len(span((*P,*M))) - len(P) - r)
            # U contains D ker B, L lies in C^{-1}(im B).
            for i in range(u,len(P)+1):
                for j in range(l+1):
                    s = ra + r + i + qdim - j
                    if s < len(V):
                        V[s] += gaussian(len(P)-u,i-u)*gaussian(l,j)
    for t in (F,V):
        for j in range(1,len(t)):
            t[j] += t[j-1]
    assert F[-1] == (len(R)*len(S))**g
    assert all(f <= v <= 256*F[min(i+3,d+m)] for i,(f,v) in enumerate(zip(F,V)))
    return F,V

if __name__ == '__main__':
    rng = Random(711)
    def tri(n,m):
        return [tuple(rng.randrange(1<<m) for _ in range(3)) for _ in range(n)]
    for t in range(12):
        c,v,g,d,m = (2,2,2,3,3) if t<10 else (3,3,3,4,4)
        R,S,Z = tri(c,d),tri(v,m),tri(c,m)
        F0,V0 = counts(R,S,[(0,0,0)]*c,g,d,m)
        F,V = counts(R,S,Z,g,d,m)
        if t>=10:
            print(t,F0,F,V0,V)

def profile(R,S,Z):
    """Counts of top planes by dimension and exact image rank."""
    from collections import Counter
    r,s,z = map(table,(R,S,Z))
    A = [tuple(d | ((b ^ c)<<4) for d,b,c in zip(r[i],s[j],z[i]))
         for j in range(8) for i in range(8)]
    planes = {frozenset([0]): ()}
    H = {}
    for t in range(7):
        H[t] = Counter(len(span(sum((A[i] for i in basis), ())))
                       for basis in planes.values())
        assert sum(H[t].values()) == gaussian(6,t)
        if t < 6:
            planes = {P.union(x^v for v in P):basis+(x,)
                      for P,basis in planes.items() for x in range(1,64) if x not in P}
    return H

def scaled(H,b,d):
    # 2^(bd) times L
    return sum(n*gaussian(8-r,j)*2**(t*(8-r-j)+b*(t+r+j))
               for t in range(min(b,6)+1) for r,n in H[t].items()
               for j in range(min(8-r,b-t,d-t-r)+1))

if __name__ == '__main__':
    A,B = profile(R,S,Z),profile(R,S,[(0,0,0)]*3)
    for t in A:
        print(t,sorted(A[t].items()),sorted(B[t].items()))
    for b in range(1,7):
        for d in range(1,15):
            a,c = scaled(A,b,d),scaled(B,b,d)
            if a>c:
                print('strict',b,d,a,c,a/c)
    assert (scaled(A,4,11),scaled(B,4,11)) == (66368243055291121,50185244370627313)
    for H,actual in [(A,F),(B,F0)]:
        for s in range(9):
            assert actual[s] == sum(n*prod(8-2**i for i in range(t))
                for t in range(4) for r,n in H[t].items() if r<=s)
