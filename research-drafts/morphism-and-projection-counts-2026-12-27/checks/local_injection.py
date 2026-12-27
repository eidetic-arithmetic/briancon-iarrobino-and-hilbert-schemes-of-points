"""Test the one-block interpolation map and check exponent margins."""
from itertools import product
from fractions import Fraction as F
from common_kernels import act, span

# A consists of three 3-by-2 matrices. Impose the single trace relation.
def traces(row):
    return tuple(sum((row[i*2+j] >> i) & 1 for i in range(3)) % 2
                 for j in range(2))


def right(row, x):
    return act(row, x)


rows = [r for r in product(range(8), repeat=6) if not any(traces(r))]
# The restriction theorem is linear: test bases, not just cardinalities.
units = [tuple((1 << i) if j == k else 0 for j in range(6))
         for k in range(6) for i in range(3)]
good = 0
for row in rows[::37]:
    if len(span(row)) != 8:
        continue
    corrections = {}
    for b in product(range(8), repeat=3):
        z = tuple(act(b,x) for x in row)
        corrections[traces(z)] = z
    if len(corrections) != 4:
        continue
    kernel = [x for x in range(64) if right(row,x)==0]
    for unit in units:
        new = tuple(x ^ y for x,y in zip(unit, corrections[traces(unit)]))
        assert not any(traces(new))
        assert all(right(unit,x)==right(new,x) for x in kernel)
    good += 1
assert good
for r in (0,F(7,30)):
    A=F(26,10)*(1-r)-F(7,10)
    B=2*(F(6,10)-r)-F(3,10)
    tau=(F(16,10)-2*r)/3
    assert A>tau and B>tau and A-B-F(16,10)*tau>0
    assert F(23,10)-3*r-(F(16,10)-r)/3-F(2,100)>1
assert F(112,100)-F(287,900)-F(7,1000)>F(78,100)
print(good,'binary witnesses, 18 basis extensions each. Margins verified.')
