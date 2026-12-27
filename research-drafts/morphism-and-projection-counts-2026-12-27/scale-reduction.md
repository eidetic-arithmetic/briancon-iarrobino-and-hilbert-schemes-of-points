# How many layers can contribute to a splitting loss?

Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026  
With AI assistance from OpenAI Codex

## Three extremal functions

Take three arrows on spaces of total dimension at most $N$ over any finite field. Use
the logarithm to base $q$ of the ratio of the two **whole weighted counts**
at identical budgets, before and after splitting. Take suprema over fields,
arrows and budgets. Write $A(N)$ for arbitrary compatible flags, $B(N)$ for
two layers and $C(N)$ for two layers with a single imaginary indecomposable
quotient over the ground field. In $C$ also require the dimension vector
$(a,b)$ of the quotient to satisfy
$\min(b-\theta a,a-\theta b)>1$, $\theta=(3-\sqrt5)/2$.
Allow the value zero in every supremum. The subobject in $C$ is arbitrary,
including any direct summands receiving no cross maps.

**Theorem.** With absolute constants, for $1\le w,v\le N$,
$$
 C(N)\le B(N)\le A(N),\qquad
 A(N)\le O(N+w^2)+2(N/w)B(N),\qquad
 B(N)\le O(N+v^2)+(N/v)C(N).
$$
In fact the two multipliers count large layers and large exceptional
quotient summands, respectively, as specified below. The second bound
also holds with a single imaginary indecomposable subobject in place
of the quotient, and with the corresponding extremum.

**Corollary.** A quadratic loss exists for arbitrary flags if and only
if one exists for two layers with a single imaginary indecomposable
quotient as above. The same holds separately for a single such subobject.
For every fixed positive quadratic loss coefficient, the selected
indecomposable can be required to have size at least a fixed positive
fraction of the original ambient dimension. Both sides of the selected
split have linear size. These are separate choices of a witnessing split.

More quantitatively,
$$
 A(N)\ll N+N^{2/3} B(N)^{2/3},\qquad
 B(N)\ll N+N^{2/3} C(N)^{2/3}.
$$
In particular a linear theorem for two layers gives $A(N)=O(N^{4/3})$,
and a linear theorem for the single-quotient class gives
$A(N)=O(N^{14/9})$. A saving $N^{-\delta}$ relative to quadratic
order in the single-quotient class propagates as $N^{-4\delta/9}$
for $0\le\delta\le1$.

## Proof

Use two prior inputs with their uniform constants.

* [One deletion, Theorem 1.1](outer-blocks.tex#L37-L72) compares an arbitrary flag at cost $O(N+r^2)$ in the logarithm if all layers except one have size at most $r$. In the directional version one needs at most $r$ relations on each earlier layer and bottom size at most $r$ on each later layer. Taking $r=3w$ covers either orientation for size $w$.
* [Many summands, Theorem 1.1](many-summands.tex#L57-L85) compares a two-step split at cost $O(N+v^2)$ when one side is a sum of real indecomposables, arbitrary pieces of size at most $v$, and imaginary indecomposables within the indicated distance one of either boundary. The opposite side is unrestricted.

Order the filtration from quotient to subobject. Call a layer large if its
size exceeds $w$. Partition into singleton large layers and intervening
nonempty runs of small layers. With $k$ large layers there are at most
$2k+1$ parts. First split **only at the part boundaries**, leaving each
run internally unchanged. This uses at most $2k$ two-step comparisons.
At each comparison put all previously detached pieces on the other side
from the part being detached, with zero new cross maps to those pieces.
Each ratio is therefore on the entire ambient module with the original
budgets. We have not multiplied counts of direct summands.

Now gather all detached large layers into one direct summand. Place
it at the end, and concatenate the internal flags of the small runs,
which by now are mutually detached. This gives one compatible flag
whose graded object is exactly the requested final split. Apply the
first input **once** with the gathered summand distinguished. If it
is absent distinguish any one layer. The cost is $O(N+w^2)$, independent
of the number of runs. This proves the first upper bound since $k\le N/w$.

For the second upper bound decompose the quotient over the ground field.
Group all pieces covered by the second input into a single summand $G$.
Detach $G$ as quotient, taking the inverse image of its complement as
subobject. This costs $O(N+v^2)$, even though the inverse image can
be a nonsplit extension. Detach each remaining quotient summand singly.
Its complementary subobject comprises the inverse image of the remaining
quotient together with every detached summand. Each step therefore costs
at most $C(N)$. There are at most $N/v$ such steps because each of these
indecomposables has size greater than $v$. Dually in the ordering,
a summand of the subobject can be detached as subobject with everything
else on the quotient side. This argument changes neither the field nor the
budgets. Products of ratios telescope, whether individual steps gain or lose.

Optimize the first bound with $w$ of order $(NB(N))^{1/3}$ and similarly
for the second, clipping to $[1,N]$. At the upper endpoint use the trivial
$O(N^2)$ bound from the number of subspaces and the common zero term for
$b,d\le N$; larger lengths truncate with a common factor and at larger
generator budgets the ordinary submodule comparison applies. The lower
endpoint is absorbed by $O(N)$.

For an explicit extraction take $A$-instances of loss at least
$\epsilon N^2$ along an unbounded sequence. Choose $w=\alpha N$
with $\alpha>0$ small enough to spend at most half this loss on the
gathered comparison for large $N$. One boundary then loses at least
$\epsilon\alpha N^2/4$. Apply the second proof at that boundary
with $v=\beta N$, choosing $\beta>0$ small enough to spend at most
half the new loss on $G$. One of the remaining singletons then loses
at least $\epsilon\alpha\beta N^2/8$. Its opposite side also has
linear size by the second input applied to that side as one arbitrary
piece. Reverse implications are inclusions. This proves the corollary.

## What this excludes

Quadratic failure cannot be solely an accumulation of smaller losses
through long flags or through many separate small quotient summands.
The reduction preserves the full denominator and uses no prescribed
projection or intersection. It does not permit deleting the spectator
summands from the final opposite side. It also does not give a linear
bound for arbitrary flags from a linear two-layer bound. For example the
optimization allows order $N^{4/3}$ in that inference. No example realizing
that order is asserted.

For the quadratic question the [live-plane inequality](splitting-decision.md)
can therefore be attacked on two layers with the indicated single quotient.
To pass from weighted loss to a list loss, use the upper and lower
bounds in [the reversible test](tuple-test.tex#L54-L83) on the same
two layers. No padding is needed in this direction. For a converse
by padding, place the simple summands on the unrestricted side.
