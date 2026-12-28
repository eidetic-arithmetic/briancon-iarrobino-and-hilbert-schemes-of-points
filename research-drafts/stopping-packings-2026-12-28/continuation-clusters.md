# Charge conditional completions by the first nonzero minor

Jason Gray and Nick Etz · Eidetic Arithmetic · 28 December 2026

With AI assistance from OpenAI Codex

## A conditional count with an upper tail

Let $E\le\operatorname{Hom}(k^n,k^m)$ over the field of order $q$. Write $N=m+n+1$. Let $A$ be **any** subset of the matrices of rank exactly $h$ in a single translate $Z+E$. Write $C_r$ for the number of centered matrices in $E$ of rank exactly $r$, $C_{\le h}=\sum_{r\le h}C_r$. Assume $0\le h\le\min(m,n)$.

Take marks $R\le k^n,D\le(k^m)^*$ of dimensions $j\le n-h,l\le m-h$. A matrix kills the marks if the following quantity vanishes.
$$
 b(X)=\operatorname{rank}(X|_R)+\operatorname{rank}(X^*|_D).
$$
Write $A_{RD}$ for the members of $A$ killing the marks. Call the cell accessible for integers $a\ge1,c\ge0$ if there is a path $0=p_0,p_1,\ldots,p_t$ in $E$ with steps of rank at most $a$, with $b(p_i)\le c$ and with $\operatorname{rank}p_t>h$. There is no bound on path length. Accessibility at either immediate parent gives accessibility with $c+1$ at the child.

**Theorem.** Write $M={n-h\brack j}_q{m-h\brack l}_q$. At fixed dimensions,
$$
 \frac1M\sum_{\rm accessible}|A_{RD}|
 \le {m+n\choose n}\left(
 256(c+1)^2 q^{(j+l)(a-1)+(n+m)c} C_{\le h}
 +16\sum_{h<r\le 2h} C_r q^{-(j+l)(r-h)}
 \right).                                                     \tag{1}
$$
Use $C_r=0$ beyond the smaller dimension. For each accessible cell one can instead count a largest subset of $A_{RD}$ of pairwise rank distance at most $h$. Then **omit the entire upper tail**. Neither statement needs the conditional successes to be a subspace, or to occupy a given fraction of the affine space cut out by the marks.

### Proof

Fix the marks and one path. Put $B=A_{RD}$, or take any of the indicated subsets. At step $i$ scan all $(h+1)$-minors of
$$
 p_i+x-y,\qquad x\in B,
$$
as functions of $y\in B$. Keep a function exactly when independent of all earlier retained ones. Store its original $i,x$ and minor. Determinant expansion puts all functions in the span of the minors of $y$, including 1. This costs at most $\sum_d{m\choose d}{n\choose d}={m+n\choose n}$ basis positions over the original field.

Every $y$ sees a nonzero retained function. Indeed use $x=y$ at the last step and expand in the retained basis. Assign $y$ to its first nonzero retained function.

* If its time is zero, record $x-y$. This lies in $E$, kills both marks, and has rank strictly above $h$ and at most $2h$. This case is impossible under the diameter assumption.
* Otherwise record $p_{i-1}+x-y$. **All** preceding minors vanish at $y$, including discarded ones, by the order of the basis construction. Thus the recorded rank is at most $h$ and at least $h+1-a$ by the step bound. The record belongs to $E$ and its mark violation is at most $c$.

Each basis position and record recover $y$ by subtraction. This gives the binomial factor even when there are many more times or choices of $x$.

For the first case a fixed rank $r$ record occurs at a fraction at most $16q^{-(j+l)(r-h)}$ of the normalizing multiplicity $M$, by the two Gaussian ratios. In the second case, for restriction rank $i$ on the right choose a $(j-i)$-plane in the kernel and extend to a $j$-plane. Dividing by $ {n-h\brack j}_q$ costs at most
$$
 16q^{j(h-r)+i(r+j-i)}\le16q^{j(a-1)+in},
$$
using $j-i\le n-r$. Apply the transposed bound too, and sum over restriction ranks of sum at most $c$. This proves (1), using the [mark calculation for paths](path-quotients.md#1-the-quotient-by-paths).

## Two ways to use the charge

Draw $y$ uniformly from $A$ and independent uniform flags in its two kernels. At dimensions $j,l$ this gives each cell probability $|A_{RD}|/(M|A|)$. Thus the tail-free left side divided by $|A|$ is exactly the expected fraction of conditional completions in a largest diameter-$h$ subset at accessible cells, counting zero elsewhere. The estimate holds simultaneously in expectation for the maximum over both flag positions at polynomial extra cost, by summation. In particular a superlinear log gap over $C_{\le h}$ forces this fraction to be exponentially small in the gap at every accessible cell of a typical pair of flags for bounded $a,c$.

With no diameter assumption put
$$
 \beta=\max_{h<r\le 2h,\ C_r>0}
 \frac{\log_q(C_r/C_{\le h})}{r-h}
$$
and use $-\infty$ for an empty maximum. On all cells with $j+l\ge\beta$, (1) pays the full accessible mass at linear log cost for bounded $a,c$. Even $j+l\ge\beta-O(1)$ suffices. Thus a sufficient condition for comparison is that a fraction $q^{-O(N)}$ of the sampled flags visit some such accessible cell. The condition is substantive. At an edge where the whole right kernel has been marked, every map killing the marks has rank at most $h$. There need be no high endpoint there.

## Sum over the actual lists

In a two-layer system at length $g$, cutoff $s$, fix a quotient list $u$. Use the [residual matrix](splitting-decision.md#keeping-the-same-completion) on $K=\ker R[u]$, with $E$ the image of $f\mapsto S[f]|_K$, shift $Z[u]|_K$, and allowance $h_u=s-\operatorname{rank}R[u]$. Skip negative allowances. Decompose the successful matrices by exact $0\le h\le\min(h_u,\dim K,\dim W)$. Use (1) at each such $h$ with its own $C_r$, retaining the dependence on $u$. Every counted matrix has $q^{\dim\ker(f\mapsto S[f]|_K)}$ presentations on **both** sides. Multiply by this factor and sum over $u,h$. The centered cumulative counts, with the same factors, sum to at most $(1+3g)$ times the full split list count for triples. This proves the comparison for the contribution weighted by the accessible diameter fraction, or by the accessible flag probability above the indicated slope, even when the flag positions are selected individually. If these contributions cover all but a linear logarithmic factor for each list size, use the [list maximum](tuple-test.tex#L54-L100) for the weighted objective.

For triples take $a=3$ at empty marks. The image of each rank-one parameter has rank at most three, so any centered endpoint can be reached. If there is no endpoint of rank above $h$, cardinality alone pays the entire stratum. The gap is later. The available paths can disappear before enough marks have accumulated to pay the high ranks. Neither the [large path quotients](path-quotients.md#2-a-quadratic-quotient-in-both-directions) nor a large value of $\beta$ implies any loss.

[Binary replay](checks/continuation_clusters.py) constructs the basis and reverses every witness in a translated three-by-three cell at rank one. It checks the Gaussian multiplicities for all four combinations of empty and line marks and repeats the test on diameter-one subsets.
