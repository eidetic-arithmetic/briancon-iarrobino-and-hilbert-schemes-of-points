# Separated successful completions at a stopping cell

Jason Gray and Nick Etz · Eidetic Arithmetic · With assistance from OpenAI Codex

## The obstruction on actual successes

[Large path quotients](path-quotients.md#2-a-quadratic-quotient-in-both-directions) can occur even in examples with a sharp comparison. We give a count using only the portion occupied by differences of actual successes, at a stopping cell met by **every** monotone flag path. The same successes must be mutually far in rank and survive the quotient by paths. In particular, the test can discard common image types that never arise at the required ranks.

Let $E\le\operatorname{Hom}(k^n,k^m)$ over $k=\mathbb F_q$, $N=n+m+1$. Let $A$ be any nonempty set of matrices of rank exactly $h$ in a single translate of $E$. Put $H=h+u$ with $u\ge0$, $C_H=\#\{X\in E:\operatorname{rank} X\le H\}$. Suppose $E$ is spanned by its elements of rank at most $a\ge1$. Fix $0\le c\le u$. If the maximum rank in $E$ is at most $H$, cardinality gives $|A|\le C_H$. Otherwise proceed as follows.

Use marks $R\le k^n,D\le(k^m)^*$ of dimensions $j\le n-h,l\le m-h$. Let $b(X)$ be the sum of the ranks of $X|_R$ and $X^*|_D$. Subscripts $RD$ impose $b=0$. Call a cell open if some path in $E$ from zero, with steps of rank at most $a$ and $b\le c$ throughout, reaches rank greater than $H$. Let $P=P_{a,c}(R,D)\le E_{RD}$ be the space of exactly marked endpoints of such paths without the last rank requirement. A stopping cell is a nonopen cell with an open immediate parent, obtained by removing one dimension of either mark. The origin is open by generation. Both far edges are nonopen, since for example $j=n-h$ implies $\operatorname{rank} X\le h+b(X)$. Thus every pair of complete flags in the two kernels of a success meets stopping cells along every monotone path to a far edge.

At a stopping cell let $s_{RD}$ be the maximum number of members $X$ of $A_{RD}$ one can choose with the following two properties for every distinct pair:
$$
 \operatorname{rank}(X-Y)>H/2,\qquad
 \min_{p\in P}\operatorname{rank}(X-Y+p)>a.                       \tag{1}
$$
At nonempty stopping cells this number is at least one. The second condition is exactly distinctness modulo $P$, since every member of $E_{RD}$ of rank at most $a$ is a one-step path.

**Theorem.** Draw a uniform element of $A$, then uniformly and independently complete flags in its right and left kernels. Let $s_*$ be the **minimum** $s_{RD}$ at all stopping cells on this grid. Put $v=(a-1-u)_+$. Then
$$
 |A|\,\mathbb E(1/s_*)\ \le\
 512(n+1)(m+1)(c+2)^2 {m+n\choose n}\,
 q^{(m+n)(v+c+1)}\, C_H.                                       \tag{2}
$$
Thus even a fraction $q^{-O(N)}$ of flag pairs having *one* stopping cell of packing size $q^{O(N)}$ suffices at bounded $v,c$. One can take $a=u+1$ for a generating space at that step size. The shift, subset, marks and successful completions in (2) all belong to the same problem.

## Proof

At a stopping cell every coset of $P$ has rank diameter at most $H$, by nonopenness. Take an inclusion-maximal packing in (1). Its cosets together with its balls of radius $\lfloor H/2\rfloor$ cover $A_{RD}$, and each piece has diameter at most $H$. If $B_{RD}$ is a largest subset of diameter at most $H$, then
$$
                 |A_{RD}|/s_{RD}\le2|B_{RD}|.
$$
The parent path is available at this cell with violation allowance $c+1$. It still ends above $H$.

Here is the [first-minor argument](continuation-clusters.md#proof) with the two thresholds separated. Along this path $p_i$, scan all minors of size $H+1$ of $p_i+x-y$ with $x\in B_{RD}$, as functions of $y\in B_{RD}$. In time order retain an independent basis greedily, recording time, $x$ and minor. Expansion bounds its size by $\sum_d{n\choose d}{m\choose d}={m+n\choose n}$. At each $y$ a retained value is nonzero, by taking $x=y$ at the last step. At the first such value, its time $i$ is positive by the diameter bound. All preceding times vanish, including discarded functions. Record the basis index and
$$
                            M=p_{i-1}+x-y.
$$
These recover $y$ at the fixed cell. We have $M\in E$, $h-v\le\operatorname{rank} M\le H$, and $b(M)\le c+1$.

At fixed $j,l$ divide the sum over cells by $G={n-h\brack j}_q{m-h\brack l}_q$, the number of marks of these sizes per success. For a recorded matrix of rank $r$ and right restriction rank $i'$, choose its $(j-i')$-dimensional marked kernel intersection and then extend it to the mark. Relative to the right Gaussian denominator this costs at most
$$
              16q^{j(h-r)+i'(r+j-i')}\le16q^{jv+i'n}.
$$
Indeed feasibility gives $r+j-i'\le n$. Use the transpose estimate too and sum over restriction ranks of sum at most $c+1$. Each recorded matrix costs at most $256(c+2)^2 q^{(m+n)(v+c+1)}$ after normalization. Multiply by the basis bound and the factor two. Each cell has sampling probability $|A_{RD}|/(G|A|)$. Sum the estimates over dimensions, bounding the maximum of the reciprocal packing sizes at stopping cells by their sum. This proves (2). $\square$

## A test using only the centered space

At a stopping cell compute in $E_{RD}/P$ the set
$$
 \mathcal B_{RD}=\{M+P:M\in E_{RD},\
             H/2<\operatorname{rank}M\le2h\}\setminus\{0\}.
$$
Then $s_{RD}\le1+|\mathcal B_{RD}|$, by subtracting one fixed packing member. More strongly $s_{RD}$ is bounded by the clique number of the graph on this quotient joining two classes when their difference belongs to $\mathcal B_{RD}$. This uses the ranks of actual representatives for *every pair*. In (2) one can use the minimum of this upper bound along any chosen monotone flag path in the two kernels. To remove the unknown success distribution entirely take the worst value over the initial kernel pair of dimensions $n-h,m-h$ and its flags. These are finite tests on the homogeneous space alone. They require no search over shifts.

For $E=\operatorname{im}\Phi$ with $p$ shared products and $a\ge p$, apply the [common image test](intermediate-images.md#the-two-diagrams) at each stopping cell. To compute a spanning bound on $\mathcal B_{RD}$ it suffices to enumerate the following factorizations:

* Use a morphism between the two marked diagrams. Keep only those whose last map $f$ has $(h+u)/2<\operatorname{rank}\Phi(f)\le2h$.
* Decompose its actual vertexwise image. Drop contributions of traversable summands. For the remaining composition maps take the span of their outputs modulo $P$. Its dimension $r$ gives $s_{RD}\le q^r$. One may also use the full deficient-map estimate (2) of the common image test. The smaller axis diagrams suffice on the axes.

Indeed every difference of two packing members has such a presentation. The bounds on the total rank apply **before** decomposing the image. On the right axis, if the smaller image has middle and last dimensions $b,t$, then
$$
                    \operatorname{rank}\Phi(f)\le pt-b .
$$
The entire tuple output before applying $S$ lands in $(\operatorname{im} f)^p$, in which the $b$-space coming from the right mark lies in $\ker S$. The analogous test holds on the other axis. In particular it does not suffice for the common images merely to have large dimension.

## Consequence for weighted splitting

Take a sequence with superlinear weighted log loss. Use the [short reduction](short-prefix.md#the-reduction) and then the [graph reduction with slack](tuple-test.tex#L387-L425) as in the [two-sided bound](intermediate-images.md#a-bound-for-arbitrary-shifts-and-a-necessary-condition-for-weighted-loss). Among the translated successes choose a most numerous exact rank $h$ and keep the same slack $u$. Decreasing the centered cutoff to $H=h+u$ can only help the gap. Thus
$$
        \Delta=\log_q(|A|/C_H)\gg N,\qquad \Delta/N\longrightarrow\infty,
$$
and $u\to\infty$. The maximum rank of $E$ exceeds $H$. Take
$$
 w=\lfloor\Delta/(16N)\rfloor,\qquad a=u+1+w,\qquad c=\min(w,u).
$$
For large sizes $a\ge p=3$, so rank-one changes of the parameter generate $E$ within this allowance. All logarithms of prefactors on the right of (2), excluding $C_H$, sum to at most $\Delta/8+O(N)$. Markov's inequality therefore shows that with probability at least $1-q^{-\Delta/4}$, **every** stopping cell on the two flags contains at least $q^{\Delta/2}$ simultaneous successes satisfying (1).

Take any parameter presentations of these successes with the common shift. Their differences remain of parameter rank greater than $a/p$ even after adding arbitrary maps whose outputs lie in $P$, because $\operatorname{rank}\Phi(f)\le p\operatorname{rank} f$. In particular this holds modulo all sums through traversable common images and all kernel changes. Their original pairwise parameter distances also exceed $H/(2p)$. These are simultaneous requirements on one family over one shift inside each stopping cell. A large dimension of the unrestricted path quotient by itself gives none of the asserted occupancy. The remaining problem is to bound the occupied packings, or to build compatible ones whose weighted count beats the entire split denominator.

## Full rank separation by changing where the path starts

There is a stronger version over **every** finite field. It changes the stopping rule. In particular it also works when a linear space contains a matrix of rank above $H$ but some affine translate of that space has all ranks at most $H$. The ball estimates below need only one common starting center per ball. Paths out of that ball can depend on the member being counted.

Write $L=L(R,D)$ for **all** points reachable from zero with the same jumps and violation bound, with no final mark condition. Thus $P=L\cap E_{RD}$ and $L+P=L$ by concatenation. Call the cell universally open if
$$
            \text{for every }d\in E_{RD}\text{ there is }p\in L
                    \text{ with }\operatorname{rank}(d+p)>H .
$$
At the origin this holds by generation and at either far edge it fails already for zero. Take as stops the failures with a universally open immediate parent. Every monotone path from the origin to a far edge still meets a stop. No monotonicity of universal openness is required.

At each such stop let $\sigma_{RD}$ be the largest size of a subset of $A_{RD}$ with, for all distinct members,
$$
             \operatorname{rank}(X-Y)>H,\qquad X-Y\notin P .             \tag{3}
$$
Let $\sigma_*$ take the minimum over these new stops on the sampled grid.

**Theorem.** Inequality (2) holds with $\sigma_*$ in place of $s_*$. At each stop one may impose in addition that
$$
 \frac{\#\{p\in P:\operatorname{rank}(X-Y+p)\le H\}}{|P|}<\rho           \tag{4}
$$
for any $0<\rho\le1$, multiplying the right side of (2) by $1+1/(2\rho)$ for this stronger packing. There is no field size or degree restriction.

**Proof.** Fix a stop and one universally open parent. Let $W_{RD}$ count matrices $M\in E$ with rank between $h-v$ and $H$ and with $b(M)\le c+1$ at the child. For **any** center $T$ in the same translate as $A$ killing the two marks, we claim
$$
 \#\{Y\in A_{RD}:\operatorname{rank}(T-Y)\le H\}
                       \le {m+n\choose n} W_{RD}.                      \tag{5}
$$
Indeed $T-Y$ kills the parent marks, so that some parent path added to it attains rank above $H$. Use a finite walk from zero visiting all parent-reachable points, returning by reversals between paths. At the child its violation is at most $c+1$. Every $Y$ in the ball starts low and has some high time. Scan the minors of $p_i+T-Y$ on this ball in time order as in the proof of (2), retaining an independent basis. The first nonzero retained value gives a preceding band record determining $Y$. This proves (5), even though there need not be a single high time valid throughout the ball.

Take a maximal packing. For each selected $X$ its ordinary ball is paid by (5) with $T=X$. At the child choose a single failure witness $d_0\in E_{RD}$ with $d_0+L$ entirely of rank at most $H$. The entire coset of $X$ modulo $P$ inside $A_{RD}$ is paid by (5) with $T=X+d_0$. **The center can be unsuccessful.** This second application replaces any diameter assumption on $P$. These two sets per selected point suffice for (3). For (4) as well, average (5) over $T=X+p$, $p\in P$, and divide by $\rho$ to pay for the extra excluded points. The test is symmetric by negation. Maximality gives
$$
      |A_{RD}|\le (2+\rho^{-1}) \,\sigma_{RD}^{(\rho)}
                                {m+n\choose n} W_{RD},
$$
where the superscript indicates the extra test. Without that test omit the $\rho^{-1}$ term and the superscript. The Gaussian summation in (2) is unchanged. $\square$

Consequently with the same parameters as in the weighted application, one may take $\rho=q^{-\Delta/16}$. Except with probability at most $q^{-\Delta/4}$ for large sizes, **at each new stop** one can simultaneously choose at least $q^{\Delta/2}$ successes satisfying (3) and (4). Indeed the log of the prefactor including the new loss is at most $3\Delta/16+O(N)$. Each pair of right kernels has distance greater than $u$ (dimension minus intersection dimension), since the difference kills their intersection. Likewise on the left. The original parameter distances exceed $H/p$ and remain greater than $a/p$ modulo all maps landing in $P$. A uniform correction by an endpoint leaves the rank above $H$ except on a fraction less than $q^{-\Delta/16}$ for each pair. In the [centered graph test](#a-test-using-only-the-centered-space) one can now use classes with a representative in $(H,2h]$ and low-rank fraction less than $\rho$, excluding zero. The earlier stops and the new stops can be different.

For a binary example take five rows and six columns. Write diagonal strings on the first five columns, padding by zero. Let $E$ be spanned by $11000,00110$ and the two strings $10100,00001$ each with first coordinate vector in column six. Use $a=2,c=u=0,h=3$. Mark the sixth input line only. Then $E_{RD}$ is generated by the first two strings and $d_0=10101$. The rank-at-most-two jumps within it generate exactly the first two strings, hence their span is $P=L$. It contains a rank-four sum, while all four members of $d_0+P$ have rank three. This is a new stop at which the old test is still open. With $A$ the rank-three stratum of $E$ these four successes occupy one coset and have diameter four. [Exact binary check](checks/stopping_packings.py).

Thus a counterexample must produce separated successes **inside** the conditional cells, beyond the [unconditional packing](rank-drops.tex#L545) obtained by discarding a centered ball per choice. The missing inequality is a bound on these conditional families for the three shared products, or on their mass after summing over the quotient lists.
