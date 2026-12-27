# What would settle three-arrow splitting?

Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026  
With AI assistance from OpenAI Codex

## Universal target

Use [the reversible test](tuple-test.tex#L194-L228). Take a full-layer subspace of $Y^3$ with the induced flag and compare $g$ samples with their graded version. Write $y=\dim Y$, $x$ for the subspace dimension. Only $y/3\le x\le3y$, $s<\min(3g,y)$ and $g<x+3(y-s)$ matter. The target is uniform $O(y)$ upper error in the base-$q$ logarithm. A counterexample needs unbounded error divided by $y$. A positive quadratic coefficient is sufficient but unnecessary. For the universal statement one may pad as in [Theorem 1.1](tuple-test.tex#L54-L100). For a claim about a specified unpadded budget retain the entire weighted maximum over $g$.

## A scalar balance covering every flag

Write $A$ for the arrows, $A_0$ for their diagonal. For a list $f:k^g\to X$ let $K_i(f)$ be the kernel of the horizontal row of the three images, $i=0,1$ for graded and original. Set $n=3g$, $k_*=n-s$, $F_i=\#\{f:\dim K_i(f)\ge k_*\}$. For a plane $U\le k^n$ set

$$
H_i(U)=\{f:U\le K_i(f)\},\quad
c(U)=\dim H_0(U)-\dim H_1(U),\qquad
p(U)=\Pr_{f\in H_1(U)}(K_1(f)=U).
$$

The spaces are linear and $c\ge0$ because the graded kernel of a filtered map embeds in the kernel of its graded map. Apply this to evaluation of the image row on $U$, filtering lists and outputs by the given layers. Call $U$ live when $p(U)>0$. This can be tested by subspace inversion. On a live plane $p(U)\ge q^{-y}$ by a nonzero maximal minor on the quotient and [finite-field reduction](rank-drops.tex#L53-L68).

**Identity.** Draw $f$ uniformly among split successes, put $J=K_0(f)$. Then

$$
F_1/F_0=\mathbb E\sum_{U\le J,\ \dim U\ge k_*}q^{-c(U)}p(U).
$$

Indeed a fixed plane in the sum occurs with probability $|H_0(U)|/F_0$. Multiplication gives exactly its original exact-kernel contribution divided by $F_0$. This uses the same extension for every plane and includes all projections.

**Complete stratification.** Fix $j=\dim J$, $u=\dim U$, $c=c(U)$, with $k_*\le u\le j\le n$. Let $a_j$ be minus the log probability of $j$ among split successes. Given $j$, draw a uniform $u$-plane of $J$. Let $b_{juc}$ be minus the log probability that it is live and has cost $c$. Omit zero-probability cells. Define

$$
T=\max_{j,u,c}\{u(j-u)-a_j-b_{juc}-c\}.
$$

Then $T-y\le\log_q(F_1/F_0)\le T+\log_q(4(n+1)^2(gx+1))$ by the Gaussian coefficient bounds and the identity. Thus the precise missing theorem is

$$
a_j+b_{juc}+c\ \ge\ u(j-u)-O(y)
$$

uniformly in every cell. In particular a single violating sequence is sufficient. This is an exact accounting reduction. Computing the live fraction can be as hard as the original question.

At two layers the cost is a connecting rank. Write $U_i:U\to k^g$ for coordinate projections and $D_P(f)=\sum_iP_i fU_i$. For diagonal $R,S$ and cross arrows $Z$,

$$
c(U)=\operatorname{rank}(\ker D_R\xrightarrow{D_Z}\operatorname{coker}D_S).
$$

Indeed projection to the first list has this induced kernel as its image and kernel $\ker D_S$. The same elimination can be performed one layer at a time, retaining the true earlier solution space. In particular the cost need not be the sum of ranks computed on isolated diagonal pairs.

## Cases and decision rules

* If $u(j-u)=O(y)$, the cell is harmless. Otherwise both $u$ and $j-u$ must grow. In the reduced range $n<18y$.
* If $a_j\ge u(j-u)-O(y)$, split lists with this much extra kernel are too rare. This is a statement about a whole rank distribution.
* Otherwise if $a_j+c\ge u(j-u)-O(y)$, the lost linear degrees of freedom pay. Small connecting rank alone is inconclusive.
* In every remaining cell one must show that exact realization at that cost has probability at most $q^{-u(j-u)+a_j+c+O(y)}$, or exhibit a larger fraction by a superlinear exponent. Testing containment instead of equality drops this entire price.
* For a bad sequence pass to a subsequence with either quadratic excess or superlinear subquadratic excess. Fixed depth only resolves the former at prescribed resolution. Separately distinguish a bounded number of layers from growing flags. Iterating a two-layer estimate with error proportional to total dimension at each cut can lose a logarithm even on a balanced tree. A bound charging the smaller side is also insufficient on a balanced tree. A telescoping potential or the direct flag identity avoids this problem.

## What to attempt

1. **Count exact completions inside a split kernel.** Hold $J$ and the split solution fixed. For each $U$ the maps induced on $J/U$ by $H_1(U)$ must contain an injection, a necessary condition before testing the full quotient. Price this condition jointly with the connecting rank, averaging over $J$ if needed. A sufficient proof estimates the last bullet's probability. A rank bound for one fixed $U$ without the fraction of such planes cannot close it.
2. **Construct a failure by counting a family.** Specify the same three cross arrows throughout. Give a lower bound on split mass at $j$, then count live subplanes of bounded cost there. Alternatively use [the local interpolation criterion](common-kernels.tex#L170-L304) on a weighted family without specifying cross arrows. In either route include the entire split denominator. A gain in a prescribed graph can be absorbed by other split lists.
3. **Stronger sufficient theorem.** Bound every translated shared-parameter rank ball by its centered ball up to linear log loss. This suffices for two layers. A counterexample to this stronger statement alone does not disprove splitting. To use [the path method](path-quotients.md), exploit the actual crossing and the large bounded-rank subspace there. Large path quotients even on both sides occur in successful comparisons.
4. **Avoid known dead ends.** [Positive majorants](positive-tests.tex#L152-L205) can overpay quadratically. [Geometric prediction](third-arrow.tex#L36-L80) can overpay quadratically over the ground field. Neither gap is a counterexample. Generic triples leave exceptional deterministic pairs untouched.

A decisive next result must pay the remaining live-plane exponent on all residual cells, reduce them to an explicitly exhaustive smaller class, or construct a violating sequence. A new necessary feature without a weight estimate does not meet that standard.
