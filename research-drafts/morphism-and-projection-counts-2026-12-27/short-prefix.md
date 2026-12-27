# Short lists detect every scale of three-arrow splitting loss

Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026  
With AI assistance from OpenAI Codex

## The reduction

This supersedes the exponent losses in [the scale reduction](scale-reduction.md).
Use base-$q$ logarithms. Write $A(N)$ for the worst nonnegative log weighted loss up to total dimension $N$, over all finite fields, compatible flags of triples and budgets. Use $D(N)$ for the same quantity restricted to **two layers** with the following properties.

* The subobject $S$ is one indecomposable over the ground field, of size $m$ at least $1/16000$ of the entire size.
* Its dimension vector $(a,b)$ is imaginary and $\min(b-\theta a,a-\theta b)>1$, with $\theta=(3-\sqrt5)/2$.
* The quotient is unrestricted. In particular it may contain simple summands.

Include zero in both suprema.

**Theorem.** There is an absolute $C$ such that
$$
 D(N)\le A(N)\le CN+\sup_{\sum m_i\le N}\sum_i D(16000m_i),
$$
where the supremum is over positive integer parts. In particular
$$
 A(N)/N\le C+16000\max_{1\le r\le16000N}D(r)/r .
$$
A superlinear failure, however slowly growing, occurs only if one occurs already with one macroscopic imaginary indecomposable subobject. For every $1\le\gamma\le2$ a bound $O(N^\gamma)$ in this class gives the same order on arbitrary flags.

The proof removes a prefix whose quotient images are independent. It is essential that the subobject list vanish on the prefix. We recover the price of this event by proving that surjections carry a constant fraction of the shortened split count.

## The prefix lemma

Use $F(g,s)$ for the number of unrestricted top lists of length $g$ whose horizontal row of images under the three arrows has rank at most $s$. Write $F_0$ for its split counterpart. Fix a subobject $S:V\to W$ of size $m>0$, $v=\dim V$, with joint image $W$. Let $B_S$ be the supremum of $F/F_0$ over two-layer extensions with this subobject, **list length at most $60m$**, arbitrary quotient and cutoff.

**Lemma 1.** At arbitrary length, $F/F_0\le q^{O(m)}B_S$.

Write $R:X\to Y$ for the quotient triple and $Z:X\to W$ for the cross maps. A list consists of $a:k^g\to X$ and $f:k^g\to V$. Put $K_a=\ker R[a]$, where brackets denote the horizontal row, and $n(a)=\dim K_a$. At fixed $a$ the rank is
$$
 3g-n(a)+\operatorname{rank}((Z[a]+S[f])|_{K_a}).
$$
For $n(a)\ge18m$ apply [Few terms, Theorem 1.1](few-terms.tex#L34-L81) to this rectangular restriction. Its three input maps are jointly injective, its output tuple spans $W$, and the cost is $q^{O(m)}$ relative to the split count for this same $a$. Negative allowances give nothing.

Assume $g>l=60m$. We may take $s<3g$. If there are remaining successes, $d=3g-s\le18m$. Choose a uniform $p$-plane $P\le k^g$, $p=g-l$. For each remaining success the probability that $P\le\ker f$ is at least $q^{-pv}/4$ by the Gaussian bounds. Conditional on this event, a given nonzero coordinate in $\ker f$ belongs to $P$ with probability at most $q^{-(l-v)}$. Taking one nonzero coordinate per nonzero vector of $K_a$, the union bound gives
$$
 \Pr(P\le\ker f,\ K_a\cap P^3=0)\ge q^{-pv}/8 .
$$
This lower bound includes deficient $f$.

For fixed $P$ choose a complement and fix $a|_P$ with quotient row injective. Set $f|_P=0$. Drop the restriction on $n(a)$. Write $I=R[a|_P](P^3)$. The prefix image is the graph of a map $I\to W$ induced by $Z[a|_P]$. Extend it to $B:Y\to W$. Dividing out that graph via
$$
 (y,w)\mapsto(y+I,w-By)
$$
leaves arbitrary lists on the complement with quotient $R\bmod I$, subobject $S$, cross maps $Z_i-BR_i$ and cutoff $3l-d$. The split prefix has zero graph map, so the new split problem has exactly the same quotient and subobject with zero cross maps. Apply $B_S$.

We claim at least a quarter of the shortened split successes have $f$ surjective. Indeed fix the suffix quotient list and let $n'$ be its relation dimension modulo $I$. If $n'\ge19m$ all suffix $f$ pass since $n'-d\ge m$. Otherwise the test depends only on the values of $f$ on the sum of the three coordinate images of the new relation space, of dimension at most $3n'\le57m$. There are at least $3m$ free columns in adapted bases. For every passing assignment on the support, at least a quarter of the completions are onto by the full-rank product formula. This also holds in the automatic case.

Finally average over $P$. For every split list with $f$ onto, $\Pr(P\le\ker f)\le4q^{-pv}$. Dropping prefix injectivity on this upper side only increases the count. Thus the original remaining count is at most $8\cdot4\cdot4 B_S F_0$. The opposite prefix factors cancel. This proves the lemma.

## Removing unused dimensions

**Lemma 2.** For a two-layer triple let $\tau$ be the rank of the stacked split arrows. For lists of length $l\ge1$, if $\tau\ge11l$ the list ratio is $q^{O(l)}$ or smaller, independently of ambient dimensions.

Here is the error accounting for the existing proof, since the stated weighted result in [Grouped arrows](grouped-arrows.tex#L33-L99) has ambient error. Use the [choice of groups](grouped-arrows.tex#L465-L501) with $B=l$ and zero defect. Work directly with lists, omitting the conversion to weighted counts. In the first test [all marks](grouped-arrows.tex#L154-L201) and all rank labels have dimensions bounded by $3l$. The Gaussian factors cost constants per level. In [the rank changes](grouped-arrows.tex#L202-L329) there are at most $3l$ positive increments per level and at most three levels. The logarithmic errors from the lower fraction of available pairs, choices of coefficient subspaces and schedules are $O(l)$. The final bounded unused increment multiplies $k_m+e_{i-1}\le6l$ in the notation there. The one-direction first group likewise has at most $l$ steps. Ambient numbers of choices for the update vector cancel against the reverse counts.

For [the second test](grouped-arrows.tex#L331-L463) replace the initial two-arrow comparison by fixing the quotient list. On the kernel of its two-arrow row the subobject list has a shifted two-term test of domain dimension at most $2l$. By [Few terms](few-terms.tex#L34-L81) it costs $q^{O(l)}$ to center. Sum over quotient lists. The same applies on any chosen list complement. The second invocation of Few terms, removing the rank correction, also has domain dimension at most $2l$. In this branch the split pair has stacked rank at most $4l$ by the choice of groups. All dimensions in the rounding errors are $O(l)$; terms involving the full top dimension in the linear equation counts are exact and cancel. All summations are over polynomially many labels in $l+1$. This gives the claimed exponent.

## Proof of the theorem

Refine each layer as a direct sum of ground-field indecomposables. This does not change the final graded object. Detach the subobject end one summand at a time, carrying already detached pieces on the quotient side. These are genuine two-layer comparisons at identical budgets. A simple subobject contributes no list loss by projection. Every nonsimple indecomposable has full joint image and zero common kernel, since unused directions split off simples.

Apply Lemma 1 at each detachment. In $B_S$ use Lemma 2 or assume $\tau<11l$. Project the quotient bottom onto its joint image and discard the common kernel on the quotient top as in [the reversible test](tuple-test.tex#L282-L317). This costs $q^{O(l)}$ by centering one three-column sample at a time. It leaves $S$ unchanged. The reduced size $N'$ is at most $4\tau<44l$. For a nonautomatic list cutoff $s$ we have $s\le N'$. Use [padding](tuple-test.tex#L54-L83) on the quotient side with $l+3(l+N')$ simple summands. The weighted ratio bounds the list ratio up to factor 20. The padded size is at most
$$
 4N'+4l\le180l\le10800m .
$$
For real or near-boundary $S$ the [many-summands theorem](many-summands.tex#L57-L85) now costs $q^{O(m)}$. All other cases are covered by $D(16000m)$. The zero-length case needs nothing.

Thus at each detachment every list ratio costs at most $q^{O(m)+D(16000m)}$. Multiply at fixed $g,s$ and use the reversible list maximum once at the end for the weighted comparison. The sizes sum to at most $N$. This proves the theorem.

**Remaining question.** It suffices to bound lists in a single extension with one imaginary indecomposable subobject of size $m$, list length $l\le60m$, active top $<11l$ and reduced total size $<44l$. Conversely superlinear list loss there gives superlinear weighted loss by the same padding. This removes the growing-flag accumulation problem. It does not prove the single-extension inequality.
