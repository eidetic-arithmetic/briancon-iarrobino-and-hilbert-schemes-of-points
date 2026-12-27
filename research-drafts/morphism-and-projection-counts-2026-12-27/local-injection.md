# A quadratic gap for exact realization on the marked kernel

Jason Gray and Nick Etz · Eidetic Arithmetic · 27 December 2026  
With AI assistance from OpenAI Codex

## The test

In the [live-plane identity](splitting-decision.md), a split successful list has kernel $J$ in the three copies of the list domain. For $U\le J$ put $c(U)=\dim H_0(U)-\dim H_1(U)$, where the two list spaces impose vanishing on $U$ for split and original arrows. Call $U$ locally live if an original list induces an injection on $J/U$. Genuine liveness requires an injection on the entire domain modulo $U$.

**Theorem.** Over each fixed finite field there are stable diagonal triples with a common cross term of distance $\Omega(g)$ in row rank from every change of splitting, in the single-indecomposable class of [Short lists](short-prefix.md), with these properties.

1. For length $g$ and cutoff $1.4g$ the local version of the three-price maximum is at least $.78g^2$ for large $g$. On the subfamily used, every map from $J/U$ into the first bottom can be prescribed, with the second output zero.
2. The actual list ratio is at most $q^{O(g)}$. On this same subfamily the fraction of genuinely live subplanes is at most $q^{-.78g^2}$.

Thus the local test fails even when it can realize a whole square matrix space. The missing cost concerns how the images on a complement fit together with the images on $J$.

## Choice of arrows

Take $g$ through multiples of 1000. Use a first bottom $D$ of dimension $b=.7g$. Choose nested uniform spaces
$$
 H\subset H'\subset(D^*)^3,\qquad
 d=\dim H=.39b,\quad d'=\dim H'=.40b .
$$
Use first tops $X=H^\perp$ and $X'=(H')^\perp$ in $D^3$, with coordinate arrows $R,R'$. Write $e=d'-d=.007g$. Independently take uniform arrows $S:V\to W$ of dimensions $.6g,1.5g$. The convention for stability is strict expansion by the ratio of target dimension to source dimension on nonzero proper subspaces, and full joint image.

With probability tending to one $R,R',S$ are stable, and the coordinate maps $H'\to D^*$ expand by at least $2.5$ on all planes. Indeed all four marginals are uniform triples up to bases and conditioning the stacked column to be injective where needed. For source and target sizes $a,c$ the expected number of $t$-planes carried inside a $z$-plane is at most
$$
16q^{t(a-t)-(3t-z)(c-z)}.
$$
At $z=\lfloor ct/a\rfloor$ this is at most $16q^{(1-3c/a+(c/a)^2)t(a-t)}$. All four ratios are strictly between the roots of the quadratic. Sum over $0<t<a$ and use the full-row and full-column probabilities. In particular the subobject is indecomposable since two proper summands cannot both have larger slope than the whole.

Impose also expansion by $2.6$ for $R^*$, by the same calculation on the independent uniform model before conditioning. Changing the basis of $X$ does not affect this event.

## A large set of split witnesses

Let $A=[A_1\ A_2\ A_3]$ denote $R[a]$ for a uniform list $a:k^g\to X$. Its columns in triples are independent uniform samples of $X$. It has full row rank except with probability at most $q^{b-g}$, since each nonzero functional imposes at least one equation per sample by full joint image.

Write $H_i':k^{d'}\to D^*$ for the coordinate maps of a basis of $H'$. The map
$$
 \operatorname{End}(D)\to k^{d'\times g},\qquad
 M\mapsto\sum_i(H_i')^t M A_i
$$
is onto with probability $1-q^{-\Omega(g)}$. Indeed a nonzero annihilator $B$ of rank $t$ would give $\sum_i H_i' B A_i^t=0$. For unconstrained columns of $A$ this test has rank at least $2.5bt$ by expansion on the image of $B$. It uses only $t$ combinations of the samples, obtained using a row basis of $B$. Those combinations are independent uniform draws from $X$ in the constrained model, losing at most $dt$ equations. There are at most $4q^{t(d'+g-t)}$ choices for $B$ of rank $t$. Now $2.5b-d-d'-g=.197g>0$, proving the assertion.

For each such $A$ take the split list $(a,0)$ and $J=\ker A$, of dimension $j=2.3g$. Every map $J\to D$ extends to a row $L$ on the full domain. By surjectivity choose $M$ so that $L+MA$ has all its sample triples in $X'$. This gives the prescribed restriction. Hence if the cross row vanishes on $(X')^3$, all $u=1.6g$ planes $U\le J$ pass the local test with arbitrary first output on $J/U$.

## A common nonsplit choice

Take cross arrows $Z:X\to W$ vanishing on $X'$, all with image inside a fixed $.01g$-plane $W_0\le W$. Their joint row rank is at most $.01g$. The connecting rank $c(U)$ is at most $eg$ by factoring the first list through $X/X'$ before applying the cross maps.

To see that this freedom is genuine choose $W_0$ disjoint from a common obstruction as follows. A change of splitting has form $S_i F+G R_i$. If it vanishes on $X'$ then $(F|_{X'},-G)$ is a morphism from $R'$ to $S$. It vanishes since a nonzero image would be a quotient of slope at most $1/2.6$ and a subobject of slope at least $2.5$ (the joint row of $R'$ is onto). Thus $G=0$ and $F$ factors through $X/X'$. If all images are in $W_0$, require that no nonzero vector of $V$ has all three images in $W_0$. This holds with high probability for fixed $W_0$ by the union bound $q^{.6g-3(1.5g-.01g)}$. Then $F=0$. Our cross space therefore injects into the extension quotient and has dimension $3e(.01g)=.00021g^2$. The number of classes admitting a representative of row rank at most $r$ is bounded by $q^{r(3\dim X+\dim W)}$ by factoring. Taking $r=\lfloor .00002g\rfloor$ leaves a class outside this set. Fix it once for all the lists.

## The true count and the missing probability

Use [the mixed moment theorem](mixed-moments.tex#L36-L111) at
$$
 m=.6,\quad\lambda=.7,\quad r=7/30,\quad
 \beta=2.6,\quad\sigma=2,\quad\zeta=.3,\quad \tau=17/45.
$$
Here the relation inequality for $S$ follows from expansion by $2.5$. The linear bounds are $A=97/75$ and $B=13/30$, both above $\tau$. The quadratic right side minus left side is
$$
 B-\tau+(A-B-1.6\tau)t+.91\tau t^2,
$$
positive on $[0,1]$. Thus the split list count has log
$g\dim X+Lg^2+O(g)$ for $L=(7/30)(1.6-7/30)=287/900$, and the original count is bounded above by the same expression.

The split successes $(a,0)$ used above have probability at least $q^{-Lg^2-O(g)}$ in the split-success law. All their $u$-planes pass the local test. Pigeonholing the $eg+1$ possible costs gives a local cell with score at least
$$
 u(j-u)-Lg^2-eg-O(g)=(1.12-L-.007)g^2-O(g).
$$

Now draw $A$ uniformly conditional on the good event in the surjectivity argument and $U$ uniformly in its kernel at dimension $u$. For any fixed plane $U_*$ in the support, restriction of first lists to $U_*$ as maps into $D$ is onto, since it already is onto on a containing good $J$. Explicitly, freeze a good row $A_*$ with $U_*\le\ker A_*$. For arbitrary $P:U_*\to D$, extend it to a row $L$. Solve the endomorphism equations using this fixed $A_*$ with right side $-\sum_i(H_i')^t L_i$. Then $L+MA_*$ belongs to the row space of lists in $X'$ and restricts to $P$. Since $X'\subset X$, this proves surjectivity for the independent fresh draw $A$ from all lists in $X$, with no conditioning on its kernel. Thus the chance $A$ kills $U_*$ before conditioning is $q^{-bu}$. Selecting that plane among the $u$-planes of $J$ costs at least another $u(j-u)$ in the negative logarithm. In particular every atom has mass at most $2q^{-bu-u(j-u)}$.

If $U_*$ is genuinely live then the space of original lists killing it has dimension at least $g\dim X-bu-eg$, using only first lists in $X'$. A fraction at least $q^{-2b}$ of these attain that exact kernel, by the finite-field minor bound, and lists for distinct exact kernels are disjoint. The original count just proved therefore bounds the number of genuinely live planes in the support by $q^{Lg^2+bu+eg+O(g)}$. Multiplication by the atom bound gives probability at most
$$
 q^{-(1.12-L-.007)g^2+O(g)}.
$$
This establishes both claims. In this regime the proposed local replacement loses a quadratic exponent despite charging the connecting rank, averaging over actual split kernels and using the full split denominator.

For a direct explanation, on any genuine witness the output modulo $D\oplus W_0$ has rank at least $2b-b-.01g=.69g$. Every arbitrary local prescription constructed above has rank zero there. Extending an injection inside the marked kernel to the ambient quotient must pay for those missing directions. The example is a counterexample to the local relaxation only.

## Sharpness at every growing rank tolerance

Require the **same** original list to kill $U$, inject $J/U$ and have rank at least $3g-\dim U-t$. Write $T_t$ for the three-price maximum using that event. Then universally
$$
 T_t\le\log_q(F_1/F_0)+y+3gt+\log_q(4(t+1)).
$$
Indeed relax to existence of the rank threshold. The cell mass is at most the sum of $q^{-c(U)}|H_0(U)|/F_0=|H_1(U)|/F_0$ on eligible planes and at least $q^{T_t}$ for a maximizing cell. A fraction $q^{-y}$ or more attains maximum rank by a minor. Each attaining list is successful and its kernel contains $U$ in codimension at most $t$, allowing at most $4(t+1)q^{3gt}$ choices.

**Matching order.** Keep $S$, let $g$ run through multiples of 30, $b=.7g$, $h\to\infty$ integral with $h\le b$, cutoff $b+h$. We construct
$$
 T_{h+12}\ge gh-O(g),\qquad \log_q(F_1/F_0)\le O(g).
$$
This gives order $gt$ for every growing tolerance up to $.7g$ by taking $h=t-12$.

Write $D=(k^a)^3$, $a=b/3$. Let $H'$ consist of $(\iota_1 z,\iota_2 z,\iota_3 z)$ for $z\in k^a$, with $\iota_i$ the block inclusions in $D^*$. Use a codimension $e=\lfloor h/100\rfloor$ parameter subspace for $H$. Define $X',X,R',R$ by annihilators as before. All $M=\operatorname{diag}(B,B,B)$ with arbitrary $a$-square $B$ preserve $X'$ on applying $M$ to each coordinate.

For $E\le D^*$ relations in $H'\cap E^3$ have dimension at most $\dim E/3$ by disjoint supports. Hence both adjoint triples expand by $8/3$ or more. Taking annihilators gives slope at most $3/8$ on nonzero quotients of $R'$. Thus there is no nonzero morphism to $S$. As above the cross maps vanishing on $X'$ have image of dimension at least $(3\dim W-\dim V)e$ in the extension quotient, permitting a choice at row rank distance $\Omega(h)$ by rank factorization.

The mixed-moment bound applies with $\beta=2.6$ and $r=h/(3g)$. Here $B-\tau=2(.6-r)-.3-(1.6-2r)/3$ is minimized at $7/30$ and positive there. The coefficient $A-B-1.6\tau$ is positive at zero and increasing. Thus
$$
 \log_q F_0=g\dim X+(h/3)(1.6g-h/3)+O(g),\quad
 \log_q F_1\le\log_q F_0+O(g).
$$

Take split witnesses $(a_0,0)$ with $a_0$ mapping into $X'$. For a fraction $1-o(1)$, $A=R'[a_0]$ is onto and the endomorphism test above is surjective by the same union bound with margin $3b-2a-g>0$. Thus at every $U\le J=\ker A$ of dimension $3g-b-h$ a first list in $X'$ gives a row $L$ injecting $J/U$. Add $MA$ as above. This preserves the restriction and the vanishing of the cross term.

On a fixed section of $A$ the new map has form $L_0+M$. For uniform $B$ a vector $(v_1,v_2,v_3)$ whose entries span dimension $i$ lies in its kernel with probability at most $q^{-ai}$. At most $q^{ai+3i}$ vectors have that type by factorization. The expected kernel size is at most $\sum_{i=0}^3 q^{3i}\le q^{11}$. Some choice therefore attains rank at least $b-11$, proving the simultaneous test.

The witness mass loses $eg$ for restriction to $X'$ and the connecting cost is at most $eg$. Sorting by that cost gives
$$
 T_{h+12}\ge(3g-b-h)h-(h/3)(1.6g-h/3)-2eg-O(g)\ge gh-O(g).
$$
The quotient here is decomposable. The single imaginary indecomposable subobject remains unchanged. Thus bounded slack is harmless, but every growing slack can cost superlinear order even with simultaneous local injection.
