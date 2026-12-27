# The two orientations at the first mixed ternary cap

**Publication research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic).

## Theorem

Use the punctual setting and cost convention of [the cap theorem](unrestricted-three.tex#L32-L74). Write $R=k[[x,y,z]]$, $\mathfrak m=(x,y,z)$, $F=R^e$, $A=F/I$ of length $n$, $M=A^*$, $\Lambda=e(6n/e)^{2/3}/2$, $n/e\to\infty$. Fix
$$
 1/7<c<1/5,\qquad v=(1-5c)/2,\qquad k_0=c-v,\qquad J=I:\mathfrak m^2 .
$$
A leading family for the socle cap $(c+o(1))\Lambda$ has cost $(2c-4c^2+v^2+o(1))\Lambda^2$. On every such family
$$
 \boxed{\quad\max\{\dim\operatorname{soc}(F/J),\ \mu(\mathfrak m^2J)\}
                    =(1-v+o(1))\Lambda.\quad}                  \tag{1}
$$
This includes every finite field, even at fixed field size. A fixed fractional violation has a strict leading loss. All the initial conclusions of [Two forced layers, Theorem 1.1](mixed-two.tex#L44-L75), including the separate base and fiber costs on leading strata, hold on this entire interval. At $c=9/50$ the maximum in (1) is $.95\Lambda+o(\Lambda)$.

We supply the arithmetic input to the [working classification](notes-2026-12-26/astra-subcritical-more.md#classification). We give the argument over finite fields with uniform estimates. The assertions on ranks, lengths and dimensions pass to geometry by the [spreading and point-count comparison](spectrum.tex#L372-L392) recalled below.

## Quadratic matrices at equality

Here use actual integer ranks. Let $B$ be a $b$ by $b$ homogeneous ternary quadratic matrix of generic rank $k$, with $k,b-k$ proportional to $b$. Its count costs at most $7bk-k^2+o(b^2)$. Outside a fixed quadratic saving for each fixed proportional violation, one of its two joint coefficient supports has dimension $k+o(b)$, and **every nonzero linear combination of its six coefficient matrices** has rank $k+o(b)$.

We use the [binary factorization and two conditional counts (5) and (6)](notes-2026-12-26/astra-subcritical-more.md#arithmetic-rigidity-in-the-first-mixed-ternary-case). To recall how they apply, write $\xi_i$ for the deficiency from $k$ at axis $i$, $u=b-k$, and $\eta=k-l$ for the deficiency on each binary plane of rank $l$. The saturated binary column factor has degrees $0,1,2$ with multiplicities $a,x,d$, and the other factor has complementary row degrees. Start with axis 1, expose planes 12 and 13 by (5), then plane 23 by (6) in a transposed or original factorization with $a\ge d$. The saving from $7bk-k^2$, up to logarithmic error, is at least
$$
 \sum_i\xi_i^2-\xi_2\xi_3+
 a_{12}d_{12}+a_{13}d_{13}+(b-l_{23})x_{23}
                 +\sum_{\rm planes}\eta(2u+\eta).
$$
All degree and rank data cost logarithmically to stratify. Permuting axes shows that every edge, in the orientation chosen for (6), has $x=o(b)$ and $ad=o(b^2)$ by using that same orientation in (5) in another ordering. Hence $a=k-o(b)$. The constant columns together with the coefficients of the few remaining columns give joint image of dimension at most $k+o(b)$ in that orientation.

Here is the cost of incompatible orientations. Two edges have the same orientation. Transpose the whole matrix if necessary to make it common image. The three axis images together then have dimension $k+o(b)$ because the shared axis already has rank $k-o(b)$. If the third edge has common row support, start the count at one of its ends and expose this edge first. Given the first axis, spaces containing both axis images with dimension $k+o(b)$ cost $o(b^2)$ to choose by the Grassmannian formula. In the transposed binary factorization used for this edge the terminal matrix is $F_hG_h$ with $F_h$ injective, so the rows of $G_h$ must belong to that prescribed space. All but $d=o(b)$ of these rows are free terminal coefficients in the one-end count before imposing terminal rank. Replacing the terminal rank test by this condition costs at least $(l-d)(b-k-o(b))$ instead of $o(b^2)$. The initial frame choices and division by the change-of-basis group in (5) are unchanged, since the condition is on the actual terminal matrix. The other two edges retain their original upper bounds. This loses $k(b-k)+o(b^2)$ and proves agreement.

Once a joint row or column support of dimension $y=k+o(b)$ is chosen, the unrestricted six rectangular matrices cost $6by$ and the support costs $y(b-y)+O(1)$. Their sum is already $7bk-k^2+o(b^2)$. Each nonzero fixed coefficient combination is uniform rectangular in this upper count, so any fixed proportional rank loss costs a quadratic amount even after summing over $q^6$ combinations. This proves the last assertion.

## Return to actual generators

We argue on any hypothetical leading family violating a conclusion, stratifying by bounded lists of integer ranks and lengths of polynomial size. Errors tending to zero may be chosen diagonally. The type satisfies $\mu(M)\sim c\Lambda$ by strict increase of the cap curve. By [stability](unrestricted-three.tex#L419-L465) and [the exceptional-span argument](mixed-two.tex#L77-L102), record and fix a span $H\subset M$ of $o(\Lambda)$ generators so that
$$
 U=M/H\subset W=(W_D+H)/H,\qquad W_D=(F/\mathfrak m^D F)^*,\qquad D\sim(6n/e)^{1/3}.
$$
This costs $o(\Lambda^2)$, including if we later enlarge $H$ by $o(\Lambda)$ generators. Given $H$, the quotient determines $M$. Fix $b=\mu(U)\sim c\Lambda$.

Use the [normalized relation incidence](interior.tex#L306-L344). Sample a uniform $b$ by $b$ series matrix $P$ to depth $D$. Count ordered minimal lists of $U$ killed by $P$, averaging over $P$ and summing over the retained $U$. Each $U$ contributes between an absolute positive constant and one by Nakayama. Conditional on a list, the rows are independent uniform relations. For fixed $P$ all lists together number at most
$$
 q^{\nu_W(P)}\le q^{(1+o(1))\Lambda a_D(P)}
$$
by subquotient monotonicity, transposition and [the band bound](contact.tex#L388-L427). The [contact cost](contact.tex#L82-L99) gives probability at most $q^{-b^2G(a_D/b)(1-o(1))}$ for each growing prescribed sum, with bounded sums harmless. The strictly concave function $x-c^2G(x/c)$ has unique maximum at $x=2c+v$ and maximum value $B(c)$. Its quadratic upper bound discards unbounded $a_D/\Lambda$. Consequently $a_D/\Lambda\to 2c+v$ in the normalized count outside a strict saving for fixed deviations.

The [arithmetic Smith theorem](smith-balance.md#theorem) at $s=2+v/c\in(2,3)$ now gives
$$
 p_1,p_2=b-o(\Lambda),\qquad p_3=v\Lambda+o(\Lambda),\qquad
 \sum_{4\le i\le D}p_i=o(\Lambda).                            \tag{2}
$$
Indeed on successively narrower central ranges the list multiplier is at most $q^{(2c+v+o(1))\Lambda^2}$, so any extra fixed quadratic probability cost is impossible on a leading part.

All constants of relations vanish by minimality. The coefficient matrices of the linear part each have rank $o(\Lambda)$ by (2), specializing the rank of the generic linear matrix. The rows of that part are independent uniform samples in the space of first-degree relations
$$
 R_1=\ker((\mathfrak m/\mathfrak m^2)\otimes U/\mathfrak m U\to\mathfrak m U/\mathfrak m^2U).
$$
Every such relation lifts because the chosen list generates $U$. If $\dim R_1$ were a positive fraction of $\Lambda$, the rectangular rank count would force their joint rank as a list to be a positive fraction except at a strict saving. Thus $\dim R_1=o(\Lambda)$. Enlarge $H$ by lifts of the coefficient support of $R_1$. In the new quotient there are no first-degree relations, because deleting top generators projects the first-degree kernel onto the new kernel. Fix this enlarged $H$ and repeat the incidence, retaining (2) with the new $b$. Every fixed truncation of the original module changes in length by only $o(\Lambda)$ under this deletion, since $H$ has $o(\Lambda)$ generators. In particular $\ell(M/\mathfrak m^2M)=4c\Lambda+o(\Lambda)$.

Put $V=\mathfrak m^2/\mathfrak m^3$, $X'=U/\mathfrak m U$ and
$$
 K'=\ker(V\otimes X'\to\mathfrak m^2 U/\mathfrak m^3 U).
$$
The quadratic rows are now independent uniform elements of $K'$ conditional on a list. The generic rank of the quadratic matrix is $k=b-p_3=k_0\Lambda+o(\Lambda)$. Its dimension bound, including the zero constant and linear terms, gives total probability cost at least
$$
 10b^2-7bk+k^2=b^2G(2+p_3/b)=b^2G(s)+o(\Lambda^2).
$$
Hence all equality conclusions for quadratic matrices hold outside a strict saving. In particular contraction of $K'$ by every nonzero direction of $V^*$ has rank at least $(k_0-o(1))\Lambda$, since its image contains the corresponding sampled coefficients. This assertion is independent of the generating basis. We may keep a leading family satisfying it.

## Determine the base before counting flags

Use [the deletion and addition lemma](mixed-two.tex#L181-L248) in the full finite-support dual modulo the fixed $H$, with $Q=\mathfrak m^2$, $w=4$ and jet depth **three**. Indeed $U/QU$ is free over $R/Q$, and its relation module modulo $\mathfrak m^3$ is precisely $K'$ with the contraction lower bounds just proved. These are exactly the hypotheses of the pair count, with $\mathfrak m^3=\mathfrak m Q$. Neither the order ceiling nor the cutoff $3/17$ from the earlier argument is needed. The unrestricted cap bound applies on inverse images of length $n+O(\Lambda)$. The [full-dual identity](mixed-two.tex#L157-L179) gives
$$
 \ell(J/\mathfrak m^2J)/\Lambda=B'(c)+8c+o(1)=2-5v+o(1).
$$
Now [the base and fiber argument](mixed-two.tex#L275-L317) applies unchanged. The respective normalized costs are $v(1-v)$ and $c(2-5v)-4c^2$. Both statistics in (1) are bounded above by $(1-v+o(1))\Lambda$. In particular these bounds apply even when starting on a leading stratum where both statistics are assumed too small.

## A large kernel forces a common support

Suppose the first statistic in (1) is less than $(1-v)\Lambda$ by a fixed fraction. Write
$$
 X=M/\mathfrak m M,\qquad
 K=\ker(V\otimes X\to\mathfrak m^2 M/\mathfrak m^3 M).
$$
Then $\dim K=6\dim X-\dim\operatorname{soc}(F/J)$ exceeds $k_0\Lambda$ by a fixed fraction. The same holds for $K'$ since the maps on these fixed layers have kernel dimensions $o(\Lambda)$. Put $m_0=\lfloor\eta\Lambda\rfloor$ for $0<\eta<\min(k_0/3,v/7)$.

We spell out the adaptation of the [sampling argument for linear relations](interior.tex#L363-L441). Conditional on any generating list, the $b$ independent uniform quadratic rows have joint rank as a list larger than $k_0\Lambda$ by a fixed fraction except at a strict quadratic saving. Thus the horizontal concatenation of the six coefficient matrices has large rank. The quadratic equality criterion forces the joint row support $Y'$ of the six matrices to have dimension $y=k_0\Lambda+o(\Lambda)$ instead. The support of all $K'$ must have that same dimension. While the sampled support misses $\epsilon\Lambda$ dimensions of the full support, the next row fails to enlarge it with probability at most $q^{-\epsilon\Lambda/6}$ by passing to the quotient tensor. Finishing with such a gap would require at least $b-y$ failures, a fixed fraction. Sum over at most $2^b$ possible failure patterns.

Take a uniform independent codimension-$m_0$ plane $X'_0$ in $X'$. With probability tending to one $Y'$ surjects onto the quotient. Given any fixed $Y',X'_0$ with that property, use the unrestricted six rectangular matrices in the support upper count above. Their $6m_0$ quotient columns have full rank up to $o(\Lambda)$ except at strict saving. Row combinations killing those columns have coefficient space of dimension at least $b-6m_0$, greater than $y-m_0$ by a fixed fraction. Applying just one remaining independent block of $y-m_0$ columns gives rank $y-m_0-o(\Lambda)$ except at strict saving. This calculation is in the upper count, so it requires no independence after restricting the actual incidence. Average over the independent plane. It follows that
* the image of $V\otimes X'_0$ misses $o(\Lambda)$ dimensions of the original target, by surjectivity of the sampled rows on the quotient up to that error,
* the kernel on $V\otimes X'_0$ has coefficient support of dimension $y-m_0+o(\Lambda)$, using the upper bound from the whole support and the lower bound from the sampled combinations.

These conclusions transfer to inverse image planes in $X$. Indeed $X\to X'$ drops $o(\Lambda)$ dimensions and the map on targets drops $o(\Lambda)$. Thus the full and restricted relation kernels project into the new kernels with cokernel of dimension $o(\Lambda)$, by lifting relations and imposing the missing target equations. A change of $a$ dimensions of a tensor subspace changes support by at most $6a$. The inverse image planes cost only $o(\Lambda^2)$ less than all planes. Since each module has comparable weight in the incidence, on a leading family at least a $q^{-o(\Lambda^2)}$ fraction of the codimension-$m_0$ planes have the two properties. The full support has dimension $k_0\Lambda+o(\Lambda)$.

## From flags to a tensor in the socle

Set $C=\mathfrak m J/\mathfrak m^2J$, $Y=\operatorname{soc}(F/J)$ and
$$
 \Phi:V\otimes C^*\longrightarrow Y^*,
 \qquad \Phi(f\otimes u)(y)=u(f\widetilde y).
$$
This is well-defined because $\mathfrak m\widetilde y\subset J$. The top $X$ maps to $C^*$ by restriction. Indeed multiplication by $\mathfrak m$ kills these restrictions. Its kernel is $o(\Lambda)$ because multiplying any such top vector by a fixed variable gives zero in $M/\mathfrak m^2M$ and this quotient is nearly free. The map on relations above is exactly the restriction of $\Phi$ composed with this projection. Identify $X$ with its image up to this negligible loss. Kernels now project onto the actual kernels on the image, and the flags retain both properties with $o(\Lambda)$ errors, dropping or adding at most $o(\Lambda)$ in codimension. The cost of choices lost under projection is $o(\Lambda^2)$ by the ordinary Grassmannian formula.

For some fixed $J$ the good image planes have full Grassmannian exponent in $C^*$. Indeed the base bound gives a fiber of full cost $c(2-5v)-4c^2$ in normalized units. Counting all minimal generating lists modulo $\mathfrak m^2M$ restores $4c^2$. This fills the whole exponent of the lists in $(J/\mathfrak m^2J)^*$. Restriction onto $C^*$ is onto with constant fiber dimension. For a fixed image plane of dimension $a$ one has at most $q^{a\mu(M)}$ possible projected lists, so the planes themselves fill the exponent since $a=\mu(M)-o(\Lambda)$.

Double count the resulting flags $X_0\subset X\subset C^*$, fixing dimensions. There is an $X_0$ with full exponent of good extensions $X$, since picking the larger plane first and then the smaller has full flag exponent. Let $Y_0$ be the support of the restricted kernel, and split
$$
 X_0=Y_0\oplus Z,\qquad C^*=X_0\oplus F_0 .
$$
Then $\dim Z=v\Lambda+o(\Lambda)$. The map $\Phi$ is injective on $V\otimes Z$ and its image there is disjoint from that of $V\otimes Y_0$ by the definition of support. Let $\pi:Y^*\to V\otimes Z$ be the inverse on the former and zero on the latter, extended linearly.

For each good extension $X=X_0\oplus P$, the kernel projects onto $V\otimes P$ up to $o(\Lambda)$ dimensions since the image from $X_0$ nearly fills $Y^*$. Its support contains $Y_0$ and has at most $\dim P+o(\Lambda)$ dimensions left in $Z\oplus P$. Hence after killing $o(\Lambda)$ dimensions of $Z$ that projection of the support lies in the graph of some $P\to Z$ modulo the killed space. Applying $\pi\Phi$ to the kernel shows that its restriction to $V\otimes P$ agrees with a scalar tensor $1_V\otimes f_P$ up to rank $o(\Lambda)$, lifting the negative graph map. Thus
$$
 F_0\to(\operatorname{End}V/k1)\otimes Z,\qquad
 x\longmapsto [v'\mapsto\pi\Phi(v'\otimes x)]
$$
has rank $o(\Lambda)$ on each such $P$ by taking the six basis inputs. It has that rank on $F_0$ by the rectangular rank bound, since these $P$ have full Grassmannian exponent and dimension $\eta\Lambda+o(\Lambda)$. Kill the coefficient span of its image in $Z$, of dimension $o(\Lambda)$, and write $Z'$ for the quotient. Then $\pi\Phi$ followed by projection is $1_V\otimes f$ for a surjection $f:C^*\to Z'$, since it is the quotient on $V\otimes Z$. Dualizing gives
$$
                 \operatorname{im}\Phi^*\supset V^*\otimes Q_0,
 \qquad Q_0=\operatorname{im} f^*\subset C,\quad
 \dim Q_0=v\Lambda+o(\Lambda).
$$

## Two endpoint inequalities

Choose $T\subset Y$ mapping isomorphically onto that tensor. Write $T_0$ for its linear products in $J/\mathfrak m J$ and $B_0,B_1$ for the inverse images of $T_0,Q_0$ in $J,\mathfrak m J$ respectively. Linear products of $T_0$ give exactly $Q_0$ in $C$. Counting the classes of $J/B_0$ and the lifts of $T$, then of $\mathfrak m J/B_1$ and the lifts of $T_0$, gives
$$
 \begin{aligned}
 \Lambda+o(\Lambda)&\ge\dim\operatorname{soc}(F/B_0)
    \ge\mu(J)-\dim T_0+\dim T,\\
 \Lambda+o(\Lambda)&\ge\dim\operatorname{soc}(F/B_1)
    \ge\dim C-\dim Q_0+\dim T_0 .
 \end{aligned}
$$
All colengths differ from $n$ by $O(\Lambda)$ by the layer bounds. The right sides sum to $(2-5v+6v-v)\Lambda+o(\Lambda)$. Both endpoints are extremal, so $\mu(B_1)\sim\Lambda$ by [the individual Betti theorem](betti.tex#L59-L78).

Each variable $x_i$ kills $Q_0$ in $\mathfrak m^2 J/\mathfrak m^3 J$. Indeed realize any $q_0\in Q_0$ by the pure coefficient at $x_h^2$ for $h\ne i$, zero at every other quadratic. Compare $x_i x_h^2$ and $x_h(x_i x_h)$ on that lift. Thus $\mathfrak m B_1=\mathfrak m^3 J$ and
$$
           \mu(\mathfrak m^2J)=\mu(B_1)-\dim Q_0
                                    =(1-v+o(1))\Lambda .
$$
This proves (1).

## Both endpoint values

The smaller of the two statistics in (1) is
$$
                 (6v+(1-10v)_++o(1))\Lambda.                  \tag{3}
$$
Indeed for a leading stratum in the first orientation, the distinct $J$ reach the sharp socle upper tail. The [upper tail structure theorem](blocks.tex#L256-L275) gives $B=J:\mathfrak m$ of negligible cost with $\mu(B)\sim\Lambda$, and $J/\mathfrak m B$ fills the exponent of planes of dimension $(v+o(1))\Lambda$. Apply the [fixed-form shadow formula](interior.tex#L567-L633) to $B'=J$ at depth two. For the other orientation, $\mathfrak m^2J$ determines $J$ by taking the double colon, so the relation upper tail gives the same argument on $B=(F/\mathfrak m^3J)^*$ and $B'=(F/\mathfrak m^2J)^*$. Now $\mathfrak m^2B'=(F/J)^*$ by that colon identity. This proves (3). Since $0<v<1/7$ the smaller value is strictly below $1-v$. At $9/50$ the pair in units of $\Lambda$ is $\{.80,.95\}$.

All these exclusions involve only constructible rank and length strata for fixed integer data. As in [the uniform transfer](spectrum.tex#L372-L386), grow the field of definition along extensions of a top-dimensional component and use Lang–Weil. In characteristic zero spread out the constructible stratum and specialize where its dimension is preserved. The base and fiber count also works directly in dimension using the open minor condition in [the list argument](mixed-two.tex#L275-L309).

## Realization at every length

Both orders of the pair (1), (3) occur at full leading cost, with any prescribed integer type $b\sim c\Lambda$, at every sufficiently large length and over every finite field. This also gives geometric realizations.

**The large relation endpoint.** Use the [exact-type construction](contact.tex#L617-L774) with exterior kernel $B$ and $u\sim v\Lambda$ of the $b$ summands having length parameter three, the others two. It gives $B/I$ dual to the sum of the ordinary truncated rings. In particular $\mathfrak m B\subset J$. The same dual calculation gives $\ell((B\cap J)/I)=4b$, already the upper bound for $\ell(J/I)=\ell(M/\mathfrak m^2 M)$ because $M$ has $b$ generators. Hence $J\subset B$, $\ell(B/J)=6u$ and
$$
 \ell(J/\mathfrak m^3 B)=3\Lambda-6u+o(\Lambda),
 \qquad \ell(J/\mathfrak m^2J)=(2-5v+o(1))\Lambda.
$$
on leading strata of this construction by the lexicographic layer count and the base formula. Thus $\mathfrak m^2J/\mathfrak m^3 B$ has dimension $(1-v+o(1))\Lambda$. Since $\mathfrak m^3 J\subseteq\mathfrak m^3 B$, this realizes the second endpoint.

**The large socle endpoint.** We give a direct construction. Reserve the pure $z$-powers in position one to adjust the length as in [the intermediate type construction](spectrum.tex#L472-L515). Put $G=(x,y)\oplus R^{e-1}\subset F$, $l=\lfloor(6n/e)^{1/3}\rfloor-6$, and use $G_i$ for the homogeneous layer in degree $i$. Set $B=G_{\ge l}$, choose a uniform $u$-plane $P\subset G_l$ with $u\sim v\Lambda$, and put $J'=P+\mathfrak m B$. Write $S_i$ for forms of degree $i$. We have $\dim G_{l+i}=\Lambda+o(\Lambda)$ for every fixed $i$. With probability tending to one,
$$
 \dim S_1P=3u,\quad \dim S_2P=6u,\quad
               \operatorname{soc}(G/J')=B/J'.
$$
For the first two assertions sample a random ordered basis and sum over nonzero polynomial relations on it. One nonzero form determines its input, and $6v<1$. For the last assertion a nonzero vector in $G_{l-1}$ has three independent products, with probability $O(q^{-3(\dim G_l-u)})$ of all lying in $P$. Lower degrees cannot contribute.

Choose $b-1$ independent uniform draws of functionals on $J'/\mathfrak m^2J'$. Let $I'\subset J'$ be the annihilator of their $R$-span. The ambient length is $(2-5v+o(1))\Lambda$ by the degree count $u+\dim G_{l+1}+\dim G_{l+2}-6u$. The restrictions to $\mathfrak m J'/\mathfrak m^2J'$ are independent with probability tending to one, since that layer has dimension $(1-3v+o(1))\Lambda>(c+o(1))\Lambda$. Hence $(J'/I')^*$ has exactly $b-1$ generators, since multiples of the functionals by $\mathfrak m$ vanish on that layer.

We claim that with probability tending to one no nonzero class $y_0\in G_l/P$ has all its quadratic products in $I'$ (for any lift). The products modulo $\mathfrak m^2J'$ are the classes in $G_{l+2}/S_2P$. Given $P,y_0$ the failure probability for this class is
$$
 q^{-(6-\tau)(b-1)},\qquad
 \tau=\dim\{f\in S_2:f y_0\in S_2P\}.
$$
For $\tau=0$ sum over $q^{\dim G_l-u}$ classes, using $6c>1-v$. Here is the count for the exceptional classes.

Write a basis $f_1,\ldots,f_\tau$ of the indicated forms and a random frame $p_1,\ldots,p_u$ of $P$. For some representative $y_0$ we have
$$
 f_a y_0=\sum_{i=1}^u g_{ai}p_i,\qquad g_{ai}\in S_2 .
$$
Let $L$ be the column space of $[f\mid g]$ over the rational function field, of dimension $r\ge1$, and write $z_L=\dim_k(L\cap S_2^\tau)$. There are only $q^{O(1)}$ choices of $f,L$ since a basis of $L$ uses at most six columns. Given them, the choices of $g$ cost at most $uz_L$. For a fixed matrix, solving for $r$ vector unknowns among $y_0,p_1,\ldots,p_u$ determines them uniquely from the others, by working over the fraction field in each free position. Divide by the frame count and by $q^u$ for lifts of each coset. Indeed adding a combination of the $p_i$ changes the other columns only by multiples of $f$, preserving $L$. Thus the expected number of classes for this stratum is at most
$$
 q^{(1-r)\dim G_l+(z_L-1)u+O(1)}.                             \tag{4}
$$

We use $z_L\le7r-\tau$. For $r=\tau$ this is immediate. Otherwise project to $r$ independent coordinates. The remaining $\tau-r$ rows are rational combinations of them, with coefficient matrix $A$ whose rows are independent modulo constant rows because the entries of $f$ are independent over $k$. In the $6r$-space of quadratic inputs, the loss is the rank of $A$ modulo polynomial quadratic outputs. A nonconstant multiplier alone loses at least three dimensions. In fact each column has a common homogeneous denominator after cancellation and a quadratic input gives polynomial outputs precisely when divisible by this denominator. Degree at least two loses at least five dimensions.

This covers $\tau-r\le3$. For $r=1$ and $\tau\ge5$ the forms $f_a$ have no common divisor of positive degree, so $L\cap S_2^\tau=kf$ and $z_L=1$. For $\tau=6,r=2$ we need a loss of four. If the loss is at most three then each nonconstant column has a linear common denominator and its image modulo polynomial outputs is the same three-space. The space of constant row vectors annihilating this image is exactly the space making that column constant upon combination. It has codimension at most two, since linear numerators modulo a fixed linear denominator form a two-space. The same annihilator works for both columns, including a possible constant column. This contradicts independence of the four rows modulo constants. These cases prove the bound.

After the functional test the exponent in (4), divided by $\Lambda$, is at most
$$
            (1-r)(1-7v)-(6-\tau)(c-v)+o(1).
$$
It is strictly negative except possibly when $r=1,\tau=6$. In that case every column is a constant multiple of $f$ and the equations give $y_0\in P$, excluded. This proves the claim uniformly over the field.

Since any nonzero submodule of $G/J'$ meets its socle, the claim implies $I':_G\mathfrak m^2=J'$. In particular the entire socle of $G/I'$ lies in $J'/I'$. Put $d_0=n-\ell(G/I')$ and $I=I'+R z^{d_0}e_1$ with $e_1$ the first basis vector. Here $d_0>l+3$ for all large lengths since $\ell(G/I')\le e\binom{l+2}3-l+4(b-1)$, and $I'$ contains $G_{\ge l+3}$. Thus $I\cap G=I'$ and the pure chain contributes precisely one additional socle vector, as seen by multiplication by $z$. The length is $n$ and the type exactly $b$. We recover $P$ from $I'$ by the double colon in $G$. The classes of $G_l/P$ lie in $\operatorname{soc}(F/J)$ because $J\cap G=J'$ and $\mathfrak m G_l\subset J'$. They supply $(1-v+o(1))\Lambda$ dimensions.

Finally the planes cost $v(1-v)\Lambda^2+o(\Lambda^2)$ and the lists cost $c(2-5v)\Lambda^2+o(\Lambda^2)$. Lists giving the same $I'$ lie in the fixed dual of $J'/I'$ of length at most $4(b-1)$, so their cost is at most $4(b-1)^2$. The difference gives the full cap exponent. The same construction in geometry uses the displayed incidence bounds, or the uniform transfer above.

## A sampling consequence at every depth

Put $D_h=\binom{h+2}2$, $S_h(I)=\ell((I:\mathfrak m^h)/I)$. For every fixed $h\ge3$ the two normalized limits at full cost, in the same order at every depth, are
$$
       4c+h-3+1-v,\qquad 4c+h-3+6v+(1-D_hv)_+ .
$$
Indeed $S_2/\Lambda\to4c$. In the first case the next layer has size $1-v$ in normalized units and every subsequent layer has size one by the endpoint theorem on $J:\mathfrak m$. In the other case $S_h-S_2$ is the sum of the generator numbers of $\mathfrak m^i B'$ for $2\le i<h$, using $B'$ from the dual calculation of (3). The fixed-form shadow formula gives $\min(D_i v,1)+(1-D_{i+1}v)_+$ for each normalized term, and they telescope.

Consequently for exact type $b\sim c\Lambda$ **every** discrete-time chain preserving the uniform law on the punctual kernels and moving at most $\eta\Lambda$ dimensions per step, measured by $\ell((I+I')/I)$, has worst-case mixing time at tolerance $1/4$ at least $q^{\Omega(\Lambda^2)}$ whenever
$$
      0\le\eta<\sup_{h\ge3}\frac{1-7v-(1-D_hv)_+}{D_h}.
$$
This follows from [the bounded-move and stationarity argument](components.tex#L310-L378). At a depth witnessing the strict inequality, $S_h$ moves by at most $D_h\eta\Lambda$. The two neighborhoods each have probability at least $q^{-o(\Lambda^2)}$ by realization, their complement has probability $q^{-\Omega(\Lambda^2)}$, and passage between them requires visiting that complement. At $c=9/50$, depth five gives every $\eta<13/420$.
