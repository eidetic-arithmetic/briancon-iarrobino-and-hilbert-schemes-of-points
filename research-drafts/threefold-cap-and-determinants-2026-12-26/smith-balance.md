# Arithmetic Smith balance from projective lines

**Publication research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic).

This proves the missing fixed-field stability of the determinant count on the first mixed ternary interval. It also works at higher contact when enough lines are available.

## Theorem

Take independent uniform coefficients in a $b$ by $b$ matrix $P$ over $\mathbb F_q[[x,y,z]]$, with $b\to\infty$. On the generic line let $p_i$ count Smith exponents at least $i$ and $a_N=\sum_{i\le N}p_i$. Allow $N=\infty$. Put
$$
 G(u)=u^2+\binom d3+\binom d2(u-d),\quad
 M(u)=d+(u-d)^2,\qquad d=\lfloor u\rfloor .
$$

Fix an integer $j\ge2$ and $j<s<j+1$. Suppose there are $j+2$ projective lines over the field with no three concurrent. **For $j=2$ every finite field works** by taking the three coordinates and their sum as the equations. More generally $q\ge j+1$ suffices by taking dual points on a nonsingular conic. The field may vary.

Among matrices with $a_\infty\ge(s-o(1))b$, outside a strict saving,
$$
 \sum_{i=1}^j(b-p_i)+|p_{j+1}-(s-j)b|+\sum_{i>j+1}p_i=o(b).
$$
Precisely, for each fixed positive tolerance on the scale $b$, the part violating the conclusion has probability at most $q^{-(G(s)+\epsilon)b^2}$ for some $\epsilon>0$ and all large $b$. The same upper bound holds when conditioning the event by $a_N\ge(s-o(1))b$ instead and using the profile truncated at any $N\ge j+1$, by free completion and containment. Probabilities here are absolute.

The total probability exponent is sharp by [contact, Theorems 1.1 and 1.2](contact.tex#L82-L99). A large rank drop upon specializing to interpolation nodes could spoil the geometric argument. We control those nodes with a separate moment before using entropy.

## An extra summand tests a fixed direction

For fixed $S$ and a rational direction $u$ let $a_S^u$ be the truncated sum there. For any fixed $\delta>0$ the event
$$
 a_\infty\ge(s-o(1))b,\qquad a_S^u\ge(s+\delta)b
$$
has a strict saving, uniformly in the direction. Rotate it to the $x$-axis. Set $L=G'(s)$. We choose a fixed small $\theta>0$, then a sufficiently large fixed $T$. Take $D\sim\sqrt{2Lb}$ and
$$
 W=(\mathfrak m^{D-T}/\mathfrak m^D)
          \ \oplus\ (R/(y,z,x^S))^{\lfloor\theta b\rfloor}.
$$
Only the last $T$ layers are used, so $\dim W=O_{T,S,\theta}(b)$. The [matrix identity](capped.tex#L81-L113) and [comparison for arbitrary commuting operators](capped.tex#L140-L164) give
$$
 \log_q \mathbb E q^{\nu_W(P)}
 \le\max_{\mathcal C}(\nu_W(P_{\mathcal C})-\operatorname{codim}\mathcal C)+o(b^2).
$$
Here $\nu$ denotes nullity on $W^b$, and $P_{\mathcal C}$ is generic on an irreducible geometric cylinder. One may take the components of exact nullity strata. The [band argument](contact.tex#L388-L427) gives
$$
 \nu_W(P)/b^2=L\,a_T(P)/b+\theta\,a_S^u(P)/b+o(1)
$$
on both sides, uniformly at fixed cutoffs. Indeed the free layers range in size between $\binom{D-T+2}2$ and $\binom{D+1}2$, both $Lb+o(b)$.

Write $a=\operatorname{ord}\det(P_{\mathcal C})/b$, $z_0=a_S^u(P_{\mathcal C})/b$ and let $r$ be the cube root of six times the covolume of the Newton polyhedron scaled by $1/b$. We have $r\ge a\ge a_T/b$. Every point $\beta$ of that scaled polyhedron satisfies
$$
 \beta_x+S(\beta_y+\beta_z)\ge z_0 .
$$
Indeed write the matrix as its restriction to the axis plus a matrix with entries in $(y,z)$. In a determinant term using $l$ columns from the latter, each complementary minor on the axis has order at least $a_S^u-Sl$ by Smith form. This proves the halfspace even for singular restrictions.

By [the Newton theorem](newton-three.tex#L64-L82) the normalized geometric objective is at most
$$
 La-G(r)+\theta z_0+o(1).
$$
At $\theta=0$ its upper bound $Ls-G(s)$ can only be approached with $a,r\to s$ by strict convexity, coercivity and monotonicity. In that case $\limsup z_0\le s$. Otherwise the missing region contains both the simplex of radius $a$ and a fixed positive volume outside it near the $x$-axis, by the halfspace inequality. Thus there is a uniform gap from $Ls-G(s)$ when $z_0\ge s+\delta/2$, independent of $T$. As $z_0\le S$, choose $\theta>0$ so small that the objective on all cylinders is at most
$$
 Ls-G(s)+\theta(s+\delta/2)+o(1).
$$
Now fix $\epsilon>0$ with $L\epsilon<\theta\delta/4$. By the [long-factor lemma](contact.tex#L429-L492), at sufficiently large fixed $T$ the event $a_\infty\ge(s-o(1))b$ and $a_T<(s-\epsilon)b$ already has a strict saving. On the rest, Markov's inequality for this moment proves the claim. The larger cutoff $T$ used here can depend on the interpolation cutoff $S$ below.

## Interpolation with all the node jets

Fix $S\ge j+2$. Take $m=j+2$ lines as in the theorem and the $\binom m2$ pairwise intersection points, called nodes. A point represents a vector line and a projective line represents a vector plane. Set
$$
 \psi=\frac{j+3}{2},\qquad R_S=\sum_{l=0}^{S-1}(l-j)_+,
 \qquad D_l=\binom{l+2}2\ (l\ge0),\quad D_l=0\ (l<0).
$$
Prescribe the generic Smith profile through $S$ and the Smith profiles through $S$ at the nodes. Write $A=a_S$, $r_0=p_{j+2}$, and let $E$ be the average over nodes of the sums of squares of their Smith columns. The negative log probability of these data is at least
$$
 \frac{\psi}{2} A^2-\left(\frac{\psi}{2}-1\right)E
 - b^2\sum_{l=0}^j(1+l\psi-D_l)
 +\left(1-\frac{\psi}{m}\right)r_0^2-o_S(b^2).                 \tag{1}
$$
Only nonempty data need be considered. Use base-$q$ Shannon entropies of a uniform ternary jet subject to those data. All averaging below is over the chosen arrangement. No symmetry of its configuration is required.

Let $H_1$ be mean entropy of a node jet, $H_P$ mean entropy of a plane jet, $H_*$ mean joint entropy of the $j+1$ node jets on one plane. Then
$$
 H_1=Sb^2-E+o_S(b^2),\qquad
 H_P\le \binom{S+1}2 b^2-(A^2+E)/2+o_S(b^2).
$$
Indeed invertible left and right series operations preserve all the specified profiles, and on one node they act transitively on its Smith orbit because axis units lift. The marginal is uniform there. Successive residual square rank counts give the orbit formula, losing $O_S(b)$ at most. For any incident node the plane determinant must have order at least $A$ on every completion, by specialization of the generic jet rank. Complete above the jet randomly. The node exponents become exactly their truncated values with probability bounded below by the invertibility product, by filling the last residual block. Apply [the plane order bound](plane-determinants.tex#L77-L94) with that node as axis. This bounds the size of the possible plane support, hence its entropy. Average over incidences.

Let $H_{\rm nodes}$ be joint entropy at all nodes. Then
$$
 H_{\rm nodes}\le H_1+\psi(H_*-H_1).                         \tag{2}
$$
Expose planes in a uniformly random order independent of the data. On a fixed plane the mean entropy of a subset of $i$ nodes, averaged over uniform subsets, is concave in $i$ by conditioning. After the first plane, the $i$ old nodes on the next plane form a uniform subset conditional on that plane and its position. The mean cost for its new nodes is therefore at most $(j+1-i)/j$ times the difference between the full and the mean single-node entropy on it. Summing gives (2), since every new node is counted once and $(\binom m2-1)/j=\psi$.

Let $H_{\rm rest}$ be joint entropy of all plane jets conditional on all nodes. We need two upper bounds
$$
 H_{\rm rest}\le m(H_P-H_*),\qquad
 H_{\rm rest}\le mR_S b^2-r_0^2+o_S(b^2).                    \tag{3}
$$
The first is subadditivity, conditioning each plane only on its own nodes. For the second, a binary form of degree $l$ has $(l-j)_+$ free coefficients after its $j+1$ evaluations. All coefficients through degree $j$ on the ambient space are determined by the nodes. Indeed for degree $j$ the product of the equations of the lines missing a given node interpolates that node. For lower degrees multiply by a suitable form to reach degree $j$, extending scalars if necessary.

At degree $j+1$ the kernel of the node evaluations has basis the $m$ products of all but one line equation. Each product vanishes on every other plane and restricts nontrivially on the omitted one. This proves independence, and the dimension follows by interpolation or by divisibility by the product of all $m$ equations for any form vanishing on all planes. Thus we can specify the degree $j+1$ residual plane data by $m$ independent matrix coordinates before imposing the profile. Expose all but one of these, leaving a matrix $Z$. On the generic line the remaining coefficient is a nonzero scalar times $Z$ plus known data. The degree $j+1$ residual Smith block is
$$
                       B+Q Z R
$$
over the direction field, with $Q$ of full row rank and $R$ of full column rank determined by **earlier degrees**. The nonzero scalar is absorbed in $Q$. Indeed after lifting Smith changes of basis from the preceding jet, elimination of the earlier pivots contributes only in higher degree to this block.

To impose corank $r_0$ choose pivot columns of $Q$ and pivot rows of $R$, expose all other entries of $Z$, and multiply the block on both sides by the inverse pivot matrices. The unexposed square now occurs additively without transformation. A maximal invertible minor of the resulting block determines the opposite $r_0$ by $r_0$ square by the Schur complement once entries outside that square are given. Uniqueness over the direction field suffices for ground-field counting. The minor choices cost $O(b)$. This charges $r_0^2$ in the second bound of (3). All higher plane data are bounded by their full free sizes. No independence conditional on satisfying the profile has been assumed.

The cost left outside all planes in degree $l$ is at most $D_{l-m}b^2$ by divisibility. Use (2), then combine the two bounds (3) with respective weights $\psi/m$ and $1-\psi/m$. The term $H_*$ cancels. The full entropy is at most
$$
 \psi H_P-(\psi-1)H_1+
 (m-\psi)R_Sb^2-(1-\psi/m)r_0^2+b^2\sum_{l<S}D_{l-m}+o_S(b^2).
$$
For $l>j$ one has $1+l\psi+(m-\psi)(l-j)+D_{l-m}=D_l$. Subtract from $b^2\sum_{l<S}D_l$ to obtain (1).

## Equality and the tail

Suppose a violating part has cost $G(s)b^2+o(b^2)$ in negative log probability along a subsequence. A cheaper part is excluded by the total contact bound. For each small $\epsilon>0$ first choose $S\ge j+2$ fixed large enough that $a_S/b\ge s-\epsilon$ except at a strict saving, using the long-factor lemma. Discard $a_\infty/b>s+\epsilon$ by strict increase of $G$. By the extra-summand test at this fixed $S$, discard any node with $a_S^u/b>s+\epsilon$ at a strict saving. This test can use a much longer band than $S$. Keep a most numerous joint profile through $S$ on the remaining part. This costs only $O_{S,j}(\log(2+b))$ in the logarithm. Inequality (1) applies to the entire stratum containing it.

Each node contributes at most $M(s+\epsilon)b^2$ to the mean $E$, by concentrating its sum into columns capped at $b$. Now
$$
 \frac\psi2s^2-\left(\frac\psi2-1\right)M(s)
             -\sum_{l=0}^j(1+l\psi-D_l)=G(s).
$$
Since $\psi>2$ and $m>\psi$, (1) forces $E/b^2=M(s)+O_j(\epsilon)+o(1)$ and $p_{j+2}/b=O_j(\sqrt\epsilon)+o(1)$. Every node has normalized sum of squares tending to $M(s)$ as $\epsilon$ decreases. Its normalized columns therefore approach $1,\ldots,1,s-j,0,\ldots$ in total absolute error. This stability is uniform in $S$ because a decreasing nonnegative list of bounded sum has uniformly small square tail. Any coordinatewise limit with sum at most $s$ and square sum $M(s)$ is the unique concentrated list, and uses the entire mass.

In particular the multiplication matrix on the length-$j$ jet at every node has rank $jb-a_j^u=o(b)$ in the successive limits. Each coefficient of degree below $j$ at that node is a submatrix and has rank $o(b)$. Interpolating on the fixed nodes gives the same bound for every coefficient matrix below degree $j$, hence $jb-a_j=o(b)$ on the generic line. To finish with the correct order of limits, fix any desired tail tolerance $\tau>0$ and choose a fixed $S_0$ by the long-factor lemma so that $a_\infty-a_{S_0}\le \tau b$ outside a strict saving on the central range. This follows by requiring $a_\infty/b\le s+\tau/2$ and $a_{S_0}/b\ge s-\tau/2$. Discard this exceptional part before the preceding argument, take $S\ge S_0$, and bound
$$
 \sum_{i>j+1}p_i\le S_0p_{j+2}+\tau b .
$$
Let $\epsilon$ decrease, then let $\tau$ decrease. This proves the theorem.

At $j=2$ the new lower bound (1) is $5A^2/4-E/4-b^2/2+3p_4^2/8-o_S(b^2)$. The coefficient of $E$ explains the need to control arithmetic specialization. The positive coefficient of $p_4^2$ comes from the unused cubic coordinate.
