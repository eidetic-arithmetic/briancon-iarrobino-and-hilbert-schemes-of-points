# The two orientations on every open mixed interval

**Publication research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic).

This gives a full classification for the **ordinary / negligible-late-socle geometric problem**, in every dimension r≥3, at every open mixed interval below the constant part of the profile. It is also a reduction for the unrestricted and arithmetic problems to one test on degree-j relation spaces. The new point at j≥2 is a telescoping argument forcing an extremal endpoint even in the common-support orientation.

Use the cap on type, the notation of contact.tex, and let
$$
 D=D_j,\quad N=N_j,\quad \frac1{D+1}<c<\frac1{D-1},
 \qquad v=\frac{1-(D-1)c}{2},\quad k=c-v.
$$
Thus 0<v<c, j≥2 for r=3, j≥1 for r≥4, and F(c)=jc−Nc²+v². All displayed formulas for ranks and dimensions below are to leading order **in units of Λ**, and all costs in units of Λ².

## Classification

Write U=(F/I)^*, J=I:m^j, and C_i=m^iJ/m^{i+1}J. Then
$$
 \mu(U)=c,\qquad U/\mathfrak m^jU \text{ is nearly free over }R/\mathfrak m^j,\qquad
 \ell(J/\mathfrak m^j J)=j-(D-1)v.                              \tag{1}
$$
The base J has cost v(1−v), and the last choice over J has full cost c(j−(D−1)v)−Nc². There are two possibilities.

* First, s(F/J)=1−v and μ(J:m)=1. Put B=J:m. Then J contains mB and J/mB is a v-plane in B/mB with full Grassmannian cost. One has
$$
 \dim C_i=1-(D_{i+1}-D_i)v\quad(0≤i≤j-1),\qquad
 \mu(m^jJ)=Dv+(1-D_{j+1}v)_+ .
$$
* Second, μ(m^jJ)=1−v, s(F/m^{j+1}J)=1, and m^jJ/m^{j+1}J is a (1−v)-plane in soc(F/m^{j+1}J) with full Grassmannian cost. It determines J by taking the m^j colon. In this orientation
$$
 \ell(A_i/A_{i+1})=1-(D_{j-i}-D_{j-1-i})v,\qquad
 s(F/J)=Dv+(1-D_{j+1}v)_+ .
$$

Here $A_i=m^jJ:m^{j-i}$, $0≤i≤j$. These are the upper colon layers. The lower product layers can differ. The last quantity is strictly less than 1−v because (D+1)v<1 and D_{j+1}−D_j>1. Thus the orientations are distinct. Each endpoint costs zero to this order. The second alternative is produced by the dual last-step plane just as in interior.tex. There is no need to assume a homogeneous boundary.

## The relation-space test sufficient without any late-socle assumption

Assume the sharp cap bound at all neighboring caps as a black box. Given (1), put X=U/mU, V=S_j, and
$$
       K=\ker(V\otimes X\to m^jU/m^{j+1}U),\qquad u=s(F/J)=Dc-\dim K.
$$
The following test suffices in either geometry or arithmetic.

(a) K has dimension k+o(1), or its coefficient support in X has dimension k+o(1).

(b) In the common-support case, for a sufficiently small fixed η>0, a full Grassmannian exponent of codimension-η subspaces X_0⊂X has
$$
 \dim\operatorname{im}(V\otimes X_0\to m^jU/m^{j+1}U)=u+o(1),\qquad
 \dim\operatorname{supp}(K\cap(V\otimes X_0))=k-\eta+o(1).        \tag{2}
$$

Here “a full Grassmannian exponent” in the arithmetic setting allows a fraction q^{-o(Λ²)}.

The proof first treats the negligible deviation from freeness in (1). In the truncated module U/m^jU the kernel on b top generators has length o(Λ). In the map
$$
            V\otimes X\longrightarrow (J:m/J)^*
$$
multiplication factors through the restriction of these generators to C_{j−1}. The restriction X→C_{j−1}^* has kernel o(Λ), since any element in the kernel vanishes under all products of degree j−1 in U/m^jU. Thus X can be identified with a subspace of C_{j−1}^* up to dropping o(Λ) coordinates. This changes K, its coefficient support and all the tests in (2) by o(Λ). More explicitly, the map factors via the projection to its image, its kernel before projection contains the full tensor of the discarded space, and the same is true on every X_0 with that space intersected. The induced codimensions on the projected X are η+o(1) and the fibers have negligible cost. All assertions hold with these errors.

The full cost of the X-planes over some J follows from the base bound and the last-step count. Here are details to handle the nearly free case. For each J admitting one U with the listed length and type, set E=m^jU=(F/J)^*. In A=(E:m^j)/E of dimension h=j−(D−1)v, choose b arbitrary vectors. They generate a module of length at most bN. Requiring that length to be at least bN−o(Λ), and that all degree-j multiples of lifts span E modulo mE, are two rank lower bounds witnessed by the original list. They hold on a dense open or, by pressure.tex's minor lemma, at the full exponent in arithmetic. Every such list determines E again by Nakayama. The resulting U have lengths n+O(Λ), and at most b generators. If using the negligible-late-socle bound only, ensure these new U are eligible by the length observation below. With the sharp unrestricted cap taken as a black box this is automatic. Dividing by the generating lists gives cost at least ch−c²N over each such J. Thus the bases cost at most F(c)−ch+c²N=v(1−v). Conversely for each U of the specified length the lists in A generating U/E have cost c²N+o(1), since the latter has top b. This gives the opposite inequality and full fiber cost. Restriction A→C_{j−1}^* is onto, being the ordinary restriction of functionals on J/m^jJ, so the planes X have full Grassmannian exponent over an appropriate fixed J.

If dim K=k then u=Dc−k=1−v. The closed base J at full high-socle cost v(1−v) has μ(J:m)=1 by blocks.tex. The first alternative follows by betti.tex's tensor-plane lemma and its fixed-form extension in interior.tex, applied to the v-plane P=J/mB. Indeed
$$
          \mu(m^iJ)=\min(D_i v,1)+(1-D_{i+1}v)_+
$$
at every fixed i, by filtering at m^{i+1}B. The same argument gives the final layer formulas in the opposite orientation once μ(m^jJ)=1−v is proved, using the generator-side high tail and the v-plane annihilating m^jJ/m^{j+1}J in the dual endpoint. Concretely put H=m^{j+1}J, M=(F/H)^*, M'=(F/m^jJ)^*. Then mM⊂M'⊂M and M'/mM has dimension v. For all i≤j one has
$$
          (m^jJ:\mathfrak m^{j-i})\supseteq m^iJ,\qquad
          m^jJ:\mathfrak m^j=J.
$$
The last equality uses J=I:m^j and m^jJ⊂I. Consequently m^j M'=(F/J)^*, so s(F/J)=Dv+(1-D_{j+1}v)_+. The intermediate layer formulas also follow by the argument two sections below.

## Extracting a full tensor

In the support alternative set C=C_{j−1}, Y=soc(F/J), and use the joint multiplication map
$$
             \Phi:V\otimes C^*\longrightarrow Y^* .
$$
It is dual to taking products of degree j on lifts of Y. Using (2), fix a plane X_0⊂C^* with full exponent of extensions X⊃X_0. This is by double counting flags. Let Y_0 be the coefficient support of the restricted kernel. Write X_0=Y_0⊕Z and C^*=X_0⊕F_0. Then dim Z=v+o(1). On V⊗Z the map Φ is injective with image disjoint from Φ(V⊗Y_0); their sum has negligible codimension in Y^*. Choose a projection π:Y^*→V⊗Z inverse on the second summand X_0=Y_0⊕Z and vanishing on the first.

The proof of interior.tex (also astra-interior.md §3) now works with D in place of 3. For each extension X=X_0⊕P, the kernel on V⊗X projects onto V⊗P up to o(Λ). The projected coefficient support in Z⊕P has dimension at most η+o(1), projecting onto P up to o(Λ). Thus, up to o(Λ) dimensions in Z, it lies in the graph of a map P→Z. Applying π shows that the linear map
$$
 F_0\to(\operatorname{End}V/k1)\otimes Z,\qquad
 f\mapsto[v\mapsto\pi\Phi(v\otimes f)]
$$
has negligible rank on a full exponent of P-planes. By the ordinary rectangular rank estimate it has negligible rank on F_0. Quotienting Z by all nonscalar coefficients costs o(Λ), since D is fixed. Dualizing yields a space Q_0⊂C of dimension v+o(1) such that
$$
                \operatorname{im}(\Phi^*)\supseteq V^*\otimes Q_0.       \tag{3}
$$
The proof uses only (1),(2) and full cost of the base fibers, not any incidence with power series matrices.

## Telescoping the j simultaneous endpoint inequalities

Choose T⊂Y mapped isomorphically onto V^*⊗Q_0 by (3). Define
$$
 T_{-1}=T,\qquad T_i=S_{i+1}T\subset C_i,\quad z_i=\dim T_i,\quad 0≤i≤j-1.
$$
Here products use lifts to F. They are well defined since Y⊂F/J is killed by m. Thus z_{−1}=Dv and z_{j−1}=v. Let B_i be the inverse image of T_i between m^{i+1}J and m^iJ. Then m B_i=B_{i+1} for 0≤i<j−1. For every i, soc(F/B_i) contains m^iJ/B_i and, modulo that space, the lifted T_{i−1}. Therefore
$$
               1\ \ge\ \dim\soc(F/B_i)\ \ge\ \dim C_i-z_i+z_{i-1}.
$$
Summing all j inequalities gives j≥h+(D−1)v=j. Consequently every B_i is an extremal endpoint and μ(B_i)=1 by betti.tex.

Furthermore mQ_0 vanishes in m^jJ/m^{j+1}J. Indeed for any variable x_a and each q∈Q_0 choose another variable x_b and lift the pure tensor supported at x_b^j, with value q. Compare x_a x_b^j and x_b(x_a x_b^{j−1}) on this lift, using (3). Thus
$$
           m B_{j−1}=m^{j+1}J,\qquad
           \mu(m^j J)=\mu(B_{j−1})-z_{j−1}=1-v .
$$
This proves the second alternative.

For the second orientation use A_i=m^jJ:m^{j−i} so (F/A_i)^*=m^{j−i}M'. The dual endpoint computation then gives the asserted upper colon layer sizes. One should not identify these layers with m^iJ/m^{i+1}J. Indeed in the notation above B=B_0, and J/B is a plane of dimension 1−Dv in soc(F/B). Therefore the first multiplication S_1(J/B) inside B/mB has rank at most r(1−Dv), which can be smaller than 1−D_{j−1}v for r=3,j=2 and v near 1/7.

## The geometric relation-space test from determinant contact

We prove (a),(b) and the reduction to (1) for geometric families under the negligible-late-socle hypothesis. The original quotient deletion and contact arguments of astra-subcritical.md apply. Geometrically the support inequality in contact.tex §4 at the maximizing a_D/Λ=jc+v, with ψ=(D−1)/j>2, forces the balanced Smith profile
$$
 p_i=c+o(1)\ (1≤i≤j),\quad p_{j+1}=v+o(1),\quad
 \sum_{i≥j+2}p_i=o(1).
$$
Indeed the concentrated sum of squares is strictly larger for a fixed deviation, since 0<v<c. The generic line convolution matrix through order j therefore has rank o(Λ). By interpolation each coefficient matrix below degree j has rank o(Λ), so their joint row and column supports have dimension o(Λ). In the normalized incidence on W, for each generating list the rows are independent free elements of the full relation module. Their images modulo m^j are independent free elements of the truncated relation space, since the generating list spans the module. If this space had dimension ≥εΛ, the condition that all rows are supported in some o(Λ)-space in k^b would lose a fixed quadratic amount, even after choosing that space. This proves near freeness on U/H, and hence on U by lifting. Coefficient projections through degree j are unaffected by o(Λ) exceptional generators up to o(Λ) dimensions: a quotient by such generators changes each fixed truncation by length o(Λ), and the induced maps on top and on fixed-degree relation kernels have kernel and cokernel of dimension o(Λ).

The homogeneous degree j matrix P_j has generic rank k+o(1): compare the convolution through order j+1 to that obtained by dropping all earlier coefficients, an operation of rank o(Λ). Its dimension must achieve
$$
                         Dbk+k(b-k)+o(1)
$$
in surface-squared units, where in this display and the next subsection b,k can equivalently denote actual integer ranks and the error then means o(Λ²). Indeed all earlier coefficients together have negligible cost in dimension and all later ones can be bounded by their full dimension, while
$$
 N b^2 + D b^2 - (D b k+k(b-k))= C_b(jb+b-k).
$$
The rigidity lemma below now forces common image or common row support of dimension k+o(1). The degree-j rows project from the full relations onto a space containing the true homogeneous relation space K, with quotient dimension o(Λ) by near freeness. This follows by subtracting fixed lifts of a basis of the lower truncated relation space from the rows. Conditional on the generating list these rows range independently over that space. Consequently dim K≥k−o(1), and if dim K>k by a fixed amount, their joint column support has dimension >k by a fixed amount, since the list of rows has rank min(b,dim K)+o(1). Their joint row support is then k+o(1). This forces the full coefficient support of K to have that size as well: until a partial list has reached the full support up to εΛ, a new row failing to enlarge it has codimension at least εΛ/D in the relation space. Reaching only the rank k+o(1)<c−Ω(1) while missing a fixed amount would entail Ω(Λ) such failures. The upper dimension bound with a fixed joint row support k is attained by the completely free D matrices b by k in it, after choosing the support. For a generic subspace X_0 of codimension η, they project onto all Dη coordinates on the quotient, and the combinations vanishing there have joint row support k−η+o(1) by the ordinary rectangular rank estimate, since c−Dη>k−η for η small. This proves (2) by the same incidence count as astra-interior.md §2. All assertions survive the o(Λ)-dimensional projection losses just described.

These estimates also give the shape Q=m^j in the deletion argument. Indeed the same free random rows inside a fixed right or left support contract in each nonzero polynomial coefficient functional to matrices of rank k+o(1). A fixed deficiency costs a quadratic amount even allowing the bounded-dimensional choice of that functional. Thus no nonzero functional of exact degree j can vanish, or have negligible rank, on the actual degree-j relations. The exceptional low-degree support deletion in astra-subcritical.md then gives an ideal Q contained in m^j whose image in m^j/m^{j+1} is onto, so Q=m^j by Nakayama. In particular the pair argument forces h_*=F'(c)+2cN=j−(D−1)v for the enlarged ordinary ambient of that argument. For actual ordinary families this is h in (1). The next two subsections prove the homogeneous rigidity and explain the possible difference when a late span was deleted.

## Geometric rigidity for homogeneous matrices

Use actual unnormalized dimensions in this subsection. Let a square b-matrix of forms of degree j in r≥3 variables have generic rank k with k and b−k both comparable to b. Its locus has dimension ≤D_j b k+k(b−k). Any family within o(b²) of the bound has either joint image or joint row space of dimension k+o(b). For j=1 use the pencil argument of interior.tex: on any three variables the sharp dimension is 4bk−k² and every additional variable costs at most bk on a connected two-point line through a generic fixed value. One may also use the argument below with a separate mixed-block test for j=1.

For j≥2 use the hyperplane interpolation of contact.tex §4 for the single homogeneous layer. The value at a generic point costs at most 2bk−k². On a generic projective line the entire binary matrix costs at most
$$
                         (j+2)bk-k^2.                           \tag{4}
$$
To see (4), dehomogenize in a variable t and take a free k[t]-basis of the saturated polynomial column space. Choose it column-reduced, meaning the leading coefficient vectors are independent. If they are dependent, subtract polynomial multiples of lower or equal degree columns from a column of maximal degree in a dependence; this is a unimodular operation decreasing the sum of degrees. Independence gives the predictable degree of every combination. Thus the matrix factors as FG with F of column degrees d_i and G of row degrees ≤j−d_i, 0≤d_i≤j, after homogenizing. Both have rank k. Such factors cost (j+2)bk parameters before quotienting. Degree-preserving changes of basis have dimension
$$
            \sum_{i,l}(d_l-d_i+1)_+\ge k^2 .
$$
Indeed the determinant of such a polynomial change is constant, by the degree bounds in each permutation term, invertibility is open, the inverse has the same degree bounds, and the action on factorizations is free. This proves (4).

The arrangement inequality H≤h_1+(D_j−1)(H_{\rm line}−h_1)/j cannot use merely an upper bound on h_1 because its coefficient is negative. First saturate the family by constant left and right GL_b; this preserves generic rank and both support dimensions. Thus h_1=2bk−k² exactly. The interpolation bound now proves the asserted ambient dimension, and saturation of the bound forces (4) up to o(b²). It also forces the conditional dimension at the second generic point given the first to be ≤bk+o(b²). Indeed order three lines in the arrangement first so each pair shares a different node (fix r−3 hyperplanes and use three others). The third line has exactly two already known nodes. Its interpolation loss is at least
$$
        h_2-h_1-(H_{\rm line}-h_1)/j,
$$
which must be o(b²).

For the binary factorization of a generic such line, let a be the number of d_i=0, d the number of d_i=j, and x=k−a−d. Near saturation in (4) implies ad=o(b²), since j≥2 and every extreme pair costs at least one extra basis-change parameter. Moreover the preimage family of factor pairs has codimension o(b²) in their entire parameter space, by the same orbit calculation. Conditional on the factors at the first point, the second values have at least b(k−a)+b(k−d)−o(b²) parameters, because the nonconstant homogeneous columns and rows can vary freely there in the full parameter space. Passing to their product loses at most (k−a)(k−d), since a columns and d rows are fixed; a change of basis fixes these a coordinate columns and d coordinate rows. Consequently
$$
          h_2-h_1\ge bk+x(b-k)-ad-o(b^2).
$$
It follows x=o(b), and one of a,d is k−o(b). Thus two generic values have a joint image or joint row space of dimension k+o(b), with a common orientation on an irreducible family. Take D_j generic points interpolating all coefficients and compare each with the first. Their joint support in that orientation is still k+o(b). This proves the rigidity.

## Recovering the full layers after exceptional late deletion

Let H⊂U be the union of exceptional spans deleted in the proof of astra-subcritical.md, let W_L=(F/m^L F)^*, L~d as there with the fixed extra T layers, and write E=m^jU. In A=(E:m^j)/E use the subspace
$$
                    A_\#=((W_L+H)\cap(E:m^j))/E .
$$
Here U⊂W_L+H. This subspace has dimension h_*+o(1), since replacing E by E+H before taking the common kernel costs at most D_j times ℓ(H/(H∩E))=o(Λ), and quotienting by E+H loses at most that length again. It contains U/E. In the base bound above use lists in A_\# containing the fixed generators of H modulo E, costing only o(Λ²) parameters because A_\# has dimension O(Λ). One witnessing list exists by choosing the original top generators with H first. The new U contain H and are contained in W_L+H, so their late dual is generated by the images of H and the negligible-late-socle theorem applies. This gives the same full fiber argument with h_* instead of h, and X now lies in the image C'⊂C^* of A_\#. Thus dim C−dim C'≤h−h_*+o(1).

If the K-dimension alternative holds then the high-socle endpoint J:m already forces ℓ(m^{⌊d⌋}(F/I))=o(n). Indeed for a near-extremal Betti endpoint the chain argument of betti.tex §2 gives this by equality in the power-mean bound: the scaled first exit H/d tends to one in L^r, and the late volume is the expectation of the truncated upper tail of N_H. The length difference to F/I is O(Λ). In the support alternative the map (3) lands in V^*⊗(C/C_{\rm bad}) with C_{\rm bad}=(C')^⊥. Lift T as before. Now z_{j−1}≤v+h−h_*+o(1), z_{−1}=Dv+o(1). The j simultaneous inequalities still sum to at least h+(D−1)v−(h−h_*)=j. Hence all the B_i are extremal endpoints, again forcing negligible late volume for F/I by the same chain argument.

With negligible late volume one may repeat the deletion/addition argument of astra-subcritical.md in the **full** dual modulo the exceptional H, since all new modules, after taking inverse images, are nested with the old ones at length difference O(Λ). They still satisfy negligible late volume. This forces h=h_*, proving (1) in full and reducing the support proof to the case (3) in C itself after dropping o(Λ) coordinates. More explicitly, in the old construction the lifts of (3) differ from pure tensors only by errors in a common o(Λ)-space C_bad. Their images under m therefore span o(Λ) modulo m^{j+1}J by the same commutation argument. Consequently mB_{j−1}/m^{j+1}J has dimension o(Λ), which suffices for μ(m^jJ)=1−v.

## Arithmetic rigidity in the first mixed ternary case

Here is a finite-field proof of the homogeneous rigidity lemma when r=3, j=2, with **no restriction on q**. Thus the first mixed interval 1/7<c<1/5 only needs the balanced Smith profile in the arithmetic incidence. Use actual integer ranks throughout.

Let P be a b-square matrix of ternary quadratics of generic rank k. Write u=b−k, and prescribe the three axis matrices A_i with ranks s_i=k−ξ_i. Each of the three coordinate planes is a homogeneous binary quadratic of some rank l=k−η. Write u'=b−l, ξ'_i=l−s_i=ξ_i−η at its two endpoints. There are only polynomially many numerical strata in the arguments that follow. Their logarithmic cost is negligible.

Use the column-reduced factorization FG of a binary matrix as above over the original field. Since the column basis spans the saturated k[t]-module, it has full rank at each finite point, and also at infinity by reduction of leading columns. The column degrees in F are 0,1,2 with multiplicities a,x,d; the paired row degrees of G are 2,1,0. The a columns of degree zero span exactly the constant vectors in the saturated rational column space by predictable degree. The d rows of degree zero in G are independent constant vectors in the rational row space. The change of basis group has size q^{l²+ad+O(1)}: it is triangular by degree blocks with unrestricted polynomial off-diagonal entries of the indicated degrees and invertible constant diagonal blocks. The action on factors is free, preserving the degree pattern and the full-rank conditions at both endpoints.

Given the initial axis A_i, choices of the initial F-value have cost l²+u' ξ'_i+O(1), by first selecting its image to contain im A_i. Its G-value is then determined. The remaining coefficients cost 2bl before basis changes. At the second axis the variable rows of G are unrestricted, with the d fixed rows independent. Imposing terminal rank s_h thus costs ξ'_h(u'+ξ'_h)+O(1) by projecting off those d rows. Consequently the total cost of a plane given just A_i, with the terminal rank required, is at most
$$
 2bl+u'ξ'_i-ad-ξ'_h(u'+ξ'_h)+O(1)
 =2bk+uξ_i-ξ_h(u+ξ_h)-ad-\eta(2b-\xi_i-\xi_h+\eta)+O(1).     \tag{5}
$$

The key is a bound for the last mixed coefficient of the third plane **given both endpoint matrices**. We may choose the orientation of this factorization so that a≥d. Indeed if the original data have a<d, transpose the plane and refactor by its saturated column basis. Its new a is at least the old d since those constant rows are in the row space, while the new d is at most the old a by the converse containment. This is used only for the conditional count. Let L⊂k^b be the span of the common a columns of F, and for the two endpoints write
$$
 y_i=\dim(L\cap\operatorname{im}A_i),\qquad
 t_i=y_i-a+\xi'_i\ge0 .
$$
The inequality follows inside the l-dimensional image of F at that endpoint. Order the two endpoints so that t_i≥t_h.

For each endpoint first choose the l-dimensional image of F containing the prescribed image of A, at total cost u'(ξ'_i+ξ'_h)+O(1). On the first image choose a full frame F_i, at cost at most l²−y_i t_i+O(1). This is the elementary Grassmannian intersection formula, since its first a columns span a plane meeting the fixed rank-s_i image in dimension y_i. Both G-values are determined by their respective F-values. To choose the second frame F_h, requiring its first a columns to agree with the first frame costs al in codimension. Requiring also that the last d rows of F_h^{-1}A_h agree with the known rows of G_i costs at least d(s_h−y_h) more. In fact take the inverse frame on the chosen image. Its restriction to L is already fixed, and on im A_h modulo that intersection its last d coordinates are prescribed. These are independent linear conditions before imposing invertibility.

The interiors of F,G cost at most b(a+d), and we divide by the full basis changes. The resulting cost is bounded above by
$$
 bl+u'(\xi'_i+\xi'_h)-u'x+d t_h-y_i t_i+O(1)
 \le bl+u'(\xi'_i+\xi'_h)-u'x+\xi'_i\xi'_h+O(1),               \tag{6}
$$
because t_h≤ξ'_h, t_i≥t_h, and d−y_i≤a−y_i≤ξ'_i. The parameters y_i,t_i are unchanged under the basis changes used for division, since the constant column span L is intrinsic. In the original k notation the right side is
$$
 bk+u(\xi_i+\xi_h)+\xi_i\xi_h-\eta(b+2u+\eta)-u'x+O(1).
$$

Start with A_1 at cost 2bk−k²−2uξ_1−ξ_1²+O(1). Use (5) for the planes 12 and 13, and (6) for 23. These data determine all coefficients. The total cost is at most
$$
  7bk-k^2-\xi_1^2-\xi_2^2-\xi_3^2+\xi_2\xi_3
       -a_{12}d_{12}-a_{13}d_{13}-(b-l_{23})x_{23}
       -\sum_{\rm planes}\eta(2u+\eta)+O(\log(2+b)).
$$
In particular this proves the sharp dimension bound uniformly over finite fields. Suppose k,u are both comparable to b and the cost is within o(b²) of this bound. Permuting the three axes and using either transpose when applying (5), all axis and plane ranks are k+o(b), each relevant ad=o(b²), and the degree-one multiplicity x of the chosen factorization in (6) is o(b). Since that orientation has a≥d, its constant-image dimension a is k−o(b). Thus each binary plane shares either a common image or a common row space of dimension k+o(b), meaning the joint support of its three coefficients has that size. Indeed the few nonconstant columns add at most 3(l−a) dimensions.

These orientations must agree. If two edges of the triangle have the same orientation, their endpoint supports of rank k+o(b) imply all three axis matrices have joint support k+o(b) in that orientation. If the third edge had opposite orientation, its two endpoints would have both joint row and joint column spaces of dimension k+o(b). This costs a strict quadratic loss: start with one of these axes and apply (5) to that edge. In a near-constant-image factorization its other endpoint's G-value has at most o(b) fixed rows; the unrestricted b-coordinate rows of that value have to lie in a prescribed k+o(b) row space (the negligible extra space costs o(b²) to choose). This loses k(b−k)+o(b²). In the opposite orientation apply the same argument after transposition. The other two planes retain their prior upper bounds. Therefore the whole ternary quadratic has a common image or common row space of size k+o(b), as asserted.
