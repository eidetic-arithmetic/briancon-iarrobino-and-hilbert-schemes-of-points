# Which intermediate images can obstruct splitting?

Jason Gray and Nick Etz · Eidetic Arithmetic · With AI assistance from OpenAI Codex and GPT-6.3 Astra

The [path theorem](path-quotients.md#1-the-quotient-by-paths) forces many independent obstructions near a crossing. Here we bound that dimension using common images of two diagrams of arrows. The diagrams depend only on the homogeneous system and the two marks. There are two savings. A type that can be traversed in small steps contributes zero, even when the full diagrams cannot. At every remaining type, maps that factor through a smaller image can be discarded at **both** ends before multiplying dimensions. The resulting estimate works at interior cells as well as on either axis.

## The two diagrams

Fix $p\ge1$ and arbitrary $T_i:K\to X$, $S_i:V\to W$ over $k=\mathbb F_q$. Write
$$
 \Phi(f)=\sum_i S_i f T_i,\quad E=\operatorname{im}\Phi,
 \qquad R\le K,\quad D\le W^* .
$$
Let $E_{RD}$ consist of outputs killing $R$ and killed by $D$. Let $P_{a,c}$ be the subspace of endpoints in $E_{RD}$ of paths in $E$ starting at zero, with jumps of rank at most $a$ and
$$
        \operatorname{rank}(M|_R)+\operatorname{rank}(D M)\le c
$$
at every intermediate matrix $M$. Here $DM$ denotes the map to $D^*$. Paths can be concatenated after translation by an endpoint, so their endpoints indeed form a subspace. Assume $a\ge p$ and $c\ge0$.

Use diagrams $H=(H_0\hookrightarrow H_1\rightrightarrows H_2)$ with one inclusion and $p$ arrows $H_i':H_1\to H_2$. All morphisms commute with every arrow. Form
$$
 A=(R\hookrightarrow K\xrightarrow{T_i} X),\qquad
 B=(\ker S\hookrightarrow\ker(DS)\xrightarrow{\pi_i} V),
$$
where $S:V^p\to W$ is the combined row and $\pi_i$ are coordinate projections. A morphism $A\to B$ is uniquely given by its last map $f:X\to V$, with $\Phi(f)\in E_{RD}$. Its middle map sends $x$ to $(fT_i x)_i$, and the first map restricts this formula to $R$.

Only diagrams $H$ admitting both a vertexwise surjection from $A$ and a vertexwise injection into $B$ will occur. In particular $H_1$ embeds in $H_2^p$ by its arrows. All isomorphisms and linear spans are over $k$.

## A test on a single intermediate diagram

Call $H$ traversable for $(a,c)$ if there is a sequence of endomorphisms $L$ of the vector space $H_2$ from zero to the identity with successive differences of rank at most $\lfloor a/p\rfloor$. At each position there must exist a linear $Q:H_1\to H_1$ preserving $H_0$ such that, writing
$$
 B_L=(L H_i'-H_i'Q)_i:H_1\to H_2^p,
 \qquad \operatorname{rank} B_L+\operatorname{rank}(B_L|_{H_0})\le c.       \tag{1}
$$
When $D=0$ the first rank can be omitted. When $R=0$ the second rank is automatically zero. One may also use the following smaller diagrams on the right-mark axis $D=0$:
$$
       A=(R\xrightarrow{T_i} X),\qquad
       B=(\ker S\xrightarrow{\pi_i} V).
$$
Here there is no marked inclusion, and just the full rank of $B_L$ is charged. The other axis admits the transposed convention.

**Lemma.** Every composition $A\to H\to B$ through a traversable type gives a member of $P_{a,c}$ after applying $\Phi$ to its last map.

Indeed let the last maps be $u,v$ and the middle maps $u_1,v_1$. Follow $\Phi(vLu)$. Its jumps cost at most $p$ times the rank of a jump of $L$. Before applying $S$ the tuple of images is
$$
             v_1 Q u_1+ v^{\oplus p} B_L u_1 .
$$
The first term lands in $\ker(DS)$ and on $R$ in $\ker S$. This proves the two error bounds separately. For the smaller axis diagrams the same computation is needed only on $R$.

This test allows different cuts for each intermediate type. For example on the smaller axis, a direct sum of pencils padded by zero arrows passes with $a=p$ and $c=2$. In Kronecker canonical form process one block at a time. On each singular shift block use initial coordinate projections of equal lengths capped at the two vertex sizes. Only the shift across the cut can contribute. On a regular block use an identity and a companion matrix, interchanging the two arrows for the infinite block. Only the shift across the cut and the last column can contribute. The construction also handles a zero vertex. A simultaneous invertible change of coefficient basis preserves (1). For triples a linear combination of rank $b$ with nonzero coefficient vector can therefore be handled with $c=2+2b$, by setting that arrow to zero before choosing the projections. More generally a perturbation of rank $b$ of the **stack** of arrows increases the first rank in (1) by at most $2b$, and the second by at most another $2b$.

## Counting the remaining types

For each indecomposable common image $H$ put
$$
 e_H=\dim_k\frac{\operatorname{Hom}(A,H)}
                {\langle\text{maps failing surjectivity at some vertex}\rangle},
 \qquad
 m_H=\dim_k\frac{\operatorname{Hom}(H,B)}
                {\langle\text{maps failing injectivity at some vertex}\rangle}.
$$
Put $d_H=\dim_k(\operatorname{End}(H)/\operatorname{rad}\operatorname{End}(H))$. In particular if even the span of the deficient maps fills either space the contribution vanishes. Define
$$
     J_{a,c}(A,B)=\sum_{[H]\ \mathrm{not\ traversable}} e_Hm_H/d_H ,
$$
summing only over isomorphism classes of indecomposable common images. The same definitions apply to the smaller axis diagrams.

**Theorem.** At every cell,
$$
           \dim E_{RD}/P_{a,c}\le J_{a,c}(A,B).                         \tag{2}
$$
The individual terms can also be bounded using
$$
 e_H\le\min_{H_i\ne0}\dim A_i,\qquad m_H\le\min_{H_i\ne0}\dim B_i.
$$
Indeed a complement of the first deficient span injects by pullback of any fixed nonzero covector at vertex $i$, and a complement of the second by evaluation on any fixed nonzero vector there.

**Proof.** Filter the quotient on the left by the span of all outputs of compositions through diagrams of total dimension at most $s$, starting with zero. Every map factors through its vertexwise image, and the image inherits an injective first arrow. Hence the filtration exhausts the quotient. At stage $s$, a composition with a nonsurjective first factor or noninjective second factor has image of smaller size, so it vanishes modulo the preceding stage. A decomposition of the intermediate diagram gives a sum of compositions through its summands, also of smaller size. Traversable types vanish by the lemma.

For one remaining $H$, composition on this graded piece is bilinear on the two displayed quotients and balanced over $\operatorname{End}(H)$. The quotients are modules over this algebra since composition by an endomorphism preserves the respective deficiencies. Every nonunit acts by zero, since it fails both vertexwise injectivity and vertexwise surjectivity. For completeness, the endomorphism algebra is local. The stable kernel and image of a high power of each endomorphism are complementary subdiagrams, so every nonunit is nilpotent by indecomposability. For a nonunit $x$, every $yx$ is again a nonunit, hence $1-yx$ is invertible for every $y$. This puts $x$ in the radical. The quotient is thus a division algebra. The balanced tensor product over it has $k$-dimension $e_Hm_H/d_H$, by taking a basis over the division algebra on one side. Its image bounds this type's contribution to the graded piece. Sum over all stages. $\square$

A useful consequence concerns single types in the smaller axis description. If a surviving $H$ has $\dim H_1=\dim A_1$ and $\dim H_2=\dim A_2$, then $A\simeq H$ and $e_H=d_H$. Thus this full-size type contributes at most $\dim B_2$ when $H_2\ne0$. If the second vertex vanishes the type is traversable. Likewise the type filling $B$ costs at most $\dim A_2$. One can discard both full-size types at linear cost even if their endomorphism spaces have quadratic dimension.

## A bound for arbitrary shifts and a necessary condition for weighted loss

Let $n=\dim K$, $m=\dim W$, $U_*=m+n+1$. For a fixed integer $c\ge p$ take the minimum $J$ of the two axis maxima of $J_{p,c}$, using the smaller diagrams and taking all marks on each axis. Write $A_h(Z)$ for the number of rank-at-most-$h$ members of $Z+E$. For all shifts and all cutoffs with positive numerator,
$$
 \log_q\frac{A_h(Z)}{A_h(0)}
 \le \max\{128U_*,16cU_*,8J\}.                                      \tag{3}
$$
Indeed if the loss $\Delta$ exceeded this bound, $w=\lfloor\Delta/(16U_*)\rfloor\ge c$. The [path theorem](path-quotients.md#1-the-quotient-by-paths) with zero slack gives a cell on each axis with $\dim E_{RD}/P_{w,w}\ge\Delta/8$ for the same flags. This contradicts (2) on the cheaper axis. No common choice of traversals or types at different marks is required.

More precisely, use the [short extension reduction](short-prefix.md#the-reduction) and then the [slack reduction](tuple-test.tex#L387-L425) on a sequence of superlinear weighted losses. With $N$ now the dimension of the reduced module and $\Lambda$ its log loss, one obtains a single graph with slack $u=\lfloor\Lambda/(12N)\rfloor$ and log gap $\Delta\ge\Lambda/2-\log_q4$. Here $m+n\le 4N$, and one can take $\dim X,\dim V\le N$. At **every** crossing cell specified by the path theorem on its good flags,
$$
                       J_{w+u,w}(A,B)\ge\Delta/8 .
$$
On the axes this also holds for the smaller diagrams. In particular after removing full-size types, on both axes one needs proper common images with unbounded minimum rank of the coefficient combinations, since $w\to\infty$. The same bound holds after dropping from the sum every type for which either deficient span fills its morphism space. These are simultaneous requirements on the graph, rather than separate optimizations of its two tuples.

This gives a sufficient uniform linear comparison whenever one axis has $J_{p,c}=O(N)$ for bounded $c$ throughout the reduced graphs. There is no bound here on the number of distinct proper intermediate images of a wild triple, and the contributions from different types can overlap. The unrestricted weighted comparison remains open.
