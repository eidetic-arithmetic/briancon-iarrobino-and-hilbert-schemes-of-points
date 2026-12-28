# Formal coverage of the Hilbert and Quot dimension paper

[Paper](../Hilbert-Quot.pdf) · [Source](../Hilbert-Quot.tex) · [Axiom report](verify.log)

**28 December 2026.** [Atlas.uniform_lower](Atlas.lean) proves the sharp lower estimate in Krull dimension for both collections of normalized affine charts. [Atlas.iff_chains](Atlas.lean) compares their dimensions with the matrix-chain problem over an algebraically closed field. The leading upper estimate and rigidity of general members are still open in Lean. The earlier Briançon tangent-space project is separate.

## Reproduction

Use Lean 4.36.0 with the matching leanchecker and the repository's pinned shared Mathlib. From the repository root, populate the shared cache once if these imports are missing.

```bash
(cd tools/lean && leancap-run lake exe cache get \
  Mathlib.RingTheory.Nullstellensatz Mathlib.RingTheory.KrullDimension.Polynomial \
  Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions)
bash research/local-algebras/hilbert-lean/verify-geometry.sh
```

The full replay first runs [verify.sh](verify.sh) for the original Std development. [verify-geometry.sh](verify-geometry.sh) adds the Mathlib results, treating warnings as errors and replaying each compiled module. It accepts the path to a matching shared workspace in `HILBERT_MATHLIB`. The persistent `.build/` holds compiled modules and replay stamps. The [geometry report](geometry-report.txt) includes the theorem types and axiom dependencies. The hypotheses carried by the declarations matter as much as the axioms.

## Strongest current statements

* [KrullChart.chain_iff](KrullChart.lean) proves the chain comparison for any finite set of coordinate variables and any ideal of equations over an algebraically closed field. An irreducible closed set gives its prime vanishing ideal. The reverse construction uses the Nullstellensatz. This also treats nonradical equation ideals.
* [WordFiltration.cutoff and generate](WordFiltration.lean) prove the two length bounds for arbitrary finite-dimensional representations. A spanning frame reaches the entire space with words of length less than its dimension. Eventual annihilation implies annihilation in degree equal to the dimension.
* [ChartRing.defining and zero_iff](ChartRing.lean) impose commutation, monomial basis normalization and, at the origin, vanishing of degree-$n$ words. [ChartRing.quotient_iff](ChartRing.lean) identifies chains of polynomial module quotient relations with the Krull dimension inequalities for these specific rings. The previous [field-valued classification](Congruence.lean) recovers the linear projection from a quotient relation and recovers that relation from the projection.
* [Atlas.dimension](Atlas.lean) is the supremum of ring Krull dimensions as the ordered monomial basis varies. The supremum is at most $rn^2+en$ and is attained whenever a chart is inhabited over the algebraically closed field. [Atlas.uniform_lower](Atlas.lean) puts the common cutoff and the attained lower bound **before** the field quantifier. It works over every infinite field. The parameter $m$ is $r-1$, and $k$ here indexes the accuracy.
* [Congruence.both](QuotientDimension.lean) still assumes [ChartDimension.upperInput](ChartDimension.lean). To finish, one must derive the sharp upper estimate from the actual equations. Further scheme work includes chart coverage, gluing and the reduction from a smooth variety. The lower result alone does not supply these steps.

[Growth.chain_independent](Growth.lean) produces $(k+1)^d$ independent polynomial functions of degree at most $kM$ from a strict chain of length $d$, with $M$ depending on the chain. Separators of adjacent closed sets supply the new powers. Irreducibility permits cancellation off the separator's zero set. The theorem chain_le_special_growth then bounds the chain length by the growth exponent on a special fiber. Its inputs include homogeneous presentations, constancy of the punctured Hilbert function, evaluation killing the relations and degree-preserving lifts. These inputs still need to be constructed for the geometric degeneration.

[Stability.certificate_dimension_support](Stability.lean) shows that if the powered dimension is at least a fraction $a/b$ of the target, then one support in the supplied certificate carries at least the fraction $(a/b)((t-1)/t)^r$ of both volume and net contribution, with the same lower fraction for its own local powered inequality. This uses the tolerance condition $bt^r\le ak^r$ and the positivity hypotheses in the statement. The certificate is numerical. For rigidity its entries must describe the actual support of the family and its actual local records.

### Discrete assignment

[Prices](Prices.lean) replaces a step of height $a$ by $a$ copies of that height. A primitive cutoff becomes a prefix. Matching two lists in order gives the finite inverse-price sum and plan_score bounds its square for the two balanced parities. [Simplex](Simplex.lean) sums the positive part of a linear function on a right-endpoint grid. Successive one-dimensional power differences give the exact factorial denominator.

[Simplex.volume_charge](LocalCharge.lean) combines these results. Write $m=p+q$ with $q\ge1$ and $p=q$ or $q+1$, and put $r=m+1$. In Lean the second group size is written as q+1. For a finite plan of energy $E$, take a common multiple $l$ of all positive heights, a scale $B$, and the grid $\{1,\ldots,n\}^m$. Write $X,Y$ for the two coordinate sums. For cutoff fields $A,D$ depending on $X,Y$, put
$$
 H=\sum [B\min(F(A),G(D))-l(XA+YD)]_+ .
$$
Then $2^r(r!l^m H)^2\le B^{2r} E^r$. The pointwise lemma local_charge bounds each excess by the same residual function of $X,Y$ independently of the cutoffs. The proof does not yet convert the volume of an arbitrary downset to the required mesh charge, close the linear hypothesis of Dual.approximate, or pass to the continuous limit.

### Matrix and jet arguments

[MatrixChart.uniform_lower](MatrixChart.lean) constructs the sharp lower chains in finite matrices. For a list of n standard terms the entries are the e generating vectors and r multiplication matrices. The equations impose commutation, evaluation of the designated terms at the coordinate basis and, for punctual points, eventual vanishing of monomials. [PolynomialMap.transport](PolynomialMap.lean) proves the chain transfer by polynomial maps with a left inverse. [Commuting.chain_iff](Commuting.lean) proves both directions, using the diamond property for monomial increments and the matrix commutators to prove independence of word order. Their comparison with the coordinate rings is now proved in ChartRing.

[ChartDimension.both](ChartDimension.lean) works with maxima of strict chains in these matrix charts. It proves existence of maxima and the two sharp asymptotics **conditional on ChartDimension.upperInput** for the unrestricted matrix charts. It supplies the lower bound and the punctual inclusion internally. There is no unconditional proof of upperInput.

[Degeneration](Degeneration.lean) proves rank specialization by polynomial persistence of row independence. The initial matrix retains all terms tied at the initial weight. The file proves the resulting degreewise Hilbert function inequality and polynomial growth transfer given a homogeneous presentation with known Hilbert function on the punctured line. The affine chain comparison in Growth applies once the necessary presentation and lift data are available.

[Dual](Dual.lean) proves exact supporting-functional duality for finite lists of integer-weighted intervals against every rational refinement. Its approximation theorem uses descent under a uniform linear price bound. It does not establish that price bound from the volume constraint.

[Rigidity](Rigidity.lean) proves existence and uniqueness of truncated normal representatives for linear relation spaces. For monomial-stable relations the defect counts pivots, and a pivot below depth s forces a full packet of pivots at depth t. In uniform_free the hypothesis is a relative defect at most $1/(q(2q)^r)$ at depth $t\ge r$. The conclusion loses at most $1/q$ of both depth and positions, with full containment when $e<q$. The defect estimate from the dimension of a general family remains to be proved.

## What has been proved

* [Sandwich](Sandwich.lean) constructs the generated lower space and largest stable common kernel of the probes via all words in the operators. The interval characterization holds under the stated closure assumptions. It does not identify a parameter scheme or bound its dimension.
* [Band](Band.lean) proves order convexity of a difference of downsets and derives the product bound from agreement on a grid, including enumeration and cardinality of the entire lower box in arbitrary dimension. Here `lower` is the auxiliary halving map. The actual lower and upper grid points are separate inputs.
* [Flags](Flags.lean) proves the Jordan row and column sums, flag correction, overlap energy identity and two-plane estimate including the squared mismatch remainder. The balanced unit-weight bound has the exact integer floor. The one-plane flagged dimension bounds and the graph-map bound enter as hypotheses of `two_plane`.
* [Assignment](Assignment.lean) proves the squared homogeneous inequality for the two norm variables after clearing denominators, including strictness off the diagonal when both groups are present. Its variables are natural numbers. It does not take the real limit or perform the integration.
* [Frames](Frames.lean) proves the homogeneous Young inequality and the resulting sharp frame aggregation, allowing zero positions. [Support](Support.lean) constructs the maximal ratio pivot and proves the exact support loss. [Aggregate](Aggregate.lean) combines both inequalities with local additive errors and an arbitrary support gap.
* [Lower](Lower.lean) proves the layer recurrence and factorial product identity, bounds the half-layer Grassmannian dimension with integer rounding, finds the last admissible layer and derives the uniform lower estimate. The geometric existence of the family is an input.
* [Limits](Limits.lean) and [Squeeze](Squeeze.lean) derive the joint uniform numerical conclusion for any two dimension functions satisfying the explicit geometric hypotheses below. [Audit](Audit.lean) lists key declarations.

## The lower bound on polynomial chart spaces

[GeometricLower.uniform_chains](GeometricLower.lean) constructs a chain of the sharp asymptotic length in a space of normal-form coefficients, including a finite degree cutoff and stability of all linear relations under every variable. It does not take a dimension inequality, an inclusion between schemes or a Grassmannian existence hypothesis. The chain is in the space defined by the equations. The transfer to the affine coordinate rings is proved above.

* [Line](Line.lean) proves eventual nonvanishing of a polynomial nonzero at one point along any injective sequence in a field. [Dimension](Dimension.lean) defines chains using basic opens and [Chart](Chart.lean) constructs strict chains of irreducible closed subsets by taking closures of nested coordinate planes. The basic opens are nonvanishing sets of polynomial expressions in the entries.
* [Jets](Jets.lean) uses the normal-form compatibility equations. The reserved pure term is index zero in each layer. The free rectangle has one row for each imposed relation and one column for each remaining nonreserved position in that degree. The other rows are fixed at zero. [Standard](Standard.lean) counts every standard term including the tail, with no duplicates, and proves the chart bound at exactly length n.
* [Relations](Relations.lean) shows that for every solution of the equations, a finite linear combination of terms with zero normal form still has zero normal form after multiplication by any variable. The proof uses the list of all standard columns and the Kronecker delta at each standard term.

The field interface is Lean.Grind.Field with an injective sequence from the naturals, with no characteristic restriction. [Monomial](Monomial.lean) instantiates the grading with actual exponent vectors, one coordinate per variable, paired with a basis position. It proves rank and unrank in each degree, completeness and commutation. [Transfer.uniform_both](Transfer.lean) enlarges the constructed locus first to the punctual and then to the unrestricted normal-form equations, by taking closures again. It gives the following unconditional statement about those equations.

For every field with the specified injection, $m\ge2$ and positive integer $k$, there is a cutoff $C$ such that for all $e>0$, $n\ge Ce$, each of the two normal-form spaces admits a chart with a chain of length $d$ satisfying

$$
 d \ge D_e(n) \left(\frac{k}{k+1}\right)^{2m}.
$$

The theorem uses the equivalent cleared integer powers. The coefficient coordinates run over all nonstandard monomials and each test polynomial uses finitely many coordinates. The multiplication equations enforce consistent normal forms. Punctuality imposes eventual vanishing in the degree. These spaces now have a polynomial comparison with normalized commuting matrices. The ring comparison above now applies to those matrices. The geometric upper-bound certificate remains open.

## The original numerical interface

Write $r=m+1$, $A=(r!)^{2m}$, $B=(4(m!)^2)^r$ and $R=A e^2 n^{2m}$. Thus $R/B=D_e(n)^r$. Given the three hypotheses of `Squeeze.simultaneous`, Lean proves that for each positive integer $k$ there is a cutoff $C$ such that for every positive rank $e$ and $n\ge Ce$,

$$
 R (k/(k+1))^{2mr}\le B P(e,n)^r\le B Q(e,n)^r\le R ((k+1)/k)^r .
$$

The file uses the equivalent inequalities after clearing denominators. Here $k$ indexes accuracy and differs from the manuscript's jet scale. The inputs are $P\le Q$, the lower Grassmannian dimension for each admissible layer, and the existence of a `Limits.Certificate` for the upper estimate uniformly at each accuracy.

The certificate asks for support lengths summing to $n$, each split among $e$ positions. At each point the cost entries $b_j$ must satisfy $b_j^r\le w h_j^m$ where $h_j$ are the position lengths. The local dimension after overhead must satisfy $d y\le(\sum b_j)^2$, and $B w^2\le A d^r$. The total dimension left uncovered must be at most $D_e(n)/k$. One can target $w=(r!)^m$ and $d=4(m!)^2$, rounding each idealized cost down and charging the loss to the overhead. This describes the desired proof of existence. A certificate is **not** currently constructed from an actual Quot scheme.

## Remaining work

1. Extend the affine ring calculation to the whole Quot functor and show that the charts cover. Prove the support incidence and sparse record dimension estimates. Construct simultaneous degeneration and apply the specialization inequality to its homogeneous equations.
2. Verify evaluation on truncated curves, common coordinate sorting, the lattice and flag parameter spaces, and the determinant valuation calculation. Instantiate the dimension inputs of the two-plane lemma.
3. Formalize the real assignment minimum and its equality case, the varying-characteristic Borel limit, the dyadic tails and the mesh estimates. The highest priority is the scalar band estimate of Proposition 6.1 including uniformity and equality. Supply the certificate and instantiate the arithmetic squeeze.
4. Formalize near equality for actual constructible families, the interior-simplex conclusion, the link to the coefficient defect of Rigidity.uniform_free and the growing-rank counterexample. The numerical support loss alone does not imply geometric rigidity.
