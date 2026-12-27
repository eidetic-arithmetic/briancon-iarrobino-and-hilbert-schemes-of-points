# Formal coverage of the Hilbert and Quot dimension paper

[Paper](../Hilbert-Quot.pdf) · [Source](../Hilbert-Quot.tex) · [Axiom report](verify.log)

**Partial verification.** This package proves lower bounds for explicit polynomial chart spaces and arithmetic and combinatorial results used in the paper. It does not yet prove either main theorem for schemes. The earlier Briançon tangent-space project is separate.

## Reproduction

From this directory run `bash verify.sh` with Lean 4.36.0 and its matching leanchecker. Only Std is imported. The script treats warnings as errors and replays each module in the kernel. It caches compiled modules and successful replay stamps under `.build/`. Remove that directory for a fresh build. The final audit prints the axiom dependencies of the named results. The standard logical axioms listed there are not mathematical hypotheses. The hypotheses carried by the declarations themselves matter equally.

## What has been proved

* [Sandwich](Sandwich.lean) constructs the generated lower space and largest stable common kernel of the probes via all words in the operators. The interval characterization holds under the stated closure assumptions. It does not identify a parameter scheme or bound its dimension.
* [Band](Band.lean) proves order convexity of a difference of downsets and derives the product bound from agreement on a grid, including enumeration and cardinality of the entire lower box in arbitrary dimension. Here `lower` is the auxiliary halving map. The actual lower and upper grid points are separate inputs.
* [Flags](Flags.lean) proves the Jordan row and column sums, flag correction, overlap energy identity and two-plane estimate including the squared mismatch remainder. The balanced unit-weight bound has the exact integer floor. The one-plane flagged dimension bounds and the graph-map bound enter as hypotheses of `two_plane`.
* [Assignment](Assignment.lean) proves the squared homogeneous inequality for the two norm variables after clearing denominators, including strictness off the diagonal when both groups are present. Its variables are natural numbers. It does not take the real limit or perform the integration.
* [Frames](Frames.lean) proves the homogeneous Young inequality and the resulting sharp frame aggregation, allowing zero positions. [Support](Support.lean) constructs the maximal ratio pivot and proves the exact support loss. [Aggregate](Aggregate.lean) combines both inequalities with local additive errors and an arbitrary support gap.
* [Lower](Lower.lean) proves the layer recurrence and factorial product identity, bounds the half-layer Grassmannian dimension with integer rounding, finds the last admissible layer and derives the uniform lower estimate. The geometric existence of the family is an input.
* [Limits](Limits.lean) and [Squeeze](Squeeze.lean) derive the joint uniform numerical conclusion for any two dimension functions satisfying the explicit geometric hypotheses below. [Audit](Audit.lean) lists key declarations.

## The lower bound on polynomial chart spaces

[GeometricLower.uniform_chains](GeometricLower.lean) constructs a chain of the sharp asymptotic length in a space of normal-form coefficients, including a finite degree cutoff and stability of all linear relations under every variable. It does not take a dimension inequality, an inclusion between schemes or a Grassmannian existence hypothesis. The chain is in the space defined by the equations. Its transfer to a scheme is outstanding.

* [Line](Line.lean) proves eventual nonvanishing of a polynomial nonzero at one point along any injective sequence in a field. [Dimension](Dimension.lean) defines chains using basic opens and [Chart](Chart.lean) constructs strict chains of irreducible closed subsets by taking closures of nested coordinate planes. The basic opens are nonvanishing sets of polynomial expressions in the entries.
* [Jets](Jets.lean) uses the normal-form compatibility equations. The reserved pure term is index zero in each layer. The free rectangle has one row for each imposed relation and one column for each remaining nonreserved position in that degree. The other rows are fixed at zero. [Standard](Standard.lean) counts every standard term including the tail, with no duplicates, and proves the chart bound at exactly length n.
* [Relations](Relations.lean) shows that for every solution of the equations, a finite linear combination of terms with zero normal form still has zero normal form after multiplication by any variable. The proof uses the list of all standard columns and the Kronecker delta at each standard term.

The field interface is Lean.Grind.Field with an injective sequence from the naturals, with no characteristic restriction. [Monomial](Monomial.lean) instantiates the grading with actual exponent vectors, one coordinate per variable, paired with a basis position. It proves rank and unrank in each degree, completeness and commutation. [Transfer.uniform_both](Transfer.lean) enlarges the constructed locus first to the punctual and then to the unrestricted normal-form equations, by taking closures again. It gives the following unconditional statement about those equations.

For every field with the specified injection, $m\ge2$ and positive integer $k$, there is a cutoff $C$ such that for all $e>0$, $n\ge Ce$, each of the two normal-form spaces admits a chart with a chain of length $d$ satisfying

$
 d \ge D_e(n) \left(\frac{k}{k+1}\right)^{2m}.
$

The theorem uses the equivalent cleared integer powers. The coefficient coordinates run over all nonstandard monomials and each test polynomial uses finitely many coordinates. The multiplication equations enforce consistent normal forms. Punctuality imposes eventual vanishing in the degree. The next step is to identify these normal-form spaces with affine opens on the reduced Quot scheme, including agreement of the polynomial-open and induced Zariski topologies. No claim about a scheme in Mathlib follows yet. In particular the geometric upper-bound certificate remains open.

## The exact remaining interface

Write $r=m+1$, $A=(r!)^{2m}$, $B=(4(m!)^2)^r$ and $R=A e^2 n^{2m}$. Thus $R/B=D_e(n)^r$. Given the three hypotheses of `Squeeze.simultaneous`, Lean proves that for each positive integer $k$ there is a cutoff $C$ such that for every positive rank $e$ and $n\ge Ce$,

$$
 R (k/(k+1))^{2mr}\le B P(e,n)^r\le B Q(e,n)^r\le R ((k+1)/k)^r .
$$

The file uses the equivalent inequalities after clearing denominators. Here $k$ indexes accuracy and differs from the manuscript's jet scale. The inputs are $P\le Q$, the lower Grassmannian dimension for each admissible layer, and the existence of a `Limits.Certificate` for the upper estimate uniformly at each accuracy.

The certificate asks for support lengths summing to $n$, each split among $e$ positions. At each point the cost entries $b_j$ must satisfy $b_j^r\le w h_j^m$ where $h_j$ are the position lengths. The local dimension after overhead must satisfy $d y\le(\sum b_j)^2$, and $B w^2\le A d^r$. The total dimension left uncovered must be at most $D_e(n)/k$. One can target $w=(r!)^m$ and $d=4(m!)^2$, rounding each idealized cost down and charging the loss to the overhead. This describes the desired proof of existence. A certificate is **not** currently constructed from an actual Quot scheme.

## Remaining work

1. Define the geometric dimension functions and prove truncation, transfer the constructed chart chains, the support incidence bounds and the sparse record dimension estimate. Construct the simultaneous degeneration and prove its specialization inequality.
2. Verify evaluation on truncated curves, common coordinate sorting, the lattice and flag parameter spaces, and the determinant valuation calculation. Instantiate the dimension inputs of the two-plane lemma.
3. Formalize the real assignment minimum and its equality case, the varying-characteristic Borel limit, the dyadic tails and the mesh estimates. The highest priority is the scalar band estimate of Proposition 6.1 including uniformity and equality. Supply the certificate and instantiate the arithmetic squeeze.
4. Formalize near equality for actual constructible families, the interior-simplex conclusion, the injection into the truncation, the intrinsic Hilbert-function criterion and the growing-rank counterexample. The numerical support loss alone does not imply geometric rigidity.


