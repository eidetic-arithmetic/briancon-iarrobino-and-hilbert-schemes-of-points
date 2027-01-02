# The Briançon–Iarrobino Conjecture, Hall Mass of Line-Separated Modules, and Hankel Moments of Gorenstein Hilbert Schemes


## Updated concrete Lean core — 2 January 2027

[Current formal-core research draft](research-drafts/lean-core-2027-01-02/README.md): 77 recorded audit declarations (standard axioms only or none). The headline core bundles are now concrete Lean statements rather than opaque framework fields, but written geometric reductions remain outside these statements. The root library and its older scope below remain historical, and the original PDF and TeX are unchanged. No fresh Lean replay claimed in this sync.

**Current research-draft publication credit:** Jason Gray and Nick Etz (Eidetic Arithmetic research programme). The dated research-draft guides identify credit-only changes and retain historical source provenance. Previously published paper/tag sources remain unchanged.

A 38-page paper and companion Lean 4.36.0 + Mathlib v4.36.0 library establishing three unconditional, sharp families of theorems on zero-dimensional ideals, finite-length modules, and Gorenstein schemes over polynomial and formal power series rings. It resolves the Briançon–Iarrobino conjecture on the maximal Zariski tangent space of $\operatorname{Hilb}^n(\mathbb{A}^r_{\Bbbk})$ in every dimension $r \ge 3$ and every characteristic, proves a sharp uniform-in-$q$ Hall mass bound and $L^2/4$ submodule count for line-separated modules over $\mathbb{F}_q[[x_1,\dots,x_r]]$, and determines the exact universal growth exponents and finite-field asymptotics (valid down to $\mathbb{F}_2$) of multivariate Hankel moment sequences and Gorenstein Hilbert schemes in every dimension $r \ge 1$. Every proof is unconditional and uses only classical commutative algebra, linear algebra, and combinatorics.

Nick Etz and Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF, 38 pp.)](papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.pdf) · [LaTeX source](papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex) · [Proof audit](papers/briancon-iarrobino-hall-mass-and-hankel-moments/PROOF-AUDIT.md) · [Lean 4.36.0 library](Lean/BrianconIarrobinoHallMassHankel.lean) · [Axiom audit](Lean/AXIOM-AUDIT.txt)

## The results

- **Theorem A (The Briançon–Iarrobino Conjecture in every dimension and characteristic; Part I, Sections 2–5).** Over any algebraically closed field $\Bbbk$ of arbitrary characteristic, for every $r \ge 3$, $k \ge 1$, and $n = \binom{k+r-1}{r}$, the maximum Zariski tangent dimension on $\operatorname{Hilb}^n(\mathbb{A}^r_{\Bbbk})$ is $\binom{k+r-2}{r-1}\binom{k+r-1}{r-1}$, attained precisely at the ideals $\mathfrak{m}_p^k$ ($p \in \mathbb{A}^r(\Bbbk)$). Moreover, every nonempty zero-dimensional subscheme of $\mathbb{A}^r_{\Bbbk}$ of length $0 < n' < n$ has strictly smaller tangent dimension per unit length.
- **Theorem B (Hall mass of line-separated modules over $\mathbb{F}_q[[x, y, z]]$; Part II, Sections 6–7).** For every prime power $q$ and all integers $n, a \ge 0$, the Hall mass $\sum 1/\#\operatorname{Aut}_R(U)$ over isomorphism classes of finite-length line-separated $\mathbb{F}_q[[x, y, z]]$-modules of length $n$ and generic-line length $a = \dim_{\mathcal{F}} \mathcal{D}(U)$ is at most $q^{-a^2 + O(n)}$, uniformly in $q$, with sharp leading coefficient $1$ (attained at $n = a$ by $\mathbb{F}_q^a$). Equivalently, the number of commuting nilpotent triples on $\mathbb{F}_q^n$ defining a separated module with $A(U) = a$ is at most $q^{n^2 - a^2 + O(n)}$.
- **Theorem C (Line embeddings and sharp submodule counts in dimension $r \ge 3$; Part II, Section 8).** For a finite-length module $M$ over $R_r = \mathbb{F}_q[[x_1,\dots,x_r]]$ ($r \ge 3$), generic-line separation is equivalent to embedding (after scalar extension) into a direct sum of truncated line modules on individually generic lines—with exact minimum summand count $L = \dim_{\mathbb{F}_q} \operatorname{soc} M$, achievable on jointly independent lines—and also equivalent to embedding over $\mathbb{F}_q$ into $\bigoplus R_r/\mathfrak{m}^d$. Every separated module $M$ of length $n$ (and every subquotient of $M$) satisfies $L^2/4 - O(1) \le \log_q \#\{U \subseteq M\} \le L^2/4 + O(n)$ uniformly in $q$, and every finite-length module $M$ satisfies the defect bound $\log_q \#\{U \subseteq M\} \le (L + |N|)^2/4 + O(|M|)$, where $N = \ker(M \to \mathcal{D}_r(M))$ and $L = \dim_{\mathbb{F}_q} \operatorname{soc}(M/N)$.
- **Theorem D (Hankel recovery, Gorenstein dimensions, and uniform finite-field asymptotics; Part III, Sections 9–11).** For every $r \ge 1$, put $c_r = 2^{r-1}$, $C_r = \max(r+1, c_r)$, and $\alpha_r = 1 - 1/r$. Over any field, every punctual rank-$n$ multivariate Hankel moment sequence is uniquely determined by $r+1$ downsets of size at most $n$ and at most $c_r n$ explicit moments ($|\mathcal{E}| \le c_r n - r$ for $r \ge 3$ and $|\mathcal{E}| + r \le C_r n$ for all $r, n \ge 1$), and is reconstructed by linear algebra in polynomial time in $n$ for fixed $r$. Over every algebraically closed field $\Bbbk$, $(c_r - 1)n - O_r(n^{\alpha_r}) \le \dim \operatorname{Gor}_r^0(n) \le (c_r - 1)n$ and $(C_r - 1)n - O_r(n^{\alpha_r}) \le \dim \operatorname{Gor}_r(n) \le (C_r - 1)n$, with both upper bounds valid for all $n \ge 1$ and attained at every $n \ge 1$ for $r \le 3$. Over $\mathbb{F}_q$, uniformly in all prime powers $q$ (including $q = 2$), $\log_q H_r^0(n, q) = c_r n + O_r(n^{\alpha_r}\log(2n))$, $\log_q G_r^0(n, q) = (c_r - 1)n + O_r(n^{\alpha_r}\log(2n))$, $\log_q H_r(n, q) = C_r n + O_r(n/\log(2n))$, and $\log_q G_r(n, q) = (C_r - 1)n + O_r(n/\log(2n))$.
- **Corollary E (Punctual ideals with bounded late socle; Parts II and III, Section 11).** For $r \ge 3$, $n \ge 1$, $D \ge 1$, and $s \ge 0$, the base-$q$ logarithm of the number of punctual colength-$n$ ideals $I \subset \mathbb{F}_q[x_1,\dots,x_r]$ whose quotient $A$ satisfies $\dim_{\mathbb{F}_q}(\operatorname{soc} A \cap \mathfrak{m}^D A) \le s$ is at most $\frac{1}{4}\binom{D + r - 2}{r - 1}^2 + O_r(D^r + sn)$, uniformly in $q$.

## Prior work

The maximal tangent dimension conjecture for $\operatorname{Hilb}^n(\mathbb{A}^r)$ was formulated by Briançon and Iarrobino (1978), building on the generic initial ideal theory of Galligo (1974). In three dimensions, Ramkumar and Sammartano (2022) advanced the analysis of tangent spaces to $\operatorname{Hilb}^n(\mathbb{P}^3)$, Mackenzie and Rezaee (2025) proved the three-dimensional Briançon–Iarrobino conjecture, and Rezaee and Saberi (2026) analyzed obstructions at intermediate lengths between consecutive tetrahedral numbers; Theorem A establishes the full conjecture in every dimension $r \ge 3$ and every characteristic. On the Hilbert-function, Gorenstein, and inverse-system side, the paper builds on Macaulay's inverse-system duality (1916), Macaulay's characterization of Hilbert functions and monomial shadows (1927), and Iarrobino's symmetric decomposition of associated graded Artinian Gorenstein algebras (1994). All of these are cited in the manuscript.

## Dependencies and formalization status

The proofs are completely unconditional and use only classical published results: standard initial-ideal flat degeneration, Galligo's theorem in characteristic zero, two-variable Koszul resolutions, Nakayama's lemma, Krull–Schmidt, elementary divisors over a discrete valuation ring, Macaulay's inverse-system duality, and elementary Galois descent over finite fields. No modern preprint is a logical dependency.

**Lean status.** The historical root library does not itself prove Theorems A–D and Corollary E: their statements enter as `Prop` fields of `LocalAlgebraFramework` in `Hypotheses.lean`. A separately released, independently replayed [all-ideal proof of Theorem A](research-drafts/all-ideal-lean-2026-12-26/README.md) now establishes the full statement in ideal coordinates for all ideals, in every stated dimension and characteristic, with only the three standard Lean axioms. The geometric tangent-space identification remains in the paper at that endpoint; Theorems B–D and Corollary E have separate verification scope. The supporting declarations below describe the historical root library, not the newer continuation.

The Lean 4.36.0 + Mathlib v4.36.0 library (`Lean/BrianconIarrobinoHallMassHankel/`) verifies **67 audited declarations** using only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`; see [AXIOM-AUDIT.txt](Lean/AXIOM-AUDIT.txt)):
- **62 unconditional theorems** covering:
  - *Part I (`BrianconProfile.lean`, 24 theorems):* simplicial polynomials $F_j(x)$, Pascal identity, binomial evaluation, monotonicity, and sign on $(-1, 0]$ (Section 1 and Lemma 3.2); exact Rolle root-interlacing factorization and log-concavity of $F_m'$, antitone slope $f'(F_m(x))$, concavity tangent inequality, and strict monotonicity of $f'(F_m(x)) F_{m+1}(x)$ (Lemma 4.3); simplex first-variation ratio $\ge 1$, antitonicity of $c_t^*$, and strict positivity $\sum w_t c_t^* > 0$ (Lemma 4.2); Cauchy MVT normalized-deficit monotonicity, weighted Chebyshev inequality, and the **complete machine-checked proof of the Sharp Profile Inequality** (Theorem 4.1, including exact uniqueness); strict per-unit-length bound for $0 < n' < F_r(k)$, strict monotonicity in $k$, and low-dimensional checks (Section 5).
  - *Part II (`HallMassAndSubmodules.lean`, 14 theorems):* two-direction relation dimension algebra (Lemma 6.2); adapted-tuple exponent bookkeeping, split-summand exact algebraic identity (including $b_0 = 0$), and uniform positive lower bound $1/4 < \prod_{j=1}^m (1 - 2^{-j}) \le \prod_{j=1}^m (1 - q^{-j})$ (Lemma 7.1); per-step lower bound, exact algebraic rewrite, the **complete machine-checked fixed-line telescoping sum** $\Sigma \ge A_m^2$, profile count bound, and sharpness $\#\operatorname{GL}_a(\mathbb{F}_q) \le q^{a^2}$ (Theorem B); quadratic submodule optimization $aL - a^2 \le L^2/4$ with integer lower bound $L^2/4 - 1/4$, Gaussian binomial lower bound, DVR $\operatorname{Hom}$ length bound, and defect quadratic bound $(L + b)^2/4$ (Theorem C).
  - *Part III (`HankelMoments.lean`, 17 theorems):* symmetric rank-table off-diagonal identity (Lemma 9.1); all punctual and unrestricted Hankel encoding bounds ($|\mathcal{E}| \le 2^{r-1}n$, $|\mathcal{E}| \le 2^{r-1}n - r$ for $r \ge 3$, and $|\mathcal{E}| + r \le C_r n$ for all $r, n \ge 1$; Proposition 9.3); downset antichain splitting (Lemma 9.4); **complete machine-checked parallelogram-identity permutation uniqueness** on finite sets in $\mathbb{R}^r$, **exact Boolean-cube alternating-sum nonvanishing** over every commutative ring including $\mathbb{F}_2$, Schur-complement zero-pattern $i + j \le d - p < d$, and exact rank identity (Lemma 10.1); growth-constant regime transitions for $C_r = \max(r+1, 2^{r-1})$, global support-type cost aggregation, degree-$n$ closed-point lower bound, punctual unit-group bounds, downset/late-socle exponent bounds, dimension shift, and the late-socle combination bound (Theorem D and Corollary E).
  - *Deep bridges (`DeepBridges.lean`, 7 theorems):* level-downset double-summation aggregation (Proposition 3.1), 2D Borel-fixed downset column antitonicity (Lemma 3.2), commuting-operator socle-rank identity (Lemma 6.1), Hankel second-difference symmetry (Lemma 9.1), well-founded downward `≺`-induction witness recovery (Proposition 9.3(i)), and finite-dimensional Macaulay perfect-pairing dimension identity and double duality `(I^⊥)^⊥ = I` (Lemma 11.1).
- **5 headline interface declarations** (`theorem_A`, `theorem_B`, `theorem_C`, `theorem_D`, and `corollary_E` in `Paper.lean`), one for each headline result. These are not standalone formalizations of Theorems A–D and Corollary E: each statement is a `Prop` field of `LocalAlgebraFramework` (`Hypotheses.lean`) recording the paper's classical commutative-algebra and algebraic-geometry steps as typed assumptions, and each proof returns the corresponding conclusion after feeding in the unconditional Lean theorems and classical inputs; there are no custom axioms.

The commutative-algebra and algebraic-geometry arguments (initial-ideal degeneration, Galligo's theorem, two-variable Koszul $\operatorname{Ext}^1$ and $\operatorname{Tor}_1$, DVR line embeddings, constructibility, and Macaulay inverse-system duality) remain on paper (`[W]`).

See [PROOF-AUDIT.md](papers/briancon-iarrobino-hall-mass-and-hankel-moments/PROOF-AUDIT.md) for the full claim-by-claim audit across all 38 pages.

## History

The proofs were first written as drafts in `research/local-algebras/` of the Eidetic Arithmetic working repository on 13 December 2026 (UTC): `briancon.tex` (Part I, commit `101f45aa9`), `directional.tex` (Part II, commit `3fd202e8f`), and `moments.tex` (Part III, commit `d86e742d3`). The three drafts were synthesized into a single manuscript on 18 December 2026 (commit `4d58c08f4`), and the Lean 4.36.0 library was added to this staging release the same day.

## Build and verify

Verify checksums, Lean 4.36.0 build, and axiom audit from a clean standalone clone:

```sh
bash scripts/verify.sh
```

Inside the monorepo with the shared Mathlib cache:

```sh
bash scripts/verify.sh --shared-packages ../../tools/lean/.lake/packages
```

Rebuild the 38-page PDF (three passes):

```sh
cd papers/briancon-iarrobino-hall-mass-and-hankel-moments
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
```

## License

Code and Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.

## Research drafts

- [Local algebra counting and reconstruction (26 December 2026)](research-drafts/local-algebra-counting-2026-12-26/): five exact draft manuscripts on rectangular Hankel recovery, generic line rigidity, layer lower bounds, kernel flags and two-plane sections; fixed-field unrestricted quarter bound was open at that source checkpoint; see the later continuation below. Dated source provenance and finite verification notes.

- [Fixed-field quarter and extremal local algebra families (26 December 2026, later continuation)](research-drafts/fixed-field-quarter-2026-12-26/): eleven exact new research-draft manuscripts, including the claimed sharp quarter exponent over every finite field, socle spectrum, determinant contact, upper-tail Betti tables and two-step extremizers. Original proof checkpoints, ten fresh finite checker replays and proof inputs. These are draft theorems pending independent review.

- [Threefold cap profile, determinant contact and Quot components (26 December 2026, further continuation)](research-drafts/threefold-cap-and-determinants-2026-12-26/): seven exact PDF/TeX manuscripts and two Markdown continuations, including the proposed unrestricted three-variable cap profile, fixed-field Smith balance, both mixed orientations at every sufficiently large exact length/type, determinant Newton bound and near-maximal Quot components. The independent quarter audit covers the earlier result only; seven finite checker replays, exact proof inputs and source pins are included.

- [Generator spans and regular pencils (26 December 2026)](research-drafts/regular-pencils-and-generator-spans-2026-12-26/): two exact PDF/TeX research drafts on sharp generator-span specialization, fixed-field counting obstructions, and regular-pencil cumulative loss. Three original checkers and fresh finite verification are included.

- [Two and three radical arrows (26 December 2026)](research-drafts/two-and-three-arrows-2026-12-26/): three exact PDF/TeX drafts extend arbitrary two-arrow split comparisons, identify the quadratic geometric/finite-field count gap at three arrows, and prove a same-field small-defect comparison with a sharp one-unit allowance. Original checker routines freshly replayed; unrestricted large coupled three-arrow splits remain open.

- [Graph translation: near-full thresholds and few-term profiles (26 December 2026)](research-drafts/graph-translation-2026-12-26/README.md): dated research drafts, exact sources and finite-check material, with verification boundaries preserved.

- [All-ideal Briançon–Iarrobino Theorem A Lean proof draft (26 December 2026)](research-drafts/all-ideal-lean-2026-12-26/README.md): complete ideal-coordinate proof and exact transitive Lean source package, including the earlier profile inequality. The source-integrity team's clean Lean 4.36.0 replay of all 43 reachable modules and the named three-standard-axiom endpoint are recorded in the guide. The historical interface description above remains correct for the original library; this does not extend the replay to Theorems B–D or Corollary E.

- [Random arrow counts and splitting (26 December 2026)](research-drafts/random-arrow-counts-2026-12-26/README.md): two exact drafts on simultaneous random-plane image counts and extension comparison for independent triples of arbitrary relative dimensions. Verification is limited to source identities in this release.

- [Deterministic splitting and robust rank-drop obstructions (26 December 2026)](research-drafts/deterministic-splitting-and-rank-drops-2026-12-26/README.md): six new PDF/TeX drafts and one direct supporting manuscript cover per-summand boundary conditions, approximate-endomorphism paths, common-translate robust packing, coefficient-order optimization and random triples in arbitrary dimensions. All source bytes verified; unrestricted deterministic splitting still open; fresh checker replays pending.

- [Reversible list tests and per-summand square-root boundary comparison (27 December 2026)](research-drafts/reversible-list-tests-2026-12-27/README.md): two new/updated manuscripts and direct small-surplus comparison; exact proof inputs and fresh finite replays. Unrestricted coupled-subspace comparison still open.

- [Affine rank comparisons and deterministic splitting (27 December 2026)](research-drafts/affine-rank-comparisons-2026-12-27/README.md): seven new exact PDF/TeX research drafts, including the all-flag two-rank density criterion and reduction to brick annihilators, with their exact finite checkers and direct proof dependencies. The unrestricted coupled comparison is not claimed; independent full replay remains pending.

- [Theorem A for embedded first-order deformations (27 December 2026)](research-drafts/hilbert-first-order-2026-12-27/README.md): eight exact new Lean modules extend the earlier audited all-ideal endpoint to the vector space of embedded dual-number ideal lifts with free quotient. Reproduction uses the unchanged 43-module baseline; the 51-module closure and new endpoint await independent replay.

- [Morphism dimensions and joint projection counts (27 December 2026)](research-drafts/morphism-and-projection-counts-2026-12-27/README.md): nine exact new research manuscripts and the revised free-corner proof, including the sharp morphism-dimension multiplier across all positive real slopes, separated low-rank packing, scalar-hull comparisons and Jordan-module projection estimates. Exact local checker sources and direct dependencies; source identity verified, no fresh full replay claimed.

- [Weighted splitting and rank moments — continuation (27 December 2026)](research-drafts/morphism-and-projection-counts-2026-12-27/CONTINUATION-0642.md): five credited research drafts; sharp estimates under expansion hypotheses, not unrestricted deterministic splitting.

- [Exact three-arrow reductions and local-injection obstruction — continuation (27 December 2026)](research-drafts/morphism-and-projection-counts-2026-12-27/CONTINUATION-0831.md): lossless reduction of all superlinear losses to one macroscopic imaginary subobject, and sharp failure of local-injection tests; unrestricted three-arrow comparison remains open.


- [Independent geometric quarter-coefficient audit (27 December 2026)](research-drafts/geometric-quarter-audit-2026-12-27/README.md): complete separate written reconstruction of Hilbert/Quot dimension and stability, with explicit verification and precedence boundaries.

- [Standalone sharp Hilbert/Quot dimension and Lean package (updated 2 January 2027)](research-drafts/sharp-hilbert-quot-2026-12-27/README.md): source-reported 526 geometry-module pinned replay, 595 named geometry axiom queries, standard-only or axiom-free. The closed Grassmannian immersion, coefficient-marking transport, and canonical affine pushforward mate are now checked at the recorded endpoints; general relative Quot representability is still not certified. No fresh kernel run by this publication sync.

- [Separated successful completions and intermediate images (28 December 2026)](research-drafts/stopping-packings-2026-12-28/README.md): stopping-cell packing bounds and traversable-image obstruction estimates in the three-arrow splitting program. Unrestricted weighted comparison remains open. Exact manuscripts, proof inputs and finite checker sources.
