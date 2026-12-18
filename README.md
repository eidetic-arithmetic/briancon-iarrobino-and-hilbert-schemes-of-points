# The Briançon–Iarrobino Conjecture, Hall Mass of Line-Separated Modules, and Hankel Moments of Gorenstein Hilbert Schemes

A self-contained, 37-page manuscript with complete, referee-checkable proofs synthesizing three 100% unconditional families of sharp structural, enumerative, and geometric theorems on zero-dimensional ideals, finite-length modules, and Gorenstein schemes over polynomial and formal power series rings (relying exclusively on classical commutative algebra, linear algebra, and combinatorics).

Jason Gray.

[Read the paper (PDF)](papers/briancon-iarrobino-conjecture-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.pdf) · [LaTeX source](papers/briancon-iarrobino-conjecture-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex)

## Main Results and Section Map

### Section 1 — Introduction and Main Results
- **Theorem A (Briançon–Iarrobino Conjecture in Every Dimension and Characteristic):** For every algebraically closed field $\Bbbk$ of arbitrary characteristic, every $r \ge 3$, $k \ge 1$, and $n = \binom{k+r-1}{r}$, the maximum Zariski tangent dimension on $\operatorname{Hilb}^n(\mathbb{A}^r_{\Bbbk})$ is $\binom{k+r-2}{r-1}\binom{k+r-1}{r-1}$, attained precisely at $\mathfrak{m}_p^k$ ($p \in \mathbb{A}^r(\Bbbk)$); moreover, every nonempty subscheme of length $0 < n' < n$ has strictly smaller tangent dimension per unit length.
- **Theorem B (Hall Mass of Line-Separated Modules over $\mathbb{F}_q[[x,y,z]]$):** Uniformly over all prime powers $q$ and integers $n, a \ge 0$, the Hall mass $\sum 1/\#\operatorname{Aut}_R(U)$ over isomorphism classes of generically line-separated modules of length $n$ and generic-line length $a$ is at most $q^{-a^2 + O(n)}$ (sharp leading constant $1$, realized at $n = a$ by $\mathbb{F}_q^a$).
- **Theorem C (Line Embeddings and Sharp Submodule Counts in Dimension $r \ge 3$):**
  1. Three-way equivalence of generic-line separation, embedding (after scalar extension) into a direct sum of truncated line modules on individually generic lines (minimum $L = \dim_{\mathbb{F}_q} \operatorname{soc} M$ summands, achievable on jointly independent lines), and embedding over $\mathbb{F}_q$ into $\bigoplus R_r/\mathfrak{m}^d$.
  2. Sharp submodule count $L^2/4 - O(1) \le \log_q \#\{U \subseteq M\} \le L^2/4 + O(n)$ for every separated $R_r$-module $M$ of length $n$ (and all its subquotients), with absolute implied constants.
  3. Defect bound $\log_q \#\{U \subseteq M\} \le (L + b)^2/4 + O(|M|)$ for arbitrary finite-length $R_r$-modules, where $N = \ker(M \to \mathcal{D}_r(M))$, $b = |N|$, and $L = \dim_{\mathbb{F}_q} \operatorname{soc}(M/N)$.
- **Theorem D (Hankel Recovery, Gorenstein Dimensions, and Finite-Field Moment Counts):** For every $r \ge 1$, with $c_r = 2^{r-1}$, $C_r = \max(r+1, c_r)$, and $\alpha_r = 1 - 1/r$:
  1. Explicit determination of every punctual rank-$n$ moment sequence over any field by $r+1$ downsets $T_0, \dots, T_r$ of size $\le n$ and at most $c_r n$ explicit moments ($|\mathcal{E}| \le c_r n - r$ for $r \ge 3$, $|\mathcal{E}| + r \le C_r n$ for all $r \ge 1$), with a polynomial-time linear-algebra reconstruction algorithm.
  2. Exact universal upper bounds $\dim \operatorname{Gor}_r^0(n) \le (c_r - 1)n$ and $\dim \operatorname{Gor}_r(n) \le (C_r - 1)n$ for all $n \ge 1$ over every algebraically closed field (attained for every $n \ge 1$ when $r \le 3$), with matching lower bounds up to $O_r(n^{\alpha_r})$ (and $+n$ for moment loci).
  3. Uniform-in-$q$ finite-field asymptotics (valid down to $q = 2$) for $\log_q H_r^0(n,q)$, $\log_q G_r^0(n,q)$, $\log_q H_r(n,q)$, and $\log_q G_r(n,q)$.
- **Corollary E (Punctual Ideals with Bounded Late Socle):** Combining Theorem C(ii) and Theorem D(iii), for $r \ge 3$ and $D \ge 1$, punctual colength-$n$ ideals over $\mathbb{F}_q$ satisfying $\dim_{\mathbb{F}_q}(\operatorname{soc} A \cap \mathfrak{m}^D A) \le s$ have base-$q$ logarithmic count at most $\frac{1}{4}\binom{D+r-2}{r-1}^2 + O_r(D^r + sn)$, preserving the $1/4$ coefficient whenever $D \le (1 + o(1))(r!n)^{1/r}$ and $s = o(n^{1-2/r})$ with no restriction on tail length beyond $n$.

### Detailed Section Breakdown
- **Part I — The Briançon–Iarrobino Conjecture (Sections 2–5):**
  - *Section 2:* Predecessor restrictions (Lemma 2.1) and two-variable Koszul duality with two colon-ideal corrections (Lemma 2.2).
  - *Section 3:* Aggregated tangent bound (Proposition 3.1) and strongly stable shadow inequality (Lemma 3.2).
  - *Section 4:* Sharp profile inequality (Theorem 4.1), weighted first variation at the simplex (Lemma 4.2), and concavity/monotonicity of $f$ (Lemma 4.3).
  - *Section 5:* Equality for strongly stable ideals, field independence of monomial tangent dimensions, characteristic-zero Galligo degeneration, strict per-unit-length bound for $0 < n' < n$, exclusion of multiple supports, and $\mathfrak{m}_0$-adic associated graded uniqueness (Proof of Theorem A).
- **Part II — Hall Mass and Submodule Counts for Line-Separated Modules (Sections 6–8):**
  - *Section 6:* Persistence of separation, $U[l] = \operatorname{soc} U$, $E(U) \ge A(U)$, and monotonicity of $\dim \operatorname{soc} U - E(U)$ (Lemma 6.1); two-direction relation intersection via planar Koszul $\operatorname{Tor}_1$ (Lemma 6.2).
  - *Section 7:* Single socle-extension mass ratio for nonsplit and split summands (Lemma 7.1); self-paying fixed-line summation by parts (Proof of Theorem B).
  - *Section 8:* Three-way line-embedding characterization (Proposition 8.1); submodule count for separated modules/subquotients and defect bound for general finite-length modules (Proof of Theorem C).
- **Part III — Hankel Moments, Gorenstein Hilbert Schemes, and Bounded Late Socle (Sections 9–11):**
  - *Section 9:* Symmetric rank table $b_{ij}$ (Lemma 9.1), paired-witness recovery and polynomial-time reconstruction (Proposition 9.3), and downset count / constructible strata bounds (Lemma 9.4).
  - *Section 10:* Compressed degree-$d$ pairings (with parallelogram-identity uniqueness and Boolean-cube nonvanishing over $\mathbb{F}_2$) plus one-variable Schur-complement extension at every length $n \ge 1$ over every field (Lemma 10.1).
  - *Section 11:* Characteristic-free Gorenstein perfect-pairing duality (Lemma 11.1), global dimensions and uniform-in-$q$ finite-field asymptotics (Proof of Theorem D), and late-socle punctual ideal bound synthesizing Parts II and III (Proof of Corollary E).

## Unconditionality & Dependency Status

Every theorem and corollary in this paper is **100% unconditional**, with **zero** unproved hypotheses, external modern conjectures, or unpublished companion-draft dependencies. Classical inputs are limited to standard initial-ideal flat degeneration, Galligo's theorem (1974) in characteristic zero, Koszul resolutions, Nakayama's lemma, Krull–Schmidt, elementary divisors over a DVR, Macaulay inverse-system duality (1916), and elementary Galois descent over finite fields.

## Formalization status

All proofs are currently on paper. A Lean 4 formalization (Lean 4.36.0 with Mathlib v4.36.0) is to come.

## Build the manuscript

```sh
cd papers/briancon-iarrobino-conjecture-hall-mass-and-hankel-moments
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
pdflatex -interaction=nonstopmode -halt-on-error Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex
```
