# Deterministic splitting and rank drops — research drafts (26 December 2026 UTC)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/deterministic-splitting-and-rank-drops-2026-12-26). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

These are exact source manuscripts, existing PDFs and finite-field checkers from the local-algebra program, pinned at `dd5cc3773e79a35a6d94ac45d5815ea7fec8cf79`. They extend the [random-arrow drafts](../random-arrow-counts-2026-12-26/) and [graph-translation drafts](../graph-translation-2026-12-26/).

## Read the new results

- [Separate changes in many large summands](many-summands.pdf) ([TeX](many-summands.tex)): Theorem 1.1 gives weighted submodule and ordered-list comparison with factor $q^{O_C(N+w^2)}$ when one diagonal factor is a direct sum of arbitrary real indecomposables, pieces of size at most $w$, and large imaginary indecomposables each within bounded distance of either boundary. The opposite factor and all cross maps are arbitrary. The complementary-slope refinements permit total distance of order square root of $N$ in the stated orientation. Thus $w=O(\sqrt N)$ gives linear logarithmic loss.
- [Recovering a rank drop from a failed splitting](rank-drops.pdf) ([TeX](rank-drops.tex)): Theorem 4.2 gives linear logarithmic loss under the bounded-rank-step, bounded joint-error approximate-endomorphism path condition on the subobject (including the indecomposable triple $(I,J,J^t)$ with a single shift). Theorem 5.1 extends to certain filtrations over fixed local algebras. The robust packing results force a superlinear logarithmic loss, if it occurs, to yield exponentially many separated outputs for one common translate with obstructions persisting under nearby flags in both orientations. This is a necessary condition, not a proof of a counterexample or a full unrestricted splitting bound.
- [Choosing the coefficient order and repairing its hypotheses](coefficient-tests.pdf) ([TeX](coefficient-tests.tex)): Theorems 1.1 and 3.1 distinguish minimum slack of a given system from minimum added input dimensions needed for zero slack. Scalar summands suffice for the latter; paths and matching lower bounds certify optimization over orders. Optimizing this test does not determine optimality among all proof methods.
- [Splitting random triples in every dimension](uniform-triples.pdf) ([TeX](uniform-triples.tex)): independent uniform triples with arbitrary relative dimensions and with probability $1-O_H(N^{-H})$ give a $q^{O_H(N)}$ weighted comparison simultaneously for all cross maps and all generator/length cutoffs. The separate joint-image counting theorem treats fixed $p\ge3$ within the open imaginary cone, with the stated probability in its quadratic-form excess. The all-product weighted comparison concerns three arrows, not arbitrary $p$.
- [Splitting three arrows near the real roots](outer-blocks.pdf) ([TeX](outer-blocks.tex)): predecessor using bounded total distance and a common deletion, and arbitrary flag comparisons.
- [Splitting by groups of coefficient directions](grouped-arrows.pdf) ([TeX](grouped-arrows.tex)): for three arrows with any flag, logarithmic loss $O(N+(11b-\tau)_+^2)$ for every length, where $\tau$ is the codimension of the common kernel on the split top. Its broader chain test allows square-root errors for a fixed number of arrows.
- [Choosing the kernel test along a flag](adaptive-kernels.pdf) ([TeX](adaptive-kernels.tex)): directly cited supporting manuscript on adaptive graph bounds and changing the choice of test. Its random exponent does not assert a deterministic unrestricted theorem.

The main remaining case is two arbitrary large indecomposable factors deep in the imaginary cone; no unrestricted deterministic three-arrow comparison is asserted. The papers retain their original source links. Public copies of older direct mathematical dependencies at the same source blob identities are available in [two and three arrows](../two-and-three-arrows-2026-12-26/) (graph-blocks, two-arrows), [graph translation](../graph-translation-2026-12-26/) (rank-updates, near-full, few-terms), and [random arrow counts](../random-arrow-counts-2026-12-26/) (random-planes, random-splits).

## Verification

All 24 original files are Git-blob-verified byte for byte, and SHA-256 digests are listed in [SHA256SUMS](SHA256SUMS). The [source manifest](SOURCE-BLOBS.tsv) records the pinned source revision, original path and Git blob for each file. These are research drafts; no fresh replay, independent full mathematical audit, Lean proof, or LaTeX rebuild is claimed in this edition. The exact checker scripts accompany the original manuscripts, together with their directly imported modules. Run from this directory with Python 3:

```sh
sha256sum -c SHA256SUMS
for x in many_summands rank_drops uniform_triples outer_blocks grouped_arrows adaptive_kernels; do
  python3 -B "checks/$x.py"
done
```

The coefficient-order manuscript contains a separate finite-certification argument; the source program reports matching optima on 16 fresh coefficient problems. Its internal experimental proof-discovery machinery is not supplied here. Existing all-ideal Lean source is separately preserved; independent endpoint replay remains pending.
