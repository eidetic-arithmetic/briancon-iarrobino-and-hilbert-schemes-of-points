# Affine rank comparisons and deterministic splitting — research drafts (27 December 2026)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/affine-rank-comparisons-2026-12-27). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

These seven research manuscripts continue the [reversible list tests](../reversible-list-tests-2026-12-27/README.md) and [deterministic splitting program](../deterministic-splitting-and-rank-drops-2026-12-26/README.md). The key new advance is an unrestricted choice of flags and cross maps under the two-rank density threshold, together with a structural reduction to brick annihilators. The arbitrary coupled three-arrow comparison remains open; the seven statements below have the hypotheses in their own sources. All are research drafts, not independently certified final theorems.

## Manuscripts

- [free-corner.pdf](free-corner.pdf) · [TeX](free-corner.tex) — Delete a free corner even if the opposite block is nonzero; remove a nilpotent intertwiner from the trace annihilator with cost at most 2^(12v). Together with off-diagonal comparison, reduces a possible superlinear loss to brick annihilators. Latest source edit: `efaa9c9466fd963c10b9cecc73a195076fb1951c` (02:27 UTC, 27 December).
- [column-density.pdf](column-density.pdf) · [TeX](column-density.tex) — All-flag, all-budget q^O(N) ordered-list and weighted submodule comparison when the joint graded column rank is at least (1309/500) times its joint row rank. No proper-subspace expansion test in this regime. Latest source edit: `4601902aca27ee0dc0f6045c6322d789da01a0d9` (02:17 UTC, 27 December).
- [off-diagonal.pdf](off-diagonal.pdf) · [TeX](off-diagonal.tex) — If all off-diagonal blocks are free and support the requested rank h, the shifted rank ball is at most 2^36 times the centered rank-h shell; otherwise reduce to one diagonal projection at that cost. Latest source edit: `b78e4971d5c3f38453483af4626e32ded3bd52b7` (02:07 UTC, 27 December).
- [sparse-triples.pdf](sparse-triples.pdf) · [TeX](sparse-triples.tex) — All-flag comparison with q^O(N+Δ²) loss, where Δ measures shortfalls against graded expansion 63/26 and injectivity of every independent coefficient pair. Latest source edit: `b78e4971d5c3f38453483af4626e32ded3bd52b7` (02:07 UTC, 27 December).
- [directional-kernels.pdf](directional-kernels.pdf) · [TeX](directional-kernels.tex) — Translated rank balls and containing-plane incidences with q^Oₚ(m+y+Δ²) loss relative to centered counts under the defined input-projection rank shortfall. Latest source edit: `96a586612e6b2ba1a11031557851c20bb124fda2` (01:38 UTC, 27 December).
- [positive-tests.pdf](positive-tests.pdf) · [TeX](positive-tests.tex) — Optimal dimension-only cost of positive Fourier majorants up to linear error in the log, plus a quadratic overcharge for two stable three-arrow summands. This is a limitation of the positive-majorant method, not a counterexample to the underlying split comparison. Latest source edit: `32b545d2059e4186f2c7d87d58a9e0f73e6acd17` (01:26 UTC, 27 December).
- [dense-triples.pdf](dense-triples.pdf) · [TeX](dense-triples.tex) — Two uniform intervals inside the three-arrow cone with q^O(N) bound under the manuscript's separate dimension-ratio and expansion conditions. Latest source edit: `fc992f251a3f148a368c15867cb8e99e5c4e6bfd` (01:09 UTC, 27 December).

## Provenance, dependencies and checks

Exact PDF and TeX originals, at the Eidetic Arithmetic working-repository checkpoint `36426f0cbaee9494e1382649cd82dfae30f4f10d` (27 December 2026, 02:42 UTC); source paths and git blob IDs are in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv). The five prior direct proof references are included byte-identically so the original manuscript-relative links work: [graph-blocks](graph-blocks.pdf), [grouped-arrows](grouped-arrows.pdf), [tuple-test](tuple-test.pdf), [dual-ranks](dual-ranks.pdf), [uniform-triples](uniform-triples.pdf). These earlier papers remain in their prior public collections, with their earlier proofs and checker companions unchanged.

The seven original finite checkers and their four exact library imports are in [checks/](checks/). They contain rational identities, finite matrix tests and the supplied proof-side inequality checks; they are not a global proof audit. Sources and generated Git blob identities were verified during this export. A fresh full finite replay or Lean proof is not asserted for these seven new manuscripts. To reproduce, run from this directory:

```sh
for f in free_corner column_density off_diagonal sparse_triples directional_kernels positive_tests dense_triples; do
    python3 -B checks/$f.py || exit 1
done
sha256sum -c SHA256SUMS
```
