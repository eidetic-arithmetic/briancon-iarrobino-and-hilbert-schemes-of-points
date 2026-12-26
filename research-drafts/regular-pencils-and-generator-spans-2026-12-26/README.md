# Generator spans and regular pencils — research drafts, 26 December 2026 (UTC)

This collection preserves two exact manuscripts and their original verification scripts, following the [fixed-field quarter](../fixed-field-quarter-2026-12-26/) and [threefold cap profile](../threefold-cap-and-determinants-2026-12-26/) collections. These are new research drafts, not a claim of independent peer review or Lean certification.

## Results and limits

- [What a lost generator span must pay](span-loss.pdf) ([TeX](span-loss.tex), 10 pages): Theorems 1.1 and 2.1 give a sharp parameter-dimension gain when the span of a capped generator list shrinks under specialization. Over an algebraically closed field, an (s)-dimensional family of (d)-dimensional submodules with at most (b) generators modulo a fixed common submodule yields (b)-generated submodules of some dimension (e ≤ d), with at least (s+b(d-e)) parameters. The result identifies a full-dimensional component in an actual curve limit, not every component or individual specialization. The finite-field counterexample shows exponential loss at fixed length (even when allowing weighted shorter lengths) for a fixed algebra.
- [Counting almost invariant spaces after splitting](growth-pencils.pdf) ([TeX](growth-pencils.tex), 8 pages): Theorem 1.1 bounds cumulative loss by (q^{6n}) for regular pencils when every zero-growth count weakly increases; this applies even if every rational member is singular. Theorem 6.1 gives the weighted generator-budget and length-cutoff comparison for equal-sided splits. Logarithmic linear loss is sharp in order. Singular pencils, unequal splits and arbitrary triples remain outside the theorem.

## Proof inputs and verification

The source sections cite [Counting submodules with a bound on generators](../fixed-field-quarter-2026-12-26/capped.tex) and [The full cap profile on a smooth threefold](../threefold-cap-and-determinants-2026-12-26/unrestricted-three.tex), both already public and matched byte-for-byte at the selected source revision. The span paper's private passage-study citation is historical motivation, not a mathematical proof dependency. The growth paper also cites the published Prasad–Ram and Ram subspace-profile results.

Original checks: [span loss](checks/span_loss.py), [fixed algebra](checks/fixed_span.py), [growth pencils](checks/growth_pencils.py). Fresh full span-loss and growth-pencil replays and targeted fixed-algebra comparison checks passed; see [replay](REPLAY.txt). No new full mathematical audit or PDF rebuild. The earlier independent quarter audit does not cover these new extensions.

First source checkpoints: `f328b878072467567f893e3baa215e19bb1169da` (08:12:56 UTC) and `d638c205634973807b7e12dac97f54555e7db998` (08:35:27 UTC). Exact [source pins](SOURCE-PINS.tsv) use `15439caa3ce46c05b8aee2bb0624b360ee34bfad`. Verify files with [SHA256SUMS](SHA256SUMS).
