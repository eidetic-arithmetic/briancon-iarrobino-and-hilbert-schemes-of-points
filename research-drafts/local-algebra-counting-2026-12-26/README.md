# Local algebra counting and reconstruction — research drafts

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/local-algebra-counting-2026-12-26). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

**Public draft release: 26 December 2026 (UTC).** Original research checkpoints: 25–26 December 2026 (UTC). Exact frozen source snapshot: `5d4b23dea4b188169d942820a78c306b69c1e422` of Jason1649/Math. The following files are verbatim research manuscripts, not a new edition of the published main paper and not a claim of complete independent verification or Lean formalization.

## Reading guide

- [One power for both sides of a Hankel pairing](common-power.pdf) ([TeX](common-power.tex)): the stated sharp leading cost of punctual rectangular rank-n Hankel pairings with fixed input count a, output count b, and r ≥ 3 commuting variables is `(a^(1/(r−1)) + b^(1/(r−1)))^(r−1) n`. Uses a common power to compare the left and right witnesses. Includes bounded and growing type/socle regimes, Hall mass, punctual Quot, and arbitrary support. Check exact uniformity and growth conditions in Theorems 1.1–1.2 and later sections.
- [What a generic line sees of a large Quot family](free-ranks.pdf) ([TeX](free-ranks.tex)): minimum total length given generic Smith exponents, equality classification, sharp finite-depth free subquotient and quotient estimates, and proposed growing-rank stability under the stated asymptotics. Embeddings in a truncation and free quotients of the original module are different.
- [A positive second term at every length in three variables](layers.pdf) ([TeX](layers.tex)): two-layer Grassmannian construction with a positive correction to leading quarter-coefficient lower asymptotics uniformly over finite fields. Its correction coefficient is a lower bound, not a proved optimum.
- [A saving from every semisimple layer of a kernel](kernel-flags.pdf) ([TeX](kernel-flags.tex)): marked kernel flags in both descent orders, layer-by-layer savings and small-field fibre controls.
- [Cutting a finite module along two planes](planes.pdf) ([TeX](planes.tex)): submodule bounds with plane filtrations, repeated rational curve contacts and stable flags, plus successive sections and tail controls. This is not an unrestricted fixed-field counting theorem.

The principal unresolved fixed-field target is the quarter coefficient for **all** punctual counts, fixed r ≥ 3, fixed q, growing length per generator. The cited restricted counts and leading geometric dimensions do not by themselves settle it. Keep the tangent-space maximum in the main paper distinct from Hilbert and Quot family dimensions. The older source companions in [proof-inputs/](proof-inputs/) are supplied to trace the cited estimates rather than presented as freshly verified results (including geometric dimension inputs). The bibliographies retain their original filenames and citations. Published main paper and its Lean ledger are unchanged.

## Original recorded research checkpoints
- [common-power.pdf](common-power.pdf) ([TeX](common-power.tex)): 2026-12-25T23:53:19Z UTC source commit `cfd7fc965300e9b6e0774371392c01ed07196ed7`.
- [free-ranks.pdf](free-ranks.pdf) ([TeX](free-ranks.tex)): 2026-12-26T00:03:48Z UTC source commit `5c1828b1f2839eb60e868fe809f995e09ce7b0ef`.
- [layers.pdf](layers.pdf) ([TeX](layers.tex)): 2026-12-26T00:11:56Z UTC source commit `a66027c18f7d8944649d59b4c7f5619fc4bb1288`.
- [planes.pdf](planes.pdf) ([TeX](planes.tex)): 2026-12-26T00:34:57Z UTC source commit `e7cccbc5084fe234bc1bc7f474eb34f4f55593ce`.
- [kernel-flags.pdf](kernel-flags.pdf) ([TeX](kernel-flags.tex)): 2026-12-26T00:30:40Z UTC source commit `78572f342ff2a317b10128191197d50f747a08f8`.

## Verification

Source SHA and bytewise SHA-256 for the archived files: [SOURCE-PINS.tsv](SOURCE-PINS.tsv). The PDF and TeX are exact originals; no fresh LaTeX rebuild was undertaken. The accompanying four original standard-library Python scripts passed a fresh run, with outputs in [REPLAY.txt](REPLAY.txt). They check exact finite examples; they do not independently establish the general analytic/algebraic proofs. No fresh Lean audit. From this draft directory, run:

```sh
python3 -B checks/common_power.py
python3 -B checks/free_ranks.py
python3 -B checks/layers.py
python3 -B checks/kernel_flags.py
```

The literature dossier referenced by `layers.tex` is an editorial comparison, not included; its named outside preprint is cited directly in the manuscript. All new work remains subject to independent specialist review.

