# Morphism dimensions, separated maps and joint projections — research drafts (27 December 2026 UTC)

**08:31 UTC continuation:** [Exact three-arrow reductions and local-injection obstruction](CONTINUATION-0831.md). The unrestricted theorem remains open; see the exact residual live-plane estimate.

**06:42 UTC continuation:** [Five further weighted splitting and rank-moment manuscripts](CONTINUATION-0642.md), including their exact finite checker sources and dependency links. The general arbitrary deterministic split remains open.

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/morphism-and-projection-counts-2026-12-27). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

This continuation develops nine new manuscripts in the local-algebra program and includes the updated free-corner proof. The source checkpoint is `efda039a7376c42c8fdf0dda249317fec3a9b50c` (04:42 UTC). Exact PDF/TeX files, original checkers and required local checker imports are listed in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) and [SHA256SUMS](SHA256SUMS). The earlier [affine rank comparisons](../affine-rank-comparisons-2026-12-27/) and [reversible list tests](../reversible-list-tests-2026-12-27/) remain intact.

## New results at this checkpoint (draft claims)

- [Fractional maps](fractional-maps.pdf) · [TeX](fractional-maps.tex): sharp global multiplier for morphism dimensions at every real slope under global strictness of the target, with possible infinity; at slopes 1 < λ < 2 the unit multiplier holds exactly when λ = 1 + 1/b for integer b ≥ 2. Local strictness and the stated gcd test give a rounded bound. This concerns spaces of morphisms, not universal weighted splitting.
- [Separated maps](separated-maps.pdf) · [TeX](separated-maps.tex): in the stated two-sided global slope and one-sided window regime, separated low-rank solutions have logarithmic packing cost at most δ b N + O(N) for any fixed δ > 0, for a sufficiently small cutoff. Long flags are forced on failure; stable examples show bounded-size tests do not suffice.
- [Hom quotients](hom-quotients.pdf) · [TeX](hom-quotients.tex): integer and half-integer slope bound for morphisms, applied to two dual supports for ambient rank probabilities on each translate of specified graph spaces. The balanced triple bound assumes strict growth through the stated corank-dependent window.
- [Joint quiver](joint-quiver.pdf) · [TeX](joint-quiver.tex): linear log loss with bounded scalar-coordinate parameter defects, shared errors, and growth deficit on one side, including bounded-degree rational functions of a single operator with noncommuting errors. [Many pairs](many-pairs.pdf) · [TeX](many-pairs.tex): six-product family shows that a joint scalar-space test can succeed when individual nilpotent-pair projections need arbitrarily many steps.
- [Scalar hull](scalar-hull.pdf) · [TeX](scalar-hull.tex): recover extension-field spans of ground-field kernels, with linear logarithmic loss for triples on bounded-degree plane curves. [Endpoint lists](endpoint-lists.pdf) · [TeX](endpoint-lists.tex) supplies competing lower bounds excluding a range of possible translated-versus-split counterexamples.
- [Middle module](middle-module.pdf) · [TeX](middle-module.tex): projection through nilpotent intertwiners tracks marked kernel incidences via Jordan-length flags; residual cost depends on the scalar-character subspaces of the trace annihilator, uniformly on restrictions and quotients. [Square-zero](square-zero.pdf) · [TeX](square-zero.tex): a cutoff estimate through the sum of operator ranks and a residual-kernel criterion for all weighted budgets. An unrestricted matrix-space example distinguishes these hypotheses from a general split comparison.
- [Revised free-corner](free-corner.pdf) · [TeX](free-corner.tex): adds the distinction between arbitrary brick annihilators and those retaining a bounded shared-product presentation; the older edition is preserved at [its prior public path](../affine-rank-comparisons-2026-12-27/free-corner.pdf).

The six exact prior direct dependencies are reproduced alongside: comparison, dual-ranks, graph-blocks, tuple-test, off-diagonal and near-full. Their original public editions are unchanged.

## Verification and boundaries

The sixteen original finite-check/required helper sources in `checks/` are exact at the source pin. To reproduce the new manuscript checks:

```sh
for f in fractional_maps fractional_windows separated_maps hom_quotients joint_quiver joint_quotients many_pairs scalar_hull middle_module middle_endpoints middle_projections square_zero free_corner; do
    python3 -B checks/$f.py || exit 1
done
sha256sum -c SHA256SUMS
```

Exact Git identity and SHA-256 provenance were verified for every included source. No fresh computational or mathematical proof replay is claimed in this export. These are drafts with specific scope conditions; they are not a proof of unrestricted coupled three-arrow splitting. They do not extend the independent 43-module replay for Briançon–Iarrobino Theorem A nor certify the separate 51-module first-order continuation or Theorems B–E.
