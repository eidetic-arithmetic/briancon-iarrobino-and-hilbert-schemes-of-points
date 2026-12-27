# Briançon–Iarrobino Theorem A: all-ideal Lean proof draft (26 December 2026)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic).

This source continuation contains the complete, independently replayed ideal-coordinate Lean proof of Part I, Theorem A, rather than the earlier framework interface that assumed the classical mathematical bridges. The endpoint is [`HilbertMax.theorem_A`](Lean/HilbertMax/BrianconIarrobino.lean), for all ideals in `MvPolynomial (Fin r) K`, over an algebraically closed field of arbitrary characteristic, with `r ≥ 3` and `k ≥ 1`.

For length n = choose(k+r−1,r), it asserts the largest tangent dimension t = choose(k+r−2,r−1) × choose(k+r−1,r−1), equality precisely for kth powers of point ideals, attainment at each point, and strictly smaller tangent dimension per unit length at every positive smaller colength. The tangent dimension in the statement is the dimension of Hom_R(I,R/I), not a supplied upper-bound hypothesis.

The source closure comprises **43 reachable local Lean modules**: 23 HilbertMax, 18 HilbertProfile, Probes.Initial and the exact previously published BrianconProfile (41 new files in the two Hilbert families). The source manifest separately records 46 entries, including three configuration files.

**Independent kernel replay, 27 December 2026.** The Eidetic Arithmetic source-integrity team reports a clean checkout of public commit [`f3b48f9a43d65aa0295bdb27b20c9e11f6e889de`](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/commit/f3b48f9a43d65aa0295bdb27b20c9e11f6e889de), compilation of all 43 reachable local modules under Lean 4.36.0 with `-E hasSorry`, and individual kernel replay of each. The named report for `HilbertMax.theorem_A` contains exactly `propext`, `Classical.choice`, and `Quot.sound`. The shared Mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Source-integrity report: working-repository commit `e1297a53a4b3296c566a28f161f16c78557781fb`, `ops/repo-map-2026-12/public-integrity/hilbert-editions.md#all-ideal-replay`. This release verifies that all 46 source-manifest blob identities remain identical to that independently replayed public commit; the replay itself was performed by the source-integrity team, not repeated during this publication.

The theorem concerns all polynomial ideals of the specified colength and the tangent dimension in ideal coordinates. The identification of `Hom_R(I,R/I)` with the Hilbert-scheme tangent space remains in the paper at this audited endpoint. This replay says nothing about subsequent geometric bridges or the separately assessed Theorems B–D and Corollary E.

Source: Eidetic Arithmetic working repository commit `b84906e2e9bbffa85b534337a1bd4f7f9df537b2` (2026-12-26 22:27 UTC). [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) records exact Git identities and original paths.

## Reproduction

Use Lean 4.36.0 (Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). With Elan, Git, Python 3 and the package cache available:

```sh
cd Lean
lake exe cache get
lake env python3 replay_endpoint.py
```

The supplied stand-alone helper traverses local imports, compiles with `-E hasSorry`, invokes Lean's kernel checker on each module and prints/validates the named endpoint's axioms. The source configuration is preserved verbatim; the helper is publication infrastructure. The previously released Lean library and paper remain untouched. The independent replay of this release is now recorded above; newer source extensions have separate verification scope.
