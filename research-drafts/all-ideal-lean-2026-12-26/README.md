# Briançon–Iarrobino Theorem A: all-ideal Lean proof draft (26 December 2026)

This source continuation contains the proposed complete ideal-coordinate Lean proof of Part I, Theorem A, rather than the earlier framework interface that assumed the classical mathematical bridges. The endpoint is [`HilbertMax.theorem_A`](Lean/HilbertMax/BrianconIarrobino.lean), for all ideals in `MvPolynomial (Fin r) K`, over an algebraically closed field of arbitrary characteristic, with `r ≥ 3` and `k ≥ 1`.

For length n = choose(k+r−1,r), it asserts the largest tangent dimension t = choose(k+r−2,r−1) × choose(k+r−1,r−1), equality precisely for kth powers of point ideals, attainment at each point, and strictly smaller tangent dimension per unit length at every positive smaller colength. The tangent dimension in the statement is the dimension of Hom_R(I,R/I), not a supplied upper-bound hypothesis.

The source closure comprises 23 HilbertMax files, 17 HilbertProfile files, Probes.Initial and the exact previously published BrianconProfile, plus the pinned Lean/Mathlib configuration. The source census identifies the endpoint as complete; this upload verifies source Git identities and import closure, but **does not yet certify a fresh independent Lean build or kernel replay**. No `sorry`, `admit` or custom `axiom` keyword appeared in the 40 newly supplied HilbertMax/HilbertProfile files in the textual scan. This is not a replacement for kernel checking. It does not change the status of Theorems B–D or Corollary E.

Source: Eidetic Arithmetic working repository commit `b84906e2e9bbffa85b534337a1bd4f7f9df537b2` (2026-12-26 22:27 UTC). [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) records exact Git identities and original paths.

## Reproduction

Use Lean 4.36.0 (Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). With Elan, Git, Python 3 and the package cache available:

```sh
cd Lean
lake exe cache get
lake env python3 replay_endpoint.py
```

The supplied stand-alone helper traverses local imports, compiles with `-E hasSorry`, invokes Lean's kernel checker on each module and prints/validates the named endpoint's axioms. The source configuration is preserved verbatim; the helper is publication infrastructure. The previously released Lean library and paper remain untouched. This is an explicitly labeled source release pending independent replay.
