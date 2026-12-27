# Briançon–Iarrobino in embedded first-order deformations — Lean source continuation (27 December 2026)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic).

This is a **separate source draft** extending the [independently replayed all-ideal Theorem A](../all-ideal-lean-2026-12-26/README.md). It adds the first-order deformation bridge without changing the earlier audited source release. The formal endpoint is [`HilbertMax.theorem_A_deformations`](Lean/HilbertMax/Geometric.lean). It quantifies over every polynomial ideal of the stated colength and measures tangent dimension via the vector space of dual-number ideals that reduce to the given ideal and have quotient free of the prescribed rank. The eight new modules construct the graph of the Hom map, verify freeness, characterize all the embedded lifts, define their intrinsic vector operations and prove the linear equivalence with `Hom_R(I,R/I)`. In particular the theorem includes attainment at every point-power ideal, the full equality characterization, and strict smaller-length ratio.

Source checkpoint: `36426f0cbaee9494e1382649cd82dfae30f4f10d` (27 December 2026, 02:42 UTC), with the eight exact original modules in [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv). The working-repository formalization census at the same checkpoint records `HilbertMax.theorem_A_deformations`, with affine chart representing rings treated separately. The exact baseline is the public [46-entry source manifest](../all-ideal-lean-2026-12-26/SOURCE-BLOBS.tsv), unchanged at the current source checkpoint. This continuation therefore uses 43 old + 8 new reachable local modules. The independent 43-module kernel replay and the standard-axiom report for the **older** endpoint do not certify this later endpoint. All new source blob IDs were verified, and no `sorry`, `admit` or custom `axiom` keyword occurs in the new files. A new 51-module closure replay and a named axiom report for `theorem_A_deformations` remain to be run independently. No statement about B–E is implied.

## Reproduction

Use Lean 4.36.0, Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Elan, Git and Python 3. From this directory, verify the original baseline and this continuation before copying their Lean sources into a disposable common directory:

```sh
(cd ../all-ideal-lean-2026-12-26 && sha256sum -c SHA256SUMS)
sha256sum -c SHA256SUMS
run=$(mktemp -d)
cp -R ../all-ideal-lean-2026-12-26/Lean/. "$run/"
cp -R Lean/. "$run/"
cd "$run"
lake exe cache get
lake env python3 replay_geometric.py
```

The helper is new publication infrastructure, adapted from the earlier endpoint replay driver. It checks the 51 reachable local modules with `-E hasSorry`, runs the kernel checker on each and checks the named endpoint's axioms. The supplied proof modules and configuration are not altered.
