# Updated concrete Lean core — 2 January 2027

**Jason Gray and Nick Etz** (manuscript and historical paper credits retained). This dated research-draft package republishes the current recorded mathematical core and its original audit, without replacing the historical root paper or Lean interface. The older root library remains available and should be read with its existing status note.

- [Paper](papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.pdf) · [LaTeX](papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex) · [Updated proof-scope notes](papers/briancon-iarrobino-hall-mass-and-hankel-moments/PROOF-AUDIT.md) · [Lean source](Lean/) · [Axiom report](Lean/AXIOM-AUDIT.txt)
- **Current audit:** 77 explicitly queried declarations, all present exactly once in the recorded report and using only standard Lean axioms or none. The older root reports 67. In the updated source the principal bundles are concrete statements instead of opaque framework fields; explicit mathematical hypotheses and written geometric bridges remain, so this is **not a full formalization of all headline theorems**. No fresh Lean replay or independent mathematical review was performed by the publication sync.

## Reproduce

From this directory run `bash scripts/verify.sh --checks-only` to verify the manifest, or `bash scripts/verify.sh` for the pinned Lean build and axiom replay. The dependency pin, verification scripts and source are unchanged.

## Exact source provenance

Copied from authors' Math staging package `staging/briancon-iarrobino-hall-mass-and-hankel-moments` at revision `3734e4182357d9d09c98014022dae4b89d7f648d`; the PDF, TeX, Lean sources, toolchain, manifest, license and verification scripts are exact source copies. This README and the prefatory scope clarification in the proof audit were written for the public checkpoint. The complete published source manifest below covers this checkpoint.

| Source path | Git blob SHA |
| --- | --- |
| `.gitattributes` | `5820331b5bb40e394f2a83f8e1fe22217e4dd430` |
| `.gitignore` | `46be4e53dbc10bd431db3e481b814c295788ad67` |
| `CITATION.cff` | `cd55fe04215addc4d642f83828dc64f0aefb5e20` |
| `LICENSE` | `9f55dd6bd7de72b29834b0eaa8905ac492c25268` |
| `Lean/AXIOM-AUDIT.txt` | `810eda4e2b4a4d74a9632d7c69e7be641aed3f3d` |
| `Lean/Audit.lean` | `c998a36e02339e3efcce728b6a86557d65155785` |
| `Lean/BrianconIarrobinoHallMassHankel.lean` | `c26073c68e6c4d53312d26166ea8cfb6209a1534` |
| `Lean/BrianconIarrobinoHallMassHankel/BrianconProfile.lean` | `fb6b4cb8a7162a87b01e44e17ebdcc74c0be97ef` |
| `Lean/BrianconIarrobinoHallMassHankel/DeepBridges.lean` | `51b2588e1ab1d21d4d9a053555a0bce9384ffc24` |
| `Lean/BrianconIarrobinoHallMassHankel/HallMassAndSubmodules.lean` | `06bfa4f89d1f76fcb5ba3924ef4ef31159b83553` |
| `Lean/BrianconIarrobinoHallMassHankel/HankelMoments.lean` | `05fb42032a1b55a05145c48fc665903f75956267` |
| `Lean/BrianconIarrobinoHallMassHankel/Paper.lean` | `a209eea107d555870b8d44087da2601d0cf5d106` |
| `Lean/lake-manifest.json` | `70de14b01cdfa381ad1b9a830ee85b6d360580bd` |
| `Lean/lakefile.toml` | `1d817d113c0dde88fcf70c5fb949f645f600e3ef` |
| `Lean/lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.pdf` | `2641c6ebaf646e2b1badb7741f1cee406084b2b8` |
| `papers/briancon-iarrobino-hall-mass-and-hankel-moments/Briancon-Iarrobino-Conjecture-Hall-Mass-and-Hankel-Moments.tex` | `d2a3815658d533fdfc1aa78f0f3eb214f65e90d7` |
| `scripts/check_axioms.py` | `1dc0dc276ad5b905ca94a698c6ec386dc45945eb` |
| `scripts/verify.sh` | `c2381f01f04ebb341676de853468634d567944b2` |
