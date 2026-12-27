# Two and three radical arrows — research drafts (26 December 2026 UTC)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/two-and-three-arrows-2026-12-26). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

Three exact original manuscripts extend the [regular-pencil and generator-span collection](../regular-pencils-and-generator-spans-2026-12-26/). These are dated research drafts, not claims of independent full-proof or Lean verification.

## Read in order

1. **[Two arrows with a length cutoff](two-arrows.pdf)** ([TeX](two-arrows.tex)). Theorem 1.1 covers all rectangular pairs of linear maps, singular pencils and arbitrary flags, including unequal source and target dimensions. Let N be the total dimension, t the projected-plane dimension, s the rank cutoff, and c the generic pencil nullity. The lower count-to-dimension estimate is q^(D−20N) when s > t−c; the upper estimate is q^(D+5N). A split costs at most q^(25N) in the cumulative plane comparison, with factor one at or below the split boundary. Corollary 1.2 gives the weighted submodule comparison for all modules over F_q[x,y]/(x,y)^2 and arbitrary submodule filtrations; the linear order of the logarithmic loss is sharp. The final manuscript below improves both submodule constants to q^(25N).
2. **[The third arrow and the ground field](third-arrow.pdf)** ([TeX](third-arrow.tex)). For two arrows the weighted generator/length count and its geometric prediction differ by at most linear order in N (sharp); for three arrows the discrepancy can be quadratic at every fixed field, even with no trivial summand. Theorem 3.1 builds near-optimal ground-field dimension expansion with coefficient approaching (3−sqrt(5))/2 although an invariant half appears over the quadratic extension. Proposition 3.2 counts rare-event witnesses via their extension spans. This changes fields: it does not prove a quadratic loss for splitting over a single field.
3. **[Splitting three arrows over one field](graph-blocks.pdf)** ([TeX](graph-blocks.tex)). Theorem 1.1 compares rational counts for two-step filtrations when either factor has small overlap of the three images (defect O(sqrt(N))), and flags when all but one factor have total squared defect O(N). The sharp independent-image one-step, one-unit-above-minimum factor is q²+q+1. The weighted graph argument transfers uniform cumulative plane-count factors to generator-budget/length cutoffs for any number of arrows; both two-arrow bounds become q^(25N). Large coupled relations on both sides of an arbitrary three-arrow split remain open.

## Proof inputs and verification

- Exact previously published proof inputs: [regular pencils](../regular-pencils-and-generator-spans-2026-12-26/growth-pencils.tex), [generator spans](../regular-pencils-and-generator-spans-2026-12-26/span-loss.tex), and [capped modules](../fixed-field-quarter-2026-12-26/capped.tex). Their Git blob identities were compared to the selected source revision. The papers also cite Iwata–Takamatsu, Reineke, and Jezerník–Reineke.
- The three original checkers and six exact import dependencies are provided in `checks/`. All original checker main routines were freshly replayed from the exact bytes (in-memory module loading; no modifications), exit 0. See [REPLAY.txt](REPLAY.txt), [SOURCE-PINS.tsv](SOURCE-PINS.tsv), and [SHA256SUMS](SHA256SUMS).
- These checks concern finite examples, combinatorial formulas and regression coverage only. No fresh independent full analytical audit, LaTeX rebuild, or Lean certification is asserted. The earlier fixed-field-quarter audit does not verify these later results.

Replay from this directory with Python 3.10 or newer:
```sh
python3 -B checks/two_arrows.py
python3 -B checks/expansion_flags.py
python3 -B checks/graph_blocks.py
sha256sum -c SHA256SUMS
```

First source checkpoints (UTC): `6a76b18e0f0b1b853f91904719d9cbb73b5f5e88` at 08:51:24; `c20d8181f9c2d16601bc553a7dac6ca0deaaf4b9` at 09:12:09; `926c1e3950b2272ab806d42e0214cd8e66a2217f` at 09:28:02. Exact sources selected from `7d33ba0673d4e027c8ffe1d0657c0d049c215332`.
