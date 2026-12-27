# The quarter coefficient for finite schemes — independent geometric audit

Jason Gray and Nick Etz · 27 December 2026 · Research draft  
Proof reconstruction and adversarial review assisted by OpenAI Codex.

[Read the twelve-page audit (PDF)](quarter-audit.pdf) · [LaTeX source](quarter-audit.tex) · [Checksums](SHA256SUMS)

The audit reconstructs the sharp leading geometric dimension theorem for punctual and full Hilbert and Quot schemes of points on smooth varieties in every fixed dimension r ≥ 3 as n/e → ∞. In rank e the leading term is r² e^(2/r) n^(2−2/r)/(4(r!)^(2/r)); in rank one the largest families are already punctual. The near-extremal statement forces one support carrying almost all the length, and a large free truncated subquotient, with full fat-point containment in bounded rank. The written audit concludes both stated theorems survive review. It does not audit the arithmetic counting transfer, the full tangent maximum, or provide Lean certification. In growing rank the full quotient containment is not asserted. Literature search identifies no matching sharp upper coefficient, but the complete 1978 Briançon–Iarrobino text was unavailable; priority is not yet settled.

The original geometry theorem was committed 13 December 2026 at 14:51:52 UTC, `9972d7c1e1`, and the rank/rigidity extension at 15:00:11 UTC, `d4c75a3305`. The [first public proof-input collection](../local-algebra-counting-2026-12-26/proof-inputs/families.tex) dates to 26 December 00:48:11 UTC (commit `b8681ccb734ab935c53c33856f50a11cb4a73ca8`). This new audit is separate from the [fixed-field counting audit](../threefold-cap-and-determinants-2026-12-26/fixed-field-audit.tex).

Existing proof inputs: [families](../local-algebra-counting-2026-12-26/proof-inputs/families.tex), [branches](../local-algebra-counting-2026-12-26/proof-inputs/branches.tex), [Borel limits](../local-algebra-counting-2026-12-26/proof-inputs/borel-limit.tex), [rigidity](../local-algebra-counting-2026-12-26/proof-inputs/rigidity.tex), and [free ranks](../local-algebra-counting-2026-12-26/free-ranks.tex). Their mathematical text matches the audited private editions (free ranks and fixed-field audit have the previously documented credit-only overlays). No previously published proof input has been changed.

Publication source: exact Math online main commit `0df43e972df44840e693e969cbea117539b9b22b`, 27 December 09:03:15 UTC. Mathematical proof reconstruction completed at `f1ed443341c9129f8ebf7786968430d5c894beac`. Source blobs: TeX `f12cfa223137033492bf216c529ec7e37baf9720`; PDF `22a5377da9f95b12440aeafee011dc9c5be109f2`. Both visible authors and PDF metadata verified; exact original PDF and TeX unchanged. This export does not itself rerun the entire proof or claim human specialist peer review.
