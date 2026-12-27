# Fixed-field Hilbert and Quot counts, Hall mass and extremal structure

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/fixed-field-quarter-2026-12-26). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

**Research drafts — Jason Gray / local algebras research program.** Public archive release: **26 December 2026 UTC**. Original mathematical work recorded between 00:43:35 and 02:41:03 UTC on that date. All original manuscripts and checkers copied byte-for-byte from the pinned working snapshot `14d4cf83792073c86fa94f1c0b28b3d5bb182447` ([source directory](https://github.com/Jason1649/Math/tree/14d4cf83792073c86fa94f1c0b28b3d5bb182447/research/local-algebras)).

Start with [The sharp count of finite local algebras](fixed-fields.pdf) ([TeX](fixed-fields.tex), Theorem 1.1). Fix ambient dimension $r\ge3$, free-module rank $e$, length $n$, and let $n/e\to\infty$, with $d=(r!n/e)^{1/r}$, $\Lambda=rn/d$. The manuscript claims that the base-$q$ logarithms of the punctual and full affine Quot counts are both asymptotic to $\Lambda^2/4$, uniformly in finite-field order $q$ and rank $e$. In rank one the same coefficient counts abstract local algebras of residue field $\mathbb F_q$ and embedding dimension $r$ (or at most $r$). This extends the earlier geometric and growing-field bounds to the fixed binary field. The proof transfers geometric rigidity using a truncation inside sparse intervals, recovering omitted information from a small socle, followed by a count-to-geometric-dimension estimate. The claimed equality and stability results are further analyzed in separate manuscripts below.

These are **proposed research results**, not claims of completed independent proof review or new Lean-certified theorems. The established scope of the older formalization and historical publication is unchanged. The assertions below refer specifically to the hypotheses and asymptotic regimes in the indicated manuscripts; finite checks alone do not establish their general asymptotic theorems. The [earlier local-algebra collection](../local-algebra-counting-2026-12-26/) is preserved exactly at its earlier proof checkpoint, where the unrestricted quarter for fixed fields was still open.

## Manuscripts and original proof checkpoints

| PDF and TeX | Original proof and revision date (UTC) | Scope |
| --- | --- | --- |
| [The sharp count of finite local algebras](fixed-fields.pdf) · [TeX](fixed-fields.tex) | [2026-12-26 01:35:07 UTC (71c8bb4b8)](https://github.com/Jason1649/Math/commit/71c8bb4b8b52db3b441b3ec7d6cf90969e42f0e1); [2026-12-26 01:45:47 UTC (7b790f948)](https://github.com/Jason1649/Math/commit/7b790f9483edbfe0675cd98907490380730f812b) | The claimed unrestricted sharp leading coefficient 1/4 for every finite field, including F₂, with growing rank, Hall mass and stability. |
| [The socle sizes at the sharp Hilbert exponent](spectrum.pdf) · [TeX](spectrum.tex) | [2026-12-26 01:52:44 UTC (2610eefeb)](https://github.com/Jason1649/Math/commit/2610eefebce19b9d6552ceaabe6948b6aaec0757) | Exact quarter-exponent socle spectrum in three variables [1/4,1/2], in higher dimension only 1/2; threshold for Hall/Hankel output counts. |
| [Large socles and large relation spaces](blocks.pdf) · [TeX](blocks.tex) | [2026-12-26 02:15:35 UTC (4b8b8d04d)](https://github.com/Jason1649/Math/commit/4b8b8d04df3923496f1728b18b59af79ab63aa3d) | Leading upper tails at prescribed socle or relation dimension above half a layer, and separate length-bounded blocks. |
| [Two steps from the boundary](interior.pdf) · [TeX](interior.tex) | [2026-12-26 02:41:03 UTC (14d4cf837)](https://github.com/Jason1649/Math/commit/14d4cf83792073c86fa94f1c0b28b3d5bb182447) | Classification of extremizing intermediate socle fractions in three variables; two orientations via two-step flags. |
| [Betti numbers on the two upper tails](betti.pdf) · [TeX](betti.tex) | [2026-12-26 02:25:22 UTC (9a3c6ab81)](https://github.com/Jason1649/Math/commit/9a3c6ab819e7b89ceb0a049e6f979363473c24c1); [2026-12-26 02:27:23 UTC (6ff45318b)](https://github.com/Jason1649/Math/commit/6ff45318b964089d8ece7989667a21be4de5a777) | Sharp leading bounds and simultaneous maximality of positive Betti numbers; typical tables on upper tails. |
| [The order of a multivariable determinant](contact.pdf) · [TeX](contact.tex) | [2026-12-26 02:06:08 UTC (da669b1f7)](https://github.com/Jason1649/Math/commit/da669b1f7beb22982563bae0dfc66acf7ca81eee); [2026-12-26 02:33:51 UTC (fb52383a9)](https://github.com/Jason1649/Math/commit/fb52383a9fc2e23d0661463dc11c8270f6786362) | Exact determinant contact codimension, finite-field probabilities, and ordinary socle profiles. |
| [A plane determinant with prescribed residue data](plane-determinants.pdf) · [TeX](plane-determinants.tex) | [2026-12-26 02:33:51 UTC (fb52383a9)](https://github.com/Jason1649/Math/commit/fb52383a9fc2e23d0661463dc11c8270f6786362) | Joint characteristic-polynomial/Smith-type estimates over planes and finite-field error. |
| [Counting submodules by geometric dimension](comparison.pdf) · [TeX](comparison.tex) | [2026-12-26 01:23:54 UTC (e2471ce3f)](https://github.com/Jason1649/Math/commit/e2471ce3fad93b2201171a54a44427826e8cbb26) | Count-to-dimension comparison for bounded-dimensional acting algebras and bounded systems of bilinear maps. |
| [Counting submodules with a bound on generators](capped.pdf) · [TeX](capped.tex) | [2026-12-26 01:45:47 UTC (7b790f948)](https://github.com/Jason1649/Math/commit/7b790f9483edbfe0675cd98907490380730f812b) | Uniform generator-capped comparison for commuting tuples and stronger error on the Hilbert scale. |
| [Socle deletion at the arithmetic maximum](pressure.pdf) · [TeX](pressure.tex) | [2026-12-26 00:57:29 UTC (ae8c70922)](https://github.com/Jason1649/Math/commit/ae8c709226af14dcad645b9a289a33cdcc43df2e); [2026-12-26 01:00:06 UTC (0bd241972)](https://github.com/Jason1649/Math/commit/0bd241972832909a877020d2a411dc484cf1d281) | Balance of relations and type; vanishing of leading connecting-map contribution at maximal count. |
| [The arithmetic cost of a monomial band](bands.pdf) · [TeX](bands.tex) | [2026-12-26 00:43:35 UTC (af6bf66c8)](https://github.com/Jason1649/Math/commit/af6bf66c8d9f5e52861cd6d795de9dbc2e85ec96) | Thin Borel staircase count, quarter bound, and rigidity in growing rank. |

## Direct companion inputs

The direct manuscript citations already included in this collection link to the associated PDFs above. The additional direct in-repository citations are provided below; where an earlier exact public edition has the same byte identity, it is linked rather than duplicated. These are the written proof inputs, not independent endorsements of their claims.

- [borel-limit.tex](../local-algebra-counting-2026-12-26/proof-inputs/borel-limit.tex) — already public in the earlier release; exact source blob `83fded9a72339b78495453bdf451393d0ad7c9d6`.
- [briancon.tex](../local-algebra-counting-2026-12-26/proof-inputs/briancon.tex) — already public in the earlier release; exact source blob `4ca34372cc5911613d28c34869f17e0527c8712a`.
- [common-power.tex](../local-algebra-counting-2026-12-26/common-power.tex) — already public in the earlier release; exact source blob `62c81e3a7982ebf2981c40384304e143b9b6ef67`.
- [directional.tex](../local-algebra-counting-2026-12-26/proof-inputs/directional.tex) — already public in the earlier release; exact source blob `9796562dd52a0bf5367d97b8e30f18e119da6f1a`.
- [families.tex](../local-algebra-counting-2026-12-26/proof-inputs/families.tex) — already public in the earlier release; exact source blob `df9f237f4703b30fdb1ea5bf4de8df510d408575`.
- [free-ranks.tex](../local-algebra-counting-2026-12-26/free-ranks.tex) — already public in the earlier release; exact source blob `c0e56cfc4d90f0bb7f2fa34839caa096ac830145`.
- [kernel-flags.tex](../local-algebra-counting-2026-12-26/kernel-flags.tex) — already public in the earlier release; exact source blob `efecf9c456ad30219255d65024028bfa8c042175`.
- [planes.tex](../local-algebra-counting-2026-12-26/planes.tex) — already public in the earlier release; exact source blob `104d221cfbbe84cfee9d7f91fb626b2790b88e92`.
- [profiles.tex](proof-inputs/profiles.tex) — exact new companion source copy, original 13 December 2026 17:52:48 UTC ([source checkpoint b2b7005f6](https://github.com/Jason1649/Math/commit/b2b7005f63108da973f475af5d15402944ebf4bc)).
- [rigidity.tex](../local-algebra-counting-2026-12-26/proof-inputs/rigidity.tex) — already public in the earlier release; exact source blob `1a4bdf104dc457685fb3b44a718114fb5efed177`.
- [sparse.tex](../local-algebra-counting-2026-12-26/proof-inputs/sparse.tex) — already public in the earlier release; exact source blob `5ee124b3edbd95c4ef4c070a14a20408aac1045b`.

## Exact finite verification

The ten primary Python 3 scripts in [checks/](checks/) were replayed from the exact pinned source bytes on 26 December 2026 UTC. All exited successfully. The two original dependency modules `common_power.py` and `kernel_flags.py` are included alongside the ten primary checkers to allow standalone replay. The read-only execution environment loaded the identical original Python source into in-memory modules with the same names; no changes were made to the scripts. [REPLAY.txt](REPLAY.txt) captures the fresh results.

From this directory in a normal checkout:

```sh
for s in pressure comparison fixed_fields spectrum capped contact defects blocks relations interior; do
  python3 -B checks/$s.py || exit 1
done
sha256sum -c SHA256SUMS
```

For example, the fixed-field checker covers 11,632 intervals, 34,896 cuts, 5,470 distinct ordered kernel records and 59,268 finite lower-bound planes. The spectrum checks enumerate 1,645 Smith types and 1,114,112 binary matrices across the two displayed dimensions. The comparison and capped checks exercise bounded matrix substitutions and 157,711 matrix cases respectively. The checks of Betti defects, plane determinants, exact relations and interior orientations are finite algebraic tests. The eleven PDFs and their TeX are exact copies of the source-provided artifacts, not a new typesetting build. No fresh Lean or full analytical proof audit is claimed.

[Source provenance](SOURCE-PINS.tsv) records the exact Git blob for every source file, with its snapshot and release date; [SHA256SUMS](SHA256SUMS) covers this package. No earlier paper or research draft has been replaced.
