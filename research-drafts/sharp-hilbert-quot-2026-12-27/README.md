# The asymptotic dimension of Hilbert and Quot schemes of points — research draft (28 December 2026 UTC)

**Jason Gray and Nick Etz.** Draft; specialist mathematical review and exhaustive priority review remain outstanding.

- [Standalone manuscript](Hilbert-Quot.pdf) · [TeX](Hilbert-Quot.tex)
- [Current Lean scope guide](hilbert-lean/README.md) · [40-module partial proof reproduction](#reproduction) · [Original Std audit (49 queries)](hilbert-lean/verify.log) · [Mathlib geometry report (11 queries)](hilbert-lean/geometry-report.txt)

This is a continuation of the previous 27 December checkpoint ([pinned edition](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e043ecdf5d58bf9f27ac37dd3897e8f8104f3ba7/research-drafts/sharp-hilbert-quot-2026-12-27)). The standalone manuscript and PDF remain byte-identical. The new Lean checkpoint includes:

- `KrullChart.chain_iff`: correspondence between irreducible closed-set chains and prime-ideal chains in a finitely generated polynomial coordinate ring over an algebraically closed field, also for nonradical equation ideals.
- `WordFiltration.generate` and `WordFiltration.cutoff`: dimension-length bounds on generation and eventual annihilation.
- `ChartRing.quotient_iff`: chain dimension of normalized polynomial-module quotient relations agrees with the Krull dimension inequalities of the explicit affine coordinate rings.
- `Atlas.uniform_lower`: sharp asymptotic lower estimate (cutoff before field quantification) for both punctual and unrestricted normalized chart collections over every infinite field. `Atlas.iff_chains` compares these chart dimensions with the matrix-chain problem over algebraically closed fields.

**Proof scope.** The source reports 35 earlier Std module checks and 49 named axiom queries, plus five Mathlib geometry modules and 11 additional named axiom queries. All report only the standard logical axioms or no axioms. This export verifies exact source identity and import closure; no fresh Lean execution occurred. `Atlas.dimension` is a supremum of explicit chart-ring Krull dimensions, not yet the scheme's dimension as represented by the whole Quot functor. **The leading upper estimate, chart coverage/gluing and smooth-variety reduction, general geometric rigidity, support incidence and actual mesh/certificate construction remain open in Lean.** The sharp lower bound and coordinate-ring comparison do not replace these steps.

## Reproduction

Use Lean 4.36.0 with matching `leanchecker`. In a standalone clone, at this repository's root:

```sh
bash research-drafts/sharp-hilbert-quot-2026-12-27/hilbert-lean/replay-public-geometry.sh --cache
```

The wrapper uses the existing public `Lean/` Lake workspace and the pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, downloads only required cache modules when `--cache` is passed, and runs the exact historical geometry script with its workspace override. Without `--cache`, reuse the existing populated public cache. A separate matching workspace may be supplied via `HILBERT_MATHLIB`. The wrapper is an export adaptation, not part of the historical source or recorded Lean run.

## Provenance

The additional original files and updated formal-coverage guide are pinned to Math `f2ea812517f4cf360d3017404fc20cb971e06da1` (28 December 2026, 00:41:26 UTC). Previously exported files were compared with the same pin; their source identities are unchanged except the formal-coverage guide. Earlier source checkpoint: `4c989cf17f095dfa4f5caf850b7fc9fbb03e8486` (27 December, 12:42:18 UTC). The exact manuscript and PDF retain that earlier pin. The historical verification transcripts and original replay scripts are included unchanged.

| Original path | Git blob SHA |
| --- | --- |
| `research/local-algebras/Hilbert-Quot.pdf` | `77bf7115da8fb1dcb65682a38124d1026ae1c2b8` |
| `research/local-algebras/Hilbert-Quot.tex` | `48e365611325ae4aba39b617757ff9f4a65adbd7` |
| `research/local-algebras/hilbert-lean/Aggregate.lean` | `5b944bb3f12022a604ca2b691765ba97d0213fd5` |
| `research/local-algebras/hilbert-lean/Assignment.lean` | `cc67444b0357b346fb8fc1f7d51ef73eed6e2aae` |
| `research/local-algebras/hilbert-lean/Audit.lean` | `168a31d3bdac41553f8f57b7b4549cbb47c10ed9` |
| `research/local-algebras/hilbert-lean/Band.lean` | `f43802bc534e07d972b0bcb5e2b05589733731a2` |
| `research/local-algebras/hilbert-lean/Chart.lean` | `6009017c8948821e50a5d1d0cac03146aa0ea5e5` |
| `research/local-algebras/hilbert-lean/ChartDimension.lean` | `4c47a790b8f18c3c2850eacc9f1ee5415e3fa8f9` |
| `research/local-algebras/hilbert-lean/Commuting.lean` | `8046834a2e3b9c8ff4a0503b6a75007b44d77864` |
| `research/local-algebras/hilbert-lean/Congruence.lean` | `b7b6655cd4af4a73e49cbfce63ca6a1ac241c6b9` |
| `research/local-algebras/hilbert-lean/Degeneration.lean` | `141b895f0e3bbced698adae78cc00f12c32983b3` |
| `research/local-algebras/hilbert-lean/Dimension.lean` | `c6455e200471dba2b461e90e14168f3700b2913c` |
| `research/local-algebras/hilbert-lean/Dual.lean` | `fed6505df087ad8463e53668bc489d7d4e0794be` |
| `research/local-algebras/hilbert-lean/Flags.lean` | `e8ff610af13fb0ef2074fd95dcfe1c16215806aa` |
| `research/local-algebras/hilbert-lean/Frames.lean` | `ee81c025de6d8e21bbb572d45c5864d3e4968df9` |
| `research/local-algebras/hilbert-lean/GeometricLower.lean` | `bf9c1805232a17271d8917fcb8ca17b65dd29eb0` |
| `research/local-algebras/hilbert-lean/Growth.lean` | `0dc018e8bdc79d7ef83e6652b3e7213a317960a6` |
| `research/local-algebras/hilbert-lean/Jets.lean` | `d3c3e90c5b9fb7e5d5e60f8845d4370f4f7d9a72` |
| `research/local-algebras/hilbert-lean/Limits.lean` | `318460abd099e0eb24067419337757092c5e4a24` |
| `research/local-algebras/hilbert-lean/Line.lean` | `5a6dd4c01c9079d7577f0a42acc36682821cdf49` |
| `research/local-algebras/hilbert-lean/LocalCharge.lean` | `92911891b7e8ca4983af558b0c6acf1a3ecd5c8b` |
| `research/local-algebras/hilbert-lean/Lower.lean` | `c69c296bbc4e2b4c24b5641e3ef57b1921b67947` |
| `research/local-algebras/hilbert-lean/MatrixChart.lean` | `18ce3e6c8f247aac7124c916933faef1b75253fc` |
| `research/local-algebras/hilbert-lean/Monomial.lean` | `58ba7fd95c863540f4f5cef1424881371bdbeb1a` |
| `research/local-algebras/hilbert-lean/PolynomialMap.lean` | `ba3f795b958defcc5880502a640986a1a730c5c5` |
| `research/local-algebras/hilbert-lean/Prices.lean` | `ff64dc2e6ef4d67a26e82a008cab490722cc2755` |
| `research/local-algebras/hilbert-lean/QuotientChart.lean` | `073271c2d0d85466df7eba70f62d1d166518c95c` |
| `research/local-algebras/hilbert-lean/QuotientDimension.lean` | `ad1dd41befcdbdad1246e9ad1ab63536f1c90a3c` |
| `research/local-algebras/hilbert-lean/README.md` | `aac7c1c72c80dc49075962cc66f293f9a3e36ec7` |
| `research/local-algebras/hilbert-lean/Relations.lean` | `811345d5c4013f3e894ea9a99f19d7f241626389` |
| `research/local-algebras/hilbert-lean/Rigidity.lean` | `8442488891b989c4fa2752d2d42925f4a32300fc` |
| `research/local-algebras/hilbert-lean/Sandwich.lean` | `cf1d8fcef1c1311a7e8b6473f35d139f54e1502a` |
| `research/local-algebras/hilbert-lean/Simplex.lean` | `c03428e650b3c2ba5a8d41ff840fc4fea9bbfabf` |
| `research/local-algebras/hilbert-lean/Squeeze.lean` | `d68f51c7c38259e2da227d89cab6cbd6b47403d3` |
| `research/local-algebras/hilbert-lean/Stability.lean` | `b82d9ce9d78d6d877e9e0aa6f263d4893b8c2c94` |
| `research/local-algebras/hilbert-lean/Standard.lean` | `6eb5f52b87c47eadbc1d678e5bc90dea2355aa5b` |
| `research/local-algebras/hilbert-lean/Support.lean` | `8a02897080d99446ff63f9300337f961a5c12346` |
| `research/local-algebras/hilbert-lean/Transfer.lean` | `a04a81ce70bd0783ad945a9b5e298e375dafa192` |
| `research/local-algebras/hilbert-lean/lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `research/local-algebras/hilbert-lean/verify.log` | `0c834f512ef78f3a32fec32a98aaff8658573b15` |
| `research/local-algebras/hilbert-lean/verify.sh` | `d91df4b491c985c8b056782fdd9fc4ef006d47f9` |
| `research/local-algebras/hilbert-lean/Atlas.lean` | `877227c01069967fb4afed2ddaaf4e456045ed2a` |
| `research/local-algebras/hilbert-lean/ChartRing.lean` | `101c29055a513582421175ecf4de6c9440296e4b` |
| `research/local-algebras/hilbert-lean/GeometryAudit.lean` | `9c59f3382b39ffd13942c638598598f58b6c106d` |
| `research/local-algebras/hilbert-lean/KrullChart.lean` | `992158417340f38c6f2f944e0c7d0361f92444a0` |
| `research/local-algebras/hilbert-lean/WordFiltration.lean` | `32f916fe1198b4d2a38a992c67a98a09d4284474` |
| `research/local-algebras/hilbert-lean/geometry-report.txt` | `06e1c676b832bd3d5bcd2f1e34c487672c6454ac` |
| `research/local-algebras/hilbert-lean/verify-geometry.sh` | `3c383b2ed7d3c2b6a89b28ce1ec33d15d48668b5` |
