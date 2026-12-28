# The asymptotic dimension of Hilbert and Quot schemes of points — research draft (28 December 2026 UTC)

**Jason Gray and Nick Etz.** Research draft; independent specialist verification and exhaustive priority review remain outstanding. OpenAI Codex assisted with reconstruction, review, source comparison, formal proofs and typesetting (see the source verification notes).

- [Revised standalone paper](Hilbert-Quot.pdf) · [TeX](Hilbert-Quot.tex) · [Paper verification and literature notes](hilbert-lean/VERIFICATION.md)
- [Current Lean scope guide](hilbert-lean/README.md) · [Original Std audit](hilbert-lean/verify.log) · [Geometry audit and module order](hilbert-lean/geometry-report.txt)

This is a new edition of the previous 28 December 00:45 UTC public checkpoint ([pinned earlier edition](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/53fc0b10222aa58a367841fb515315a914585773/research-drafts/sharp-hilbert-quot-2026-12-27)). The revised PDF and TeX are preserved exactly from the pinned source; both title and PDF metadata name both authors.

## Formal verification progress

- The normalized quotient charts now represent polynomial submodules with a specified free monomial quotient basis over arbitrary commutative base algebras. The work proves arbitrary base change, the monomial chart coverage over every extension field, determinant overlap conditions, open gluing and the exact chart dimension formula for the constructed Mathlib schemes on affine space. The rank-one field-valued points are identified with ideals of the given colength.
- `QuotScheme.all_fields_lower` and `HilbertScheme.all_fields_lower` prove the sharp uniform lower estimate for these actual glued schemes over every base field, including finite fields, for both the unrestricted scheme and closed power-truncated punctual model.
- `QuotScheme.moving` and `HilbertScheme.moving` reduce unrestricted dimension to punctual dimension plus rn. The normalized tuple rank comparison and invariant-subspace specialization preserve the parameter count. `QuotScheme.box_iff` gives the exact punctual stable-box dimension test and `QuotScheme.via_band` reduces the desired upper estimate to all invariant subspaces of a cut monomial band over extensions. The Borel choice retains all jet ranks, and a uniform finite grid cost is proved negligible.
- `Join.one_split`, `Join.index_bound` and `LinearIndex.quotient` provide the finite flagged graph comparison and two-action commutant reduction under their stated hypotheses, including a simultaneous lift in the one-split statement.

**Proof scope.** The source includes 35 earlier Std modules and 74 geometry modules in dependency order; the two reports together list 136 named axiom queries (49 Std and 87 geometry), only the standard logical axioms or no axioms. The geometry script uses cached per-module replay stamps; the transcript lists the dependency closure and audited declaration output, not a fresh clean replay of all 109 modules. This export verifies exact source byte identity, import closure and checksums; **no fresh Lean build or independent complete proof audit** occurred here. `QuotScheme.via_band` is conditional on the band estimate. The sharp invariant-subspace upper bound, simultaneous flagged lifts/intertwiner estimates, interpolation/mesh and equality argument, general geometric rigidity and smooth-variety reduction remain open in Lean. The truncation model agrees on punctual geometric points; no identification of its nilpotent structure with the punctual locus is asserted.

## Reproduction

Use Lean 4.36.0 with matching `leanchecker`. In a standalone clone at repository root:

```sh
bash research-drafts/sharp-hilbert-quot-2026-12-27/hilbert-lean/replay-public-geometry.sh --cache
bash research-drafts/sharp-hilbert-quot-2026-12-27/hilbert-lean/check-paper.sh
```

The first command uses the existing public `Lean/` workspace and pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It obtains the required Mathlib modules from the exact historical module-order script if `--cache` is supplied; otherwise reuse a populated public cache. A matching alternate workspace can be supplied via `HILBERT_MATHLIB`. The separate paper check rebuilds with latexmk/pdfLaTeX and Poppler, compares the resulting PDF bytes or extracted text, and checks author/title metadata, date, log and references. The portable wrapper is an export adaptation; exact source scripts and recorded reports are retained unchanged.

## Provenance

All 120 originals below were obtained from Math revision `60400a70c04b884dabd0b4114d6925f041e2684a` (28 December 2026, 02:42:11 UTC). Source blob identity is the provenance criterion. All previous files were compared to the source pin; 79 originals are changed or added and 41 are unchanged. The previous complete public version remains available at `53fc0b10222aa58a367841fb515315a914585773`.

| Original path | Git blob SHA |
| --- | --- |
| `research/local-algebras/hilbert-lean/AffineRank.lean` | `8856fc70de39f475996e142c821ac919a5cb0c08` |
| `research/local-algebras/hilbert-lean/AffineTest.lean` | `93ef1c8bea41815d57153f2a554ebd99188751e3` |
| `research/local-algebras/hilbert-lean/Aggregate.lean` | `5b944bb3f12022a604ca2b691765ba97d0213fd5` |
| `research/local-algebras/hilbert-lean/AllFields.lean` | `be2a8af997ab7ef7c533e75457d17f5317163a50` |
| `research/local-algebras/hilbert-lean/Assignment.lean` | `cc67444b0357b346fb8fc1f7d51ef73eed6e2aae` |
| `research/local-algebras/hilbert-lean/Atlas.lean` | `877227c01069967fb4afed2ddaaf4e456045ed2a` |
| `research/local-algebras/hilbert-lean/Audit.lean` | `168a31d3bdac41553f8f57b7b4549cbb47c10ed9` |
| `research/local-algebras/hilbert-lean/Band.lean` | `f43802bc534e07d972b0bcb5e2b05589733731a2` |
| `research/local-algebras/hilbert-lean/BandCut.lean` | `55f2ae19c6094daaec1e23131d0aa38a9bea30f3` |
| `research/local-algebras/hilbert-lean/BaseChange.lean` | `c6013a96cc8a4f0c340f23488833e1bd120b7098` |
| `research/local-algebras/hilbert-lean/Border.lean` | `3658c17ffbcb26e3abc6333a01e2ceca49575e91` |
| `research/local-algebras/hilbert-lean/BorelBox.lean` | `e2fc39a279132f3e6003f5ad40cb5b96ed5345f7` |
| `research/local-algebras/hilbert-lean/BorelMinor.lean` | `bd233d62ace89ff36580ee59ea0a5ecb275b5010` |
| `research/local-algebras/hilbert-lean/BoxAction.lean` | `3049745e2945172e206ccdd71952196c6bf92491` |
| `research/local-algebras/hilbert-lean/BoxChart.lean` | `73d75217494097698471930f8fdc3610af601ac3` |
| `research/local-algebras/hilbert-lean/BoxGrid.lean` | `4f8aa36e12f3f022b69df570a5b0779d98438588` |
| `research/local-algebras/hilbert-lean/BoxOrder.lean` | `4d3daf26aea6bfcfc19325efcacfd04cbe65fb99` |
| `research/local-algebras/hilbert-lean/BoxPunctual.lean` | `c5265b9baaf3396e74f45f77d6113231300d7f6d` |
| `research/local-algebras/hilbert-lean/BoxSparse.lean` | `a5b87070b99610a6b679bdc2b247eb3d40517645` |
| `research/local-algebras/hilbert-lean/BoxTail.lean` | `f16a28374af237fb5f17cdb9784bc64fd83df170` |
| `research/local-algebras/hilbert-lean/Chart.lean` | `6009017c8948821e50a5d1d0cac03146aa0ea5e5` |
| `research/local-algebras/hilbert-lean/ChartDimension.lean` | `4c47a790b8f18c3c2850eacc9f1ee5415e3fa8f9` |
| `research/local-algebras/hilbert-lean/ChartPoints.lean` | `f9d53d2a4764dcfb82eac02cbb72cd9089aaed67` |
| `research/local-algebras/hilbert-lean/ChartRank.lean` | `9fef0d7dce185483b82636cf0459b95b321449cf` |
| `research/local-algebras/hilbert-lean/ChartRing.lean` | `101c29055a513582421175ecf4de6c9440296e4b` |
| `research/local-algebras/hilbert-lean/check-paper.sh` | `7d28447cd0f4d09258e06c8e8838cc6959463fa2` |
| `research/local-algebras/hilbert-lean/ClosedMinors.lean` | `623284444a23cd88cbfde6fff0bab191403fbf43` |
| `research/local-algebras/hilbert-lean/Commutator.lean` | `6758a0c52c10896612caaa74c98a0e5fa2897de0` |
| `research/local-algebras/hilbert-lean/Commuting.lean` | `8046834a2e3b9c8ff4a0503b6a75007b44d77864` |
| `research/local-algebras/hilbert-lean/Companion.lean` | `297ae2eb0cc9c7038c32228d339d5f9141240cf4` |
| `research/local-algebras/hilbert-lean/Cone.lean` | `e37a7939c0f211537b3b2b0b19d238a056f880e6` |
| `research/local-algebras/hilbert-lean/Congruence.lean` | `b7b6655cd4af4a73e49cbfce63ca6a1ac241c6b9` |
| `research/local-algebras/hilbert-lean/CoordinateChart.lean` | `9b32fc9ae070ff6dc2cfa50bf94006f922310918` |
| `research/local-algebras/hilbert-lean/Coordinates.lean` | `609ab01e6369e57c9aef5f019e49b7d28e56c46e` |
| `research/local-algebras/hilbert-lean/Coverage.lean` | `965e4d30e75c5ffce4f70fad91dc37d6be45d146` |
| `research/local-algebras/hilbert-lean/Degeneration.lean` | `141b895f0e3bbced698adae78cc00f12c32983b3` |
| `research/local-algebras/hilbert-lean/Descent.lean` | `c0c6f4d647660bcdb0747f381eb298a5c9e4d797` |
| `research/local-algebras/hilbert-lean/Dimension.lean` | `c6455e200471dba2b461e90e14168f3700b2913c` |
| `research/local-algebras/hilbert-lean/Dual.lean` | `fed6505df087ad8463e53668bc489d7d4e0794be` |
| `research/local-algebras/hilbert-lean/Echelon.lean` | `56dec1fd9884fa962eb5743f18e62eda5a9821b0` |
| `research/local-algebras/hilbert-lean/FieldQuotients.lean` | `bdff80d6a6cd84edfdd215cccf31ba2d728e2638` |
| `research/local-algebras/hilbert-lean/FilteredPoint.lean` | `e479ae0809c6405892602d3270dec943058cf810` |
| `research/local-algebras/hilbert-lean/FlagCost.lean` | `6d44087ff9572a00f71702b5eae6e1de80e13a68` |
| `research/local-algebras/hilbert-lean/FlagIndex.lean` | `00e1677d10dcbd281d24341cbc8264c32f2b1377` |
| `research/local-algebras/hilbert-lean/Flags.lean` | `e8ff610af13fb0ef2074fd95dcfe1c16215806aa` |
| `research/local-algebras/hilbert-lean/Frames.lean` | `ee81c025de6d8e21bbb572d45c5864d3e4968df9` |
| `research/local-algebras/hilbert-lean/Fresh.lean` | `26bae735479b8ca9699598617a4df1ee361511bc` |
| `research/local-algebras/hilbert-lean/GeometricLower.lean` | `bf9c1805232a17271d8917fcb8ca17b65dd29eb0` |
| `research/local-algebras/hilbert-lean/geometry-report.txt` | `56e4780fb88a589cec684c358f7335bd245a069c` |
| `research/local-algebras/hilbert-lean/GeometryAudit.lean` | `55e45b32085a848b032c7830c4229e9e2b9cd7ed` |
| `research/local-algebras/hilbert-lean/GlueAtlas.lean` | `c5b02953cc6a1f5f717e8a6f0e5fce01364cdfe1` |
| `research/local-algebras/hilbert-lean/GraphData.lean` | `d61e23fe22ff128a34088fe2fe05dca07db77169` |
| `research/local-algebras/hilbert-lean/GridCost.lean` | `17d67a20faae9dcaa134f7c8771a7a699508648c` |
| `research/local-algebras/hilbert-lean/Growth.lean` | `0dc018e8bdc79d7ef83e6652b3e7213a317960a6` |
| `research/local-algebras/hilbert-lean/HilbertScheme.lean` | `12fe1a486d2d4f325f3938cb79931fee34f4ed29` |
| `research/local-algebras/hilbert-lean/InfiniteBox.lean` | `6ae7c942a2f4b0d03b71419a101028f659a430f4` |
| `research/local-algebras/hilbert-lean/InvariantBound.lean` | `e6d24d50169821162aa880d0f1cda1705bd89a61` |
| `research/local-algebras/hilbert-lean/Jets.lean` | `d3c3e90c5b9fb7e5d5e60f8845d4370f4f7d9a72` |
| `research/local-algebras/hilbert-lean/Join.lean` | `0fd522917a623c68b065e527583235c4ee10feef` |
| `research/local-algebras/hilbert-lean/KrullChart.lean` | `992158417340f38c6f2f944e0c7d0361f92444a0` |
| `research/local-algebras/hilbert-lean/lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `research/local-algebras/hilbert-lean/Limits.lean` | `318460abd099e0eb24067419337757092c5e4a24` |
| `research/local-algebras/hilbert-lean/Line.lean` | `5a6dd4c01c9079d7577f0a42acc36682821cdf49` |
| `research/local-algebras/hilbert-lean/LinearIndex.lean` | `100d3cfe6ec32b6891c110297ca46ed76a4e1057` |
| `research/local-algebras/hilbert-lean/LocalCharge.lean` | `92911891b7e8ca4983af558b0c6acf1a3ecd5c8b` |
| `research/local-algebras/hilbert-lean/Lower.lean` | `c69c296bbc4e2b4c24b5641e3ef57b1921b67947` |
| `research/local-algebras/hilbert-lean/MatrixChart.lean` | `18ce3e6c8f247aac7124c916933faef1b75253fc` |
| `research/local-algebras/hilbert-lean/module-order.py` | `304369d5dea6602451e81db232c98954830cb84e` |
| `research/local-algebras/hilbert-lean/Monomial.lean` | `58ba7fd95c863540f4f5cef1424881371bdbeb1a` |
| `research/local-algebras/hilbert-lean/MovingSupport.lean` | `ba298ed68162438b4588c24cdc1be0c1038f9bf1` |
| `research/local-algebras/hilbert-lean/NilBox.lean` | `480058483daa7593f715edbac4b9e39624c05e2e` |
| `research/local-algebras/hilbert-lean/Normalize.lean` | `9b7e7f7232c386925f55a3e1c5e3a03876157d07` |
| `research/local-algebras/hilbert-lean/Overlap.lean` | `8c2f21d5e70a361d3c798f64d60b2f879f5c33c6` |
| `research/local-algebras/hilbert-lean/ParameterField.lean` | `6c13bbb35eb792b0fee0b81b71feea84a4ab4ac9` |
| `research/local-algebras/hilbert-lean/Parameters.lean` | `2aa6e2aada2d672b6921ce45f6eea5f4235ddcb2` |
| `research/local-algebras/hilbert-lean/Pins.lean` | `96d49f92675cca64f91ffa7beb8cdde3f7c4fcfc` |
| `research/local-algebras/hilbert-lean/PivotJets.lean` | `80a81a5214f52652da1834c23d2a71b6ff4d334e` |
| `research/local-algebras/hilbert-lean/Plucker.lean` | `b1558c529a48da4f74cb5ba4ae444507ee1d90ef` |
| `research/local-algebras/hilbert-lean/PointRank.lean` | `d2e345bd2ef877a237e745caac808dbc39122daa` |
| `research/local-algebras/hilbert-lean/PolyModule.lean` | `72388486348838e0f8bd6e3f3e31064d06cce63f` |
| `research/local-algebras/hilbert-lean/PolynomialMap.lean` | `ba3f795b958defcc5880502a640986a1a730c5c5` |
| `research/local-algebras/hilbert-lean/PowerGrid.lean` | `bee59f0e03a2719b33e6a3dc3603b0f443ce68f0` |
| `research/local-algebras/hilbert-lean/Prices.lean` | `ff64dc2e6ef4d67a26e82a008cab490722cc2755` |
| `research/local-algebras/hilbert-lean/PunctualRead.lean` | `92be0be718e2cd6d662040769f1ed8bc87fe15dc` |
| `research/local-algebras/hilbert-lean/QuotFunctor.lean` | `cb39303e3cdc986c8ea5dc7107fa12ad0430c383` |
| `research/local-algebras/hilbert-lean/QuotientChart.lean` | `073271c2d0d85466df7eba70f62d1d166518c95c` |
| `research/local-algebras/hilbert-lean/QuotientDimension.lean` | `ad1dd41befcdbdad1246e9ad1ab63536f1c90a3c` |
| `research/local-algebras/hilbert-lean/QuotScheme.lean` | `404042b17c7873130b71531080dd6e81b2a933d4` |
| `research/local-algebras/hilbert-lean/ReadDescent.lean` | `6814162031da6db40b7ab9d914ccd10be443842f` |
| `research/local-algebras/hilbert-lean/README.md` | `53181597cf0c8a9f5fd825332bb5f534b1366f7f` |
| `research/local-algebras/hilbert-lean/Records.lean` | `30c04fd608393755c54e7ef22c3430f9fa2811ab` |
| `research/local-algebras/hilbert-lean/Relations.lean` | `811345d5c4013f3e894ea9a99f19d7f241626389` |
| `research/local-algebras/hilbert-lean/Rigidity.lean` | `8442488891b989c4fa2752d2d42925f4a32300fc` |
| `research/local-algebras/hilbert-lean/RingPoints.lean` | `0a3a5427d7b746ca15e5e36c8118bfcee8fa24bf` |
| `research/local-algebras/hilbert-lean/Sandwich.lean` | `cf1d8fcef1c1311a7e8b6473f35d139f54e1502a` |
| `research/local-algebras/hilbert-lean/ScalarEntries.lean` | `fbf7f8a77ed47d9c3ac2b85fa439ad650e3fa549` |
| `research/local-algebras/hilbert-lean/SchemeBand.lean` | `b528d69a5516cb0f400d9677b6739c69309098ff` |
| `research/local-algebras/hilbert-lean/SchemeMaps.lean` | `5b2d5d3b8c9b7dfe0ac3393bbcd558e112d77b4f` |
| `research/local-algebras/hilbert-lean/Shear.lean` | `d94ad580db8fbe7f2220056a784d0719985242e3` |
| `research/local-algebras/hilbert-lean/ShearAction.lean` | `9caa4b52492bcb6559ac7d4198d5adf1154e6ab6` |
| `research/local-algebras/hilbert-lean/ShiftPower.lean` | `6815757d68ddcedf29259ee181a559f0c4415cf5` |
| `research/local-algebras/hilbert-lean/Simplex.lean` | `c03428e650b3c2ba5a8d41ff840fc4fea9bbfabf` |
| `research/local-algebras/hilbert-lean/Sparse.lean` | `dc1416443edea42eec729a37af6a0ed160113bd5` |
| `research/local-algebras/hilbert-lean/SpecialFiber.lean` | `efb708acf236e3bf116c90d020d9f75b3babef17` |
| `research/local-algebras/hilbert-lean/Squeeze.lean` | `d68f51c7c38259e2da227d89cab6cbd6b47403d3` |
| `research/local-algebras/hilbert-lean/Stability.lean` | `b82d9ce9d78d6d877e9e0aa6f263d4893b8c2c94` |
| `research/local-algebras/hilbert-lean/Standard.lean` | `6eb5f52b87c47eadbc1d678e5bc90dea2355aa5b` |
| `research/local-algebras/hilbert-lean/Subquotient.lean` | `932f017f6d72fdd740b43a6707c367769b73715d` |
| `research/local-algebras/hilbert-lean/SubspaceCost.lean` | `f92d323d8c0d7d4b8e396a8879a185af192a5bfe` |
| `research/local-algebras/hilbert-lean/Support.lean` | `8a02897080d99446ff63f9300337f961a5c12346` |
| `research/local-algebras/hilbert-lean/TermOrder.lean` | `3b7a30b6d8afaa6d768139b1ee333ad511b30cce` |
| `research/local-algebras/hilbert-lean/Transfer.lean` | `a04a81ce70bd0783ad945a9b5e298e375dafa192` |
| `research/local-algebras/hilbert-lean/VERIFICATION.md` | `8fd56e4621e872f5919f0d88ae1b14265a67718a` |
| `research/local-algebras/hilbert-lean/verify-geometry.sh` | `39b298301ebac6179b2b37340b05a2394e2fe382` |
| `research/local-algebras/hilbert-lean/verify.log` | `0c834f512ef78f3a32fec32a98aaff8658573b15` |
| `research/local-algebras/hilbert-lean/verify.sh` | `d91df4b491c985c8b056782fdd9fc4ef006d47f9` |
| `research/local-algebras/hilbert-lean/WeightLimit.lean` | `51ecea36a095076cfc0386148096de867a739e8a` |
| `research/local-algebras/hilbert-lean/WordFiltration.lean` | `44fe931fca7839f7cecec0afb61dc01acaa820de` |
| `research/local-algebras/Hilbert-Quot.pdf` | `c9b8a937dad3ef65ae7b75fcd329e65dfbdf3fdf` |
| `research/local-algebras/Hilbert-Quot.tex` | `a7d36780257b8dc4689dcdc62090253e9534a536` |
