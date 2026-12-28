# The asymptotic dimension of Hilbert and Quot schemes of points — research draft (28 December 2026 UTC)

**Jason Gray and Nick Etz.** Research draft; independent specialist verification and exhaustive priority review remain outstanding. OpenAI Codex assisted with reconstruction, review, source comparison, formal proofs and typesetting (see the source verification notes).

- [Standalone paper (unchanged)](Hilbert-Quot.pdf) · [TeX](Hilbert-Quot.tex) · [Paper verification and literature notes](hilbert-lean/VERIFICATION.md)
- [Current Lean scope guide](hilbert-lean/README.md) · [Std audit](hilbert-lean/verify.log) · [Geometry audit and module order](hilbert-lean/geometry-report.txt)
- [Earlier public edition at 02:46 UTC](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/00a1a7a32476835d00accf6d17620502eb2fc8ae/research-drafts/sharp-hilbert-quot-2026-12-27)

The paper's written theorem remains unchanged. This formalization update greatly extends the intermediate upper-bound and rigidity machinery. Both authors are named on the title and PDF metadata.

## Formal verification progress

- The earlier normalized quotient charts represent polynomial submodules over arbitrary commutative base algebras, with base change, chart coverage, determinant overlaps, open gluing and exact scheme dimension comparisons. The sharp field-uniform lower estimate on actual glued Mathlib schemes on affine space, including the closed punctual truncation, remains available through `QuotScheme.all_fields_lower` and `HilbertScheme.all_fields_lower`.
- `Branch.bound`, `SortedFamily` and `Sample.pieces` supply arbitrary-length two-plane branch estimates, common sorting degeneration and full successor interpolation. `QuotScheme.via_pieces` now bounds both scheme dimensions from a finite subdivision certificate over every Borel downset of size n and every infinite extension; unrestricted dimension adds at most rn. The input is an explicit mesh cost estimate rather than another geometric dimension assertion.
- `Mesh.exterior_boxes`, the central-cell exceptional and flat bounds, the positive-parent carry-free slope and integral weight-window estimates, and the optimizing assignment now give the key exterior/central costs and sharp finite energy inequality. `QuotScheme.charged_upper` combines local mass bounds and sparse-grid charges uniformly in the number of generators, **conditional on the stated local subdivision/mass hypotheses**. The aggregate theorem does not construct those subdivisions yet.
- `MeshRigidity.rectangle_gap`, `Mesh.position_charge_of_dimension`, `Box.jet_defect_of_dimension` and `Box.ground_jet_positions` verify missing-term volume penalties, position charges, the implication to jet defects under the cost and near-maximal-dimension hypotheses, and extraction of compatible ground jets. They are important components, not the full theorem of general-member rigidity.

**Proof scope.** This edition contains 35 earlier Std modules and 156 geometry modules in dependency order (191 total). The two source reports list 176 named axiom queries (49 Std and 127 geometry), using only the standard logical axioms or no axioms. The geometry replay script uses cached per-module replay stamps; its report records the dependency closure, exact declaration types and axiom results rather than a fresh clean execution of all modules. The publication export checks exact source byte identities and local-import closure; **no fresh Lean build or independent complete proof audit** has been performed here. In Lean the sharp upper estimate still requires construction of the finite subdivisions with the sharp mass bound uniformly at sufficiently large n/e. General-member rigidity still requires the full strict local-cost gap, support concentration and the general-member transfer; the smooth-variety step remains a paper proof. The formal punctual truncation agrees with the punctual locus on geometric points; no claim about their nilpotent structures is made.

## Reproduction

Use Lean 4.36.0 with matching `leanchecker`. In a standalone clone at repository root:

```sh
bash research-drafts/sharp-hilbert-quot-2026-12-27/hilbert-lean/replay-public-geometry.sh --cache
bash research-drafts/sharp-hilbert-quot-2026-12-27/hilbert-lean/check-paper.sh
```

The first command uses the existing public `Lean/` workspace and pinned Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It obtains the required Mathlib modules from the exact historical module-order script if `--cache` is supplied; otherwise reuse a populated public cache. A matching alternate workspace may be supplied via `HILBERT_MATHLIB`. The separate paper check rebuilds using latexmk/pdfLaTeX and Poppler, compares the PDF bytes or extracted text, and checks metadata, date, log and references. The portable wrapper is an export adaptation retained from the previous edition; its original source scripts and reports remain unchanged or exactly updated from the pin.

## Provenance

All 202 originals below were inspected at private Math revision `5ed4dc6d4d243fa189fa9c9f151b2c89fef872d0` (28 December 2026, 04:41:42 UTC). The paper pair is unchanged. 86 originals are added or changed relative to the prior complete public edition and 116 are unchanged. Source Git blob identity is the manifest criterion. The previous edit history and its pinned edition are preserved.

| Original path | Git blob SHA |
| --- | --- |
| `research/local-algebras/Hilbert-Quot.pdf` | `c9b8a937dad3ef65ae7b75fcd329e65dfbdf3fdf` |
| `research/local-algebras/Hilbert-Quot.tex` | `a7d36780257b8dc4689dcdc62090253e9534a536` |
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
| `research/local-algebras/hilbert-lean/BlockMaps.lean` | `386c25135eaf5d525eefba445be3b4ca4f8e7bef` |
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
| `research/local-algebras/hilbert-lean/BranchBound.lean` | `305c87bfb08ec85365301c0de7afabbac713802d` |
| `research/local-algebras/hilbert-lean/BranchOrders.lean` | `ff82c530bbd49bcce65b7e94f47dcccaa05dae14` |
| `research/local-algebras/hilbert-lean/Chart.lean` | `6009017c8948821e50a5d1d0cac03146aa0ea5e5` |
| `research/local-algebras/hilbert-lean/ChartDimension.lean` | `4c47a790b8f18c3c2850eacc9f1ee5415e3fa8f9` |
| `research/local-algebras/hilbert-lean/ChartPoints.lean` | `f9d53d2a4764dcfb82eac02cbb72cd9089aaed67` |
| `research/local-algebras/hilbert-lean/ChartRank.lean` | `9fef0d7dce185483b82636cf0459b95b321449cf` |
| `research/local-algebras/hilbert-lean/ChartRing.lean` | `101c29055a513582421175ecf4de6c9440296e4b` |
| `research/local-algebras/hilbert-lean/ClosedMinors.lean` | `623284444a23cd88cbfde6fff0bab191403fbf43` |
| `research/local-algebras/hilbert-lean/Commutator.lean` | `6758a0c52c10896612caaa74c98a0e5fa2897de0` |
| `research/local-algebras/hilbert-lean/Commuting.lean` | `8046834a2e3b9c8ff4a0503b6a75007b44d77864` |
| `research/local-algebras/hilbert-lean/Companion.lean` | `297ae2eb0cc9c7038c32228d339d5f9141240cf4` |
| `research/local-algebras/hilbert-lean/Cone.lean` | `e37a7939c0f211537b3b2b0b19d238a056f880e6` |
| `research/local-algebras/hilbert-lean/Congruence.lean` | `b7b6655cd4af4a73e49cbfce63ca6a1ac241c6b9` |
| `research/local-algebras/hilbert-lean/CoordinateChart.lean` | `9b32fc9ae070ff6dc2cfa50bf94006f922310918` |
| `research/local-algebras/hilbert-lean/Coordinates.lean` | `609ab01e6369e57c9aef5f019e49b7d28e56c46e` |
| `research/local-algebras/hilbert-lean/Coverage.lean` | `965e4d30e75c5ffce4f70fad91dc37d6be45d146` |
| `research/local-algebras/hilbert-lean/CrossBound.lean` | `d307f799c10010bce39b9658efdc3d103e434d53` |
| `research/local-algebras/hilbert-lean/CrossTail.lean` | `340b444e8fb90dda96aca1a03b765b49bb861174` |
| `research/local-algebras/hilbert-lean/Degeneration.lean` | `141b895f0e3bbced698adae78cc00f12c32983b3` |
| `research/local-algebras/hilbert-lean/Descent.lean` | `c0c6f4d647660bcdb0747f381eb298a5c9e4d797` |
| `research/local-algebras/hilbert-lean/Dimension.lean` | `c6455e200471dba2b461e90e14168f3700b2913c` |
| `research/local-algebras/hilbert-lean/Dual.lean` | `fed6505df087ad8463e53668bc489d7d4e0794be` |
| `research/local-algebras/hilbert-lean/Echelon.lean` | `56dec1fd9884fa962eb5743f18e62eda5a9821b0` |
| `research/local-algebras/hilbert-lean/FieldQuotients.lean` | `bdff80d6a6cd84edfdd215cccf31ba2d728e2638` |
| `research/local-algebras/hilbert-lean/FilteredPoint.lean` | `e479ae0809c6405892602d3270dec943058cf810` |
| `research/local-algebras/hilbert-lean/FirstThree.lean` | `4b147e27d26c850248416e573a0008b1dac1b786` |
| `research/local-algebras/hilbert-lean/FlagBudget.lean` | `271d25edf0e4f5a15995de34c87417e25e64a2a9` |
| `research/local-algebras/hilbert-lean/FlagCost.lean` | `6d44087ff9572a00f71702b5eae6e1de80e13a68` |
| `research/local-algebras/hilbert-lean/FlagIndex.lean` | `00e1677d10dcbd281d24341cbc8264c32f2b1377` |
| `research/local-algebras/hilbert-lean/Flags.lean` | `e8ff610af13fb0ef2074fd95dcfe1c16215806aa` |
| `research/local-algebras/hilbert-lean/Frames.lean` | `ee81c025de6d8e21bbb572d45c5864d3e4968df9` |
| `research/local-algebras/hilbert-lean/Fresh.lean` | `26bae735479b8ca9699598617a4df1ee361511bc` |
| `research/local-algebras/hilbert-lean/GenericFlag.lean` | `64c2c0febe950bcb1886101c8e1576f95f7fb36e` |
| `research/local-algebras/hilbert-lean/GenericPoint.lean` | `fbba2707e511461cf239f4f782dd7d5e4748c8c1` |
| `research/local-algebras/hilbert-lean/GenericRank.lean` | `217f7aba6d1d925736af7e348c13d8c88248bdb4` |
| `research/local-algebras/hilbert-lean/GeometricLower.lean` | `bf9c1805232a17271d8917fcb8ca17b65dd29eb0` |
| `research/local-algebras/hilbert-lean/GeometryAudit.lean` | `057cca867eb9cf34f146ebdec52a027bb30a9eef` |
| `research/local-algebras/hilbert-lean/GlueAtlas.lean` | `c5b02953cc6a1f5f717e8a6f0e5fce01364cdfe1` |
| `research/local-algebras/hilbert-lean/GluingCost.lean` | `4a9bfd91987e6f6dfa9de28a40e4860a7f4d647a` |
| `research/local-algebras/hilbert-lean/GraphData.lean` | `d61e23fe22ff128a34088fe2fe05dca07db77169` |
| `research/local-algebras/hilbert-lean/GridCost.lean` | `17d67a20faae9dcaa134f7c8771a7a699508648c` |
| `research/local-algebras/hilbert-lean/Growth.lean` | `0dc018e8bdc79d7ef83e6652b3e7213a317960a6` |
| `research/local-algebras/hilbert-lean/HilbertScheme.lean` | `12fe1a486d2d4f325f3938cb79931fee34f4ed29` |
| `research/local-algebras/hilbert-lean/HomProfile.lean` | `aab4ef9ccae81d5889bb598e17fc1627d54275ed` |
| `research/local-algebras/hilbert-lean/InfiniteBox.lean` | `6ae7c942a2f4b0d03b71419a101028f659a430f4` |
| `research/local-algebras/hilbert-lean/Interpolation.lean` | `f0b0274aac0b5d22c86d075144b0a294f4871065` |
| `research/local-algebras/hilbert-lean/InvariantBound.lean` | `e6d24d50169821162aa880d0f1cda1705bd89a61` |
| `research/local-algebras/hilbert-lean/Jets.lean` | `d3c3e90c5b9fb7e5d5e60f8845d4370f4f7d9a72` |
| `research/local-algebras/hilbert-lean/Join.lean` | `0fd522917a623c68b065e527583235c4ee10feef` |
| `research/local-algebras/hilbert-lean/KrullChart.lean` | `992158417340f38c6f2f944e0c7d0361f92444a0` |
| `research/local-algebras/hilbert-lean/LayerMaps.lean` | `f71361d8fb6e14c828ec82ce58b06d38eb1d56d9` |
| `research/local-algebras/hilbert-lean/Limits.lean` | `318460abd099e0eb24067419337757092c5e4a24` |
| `research/local-algebras/hilbert-lean/Line.lean` | `5a6dd4c01c9079d7577f0a42acc36682821cdf49` |
| `research/local-algebras/hilbert-lean/LinearIndex.lean` | `100d3cfe6ec32b6891c110297ca46ed76a4e1057` |
| `research/local-algebras/hilbert-lean/LocalCharge.lean` | `92911891b7e8ca4983af558b0c6acf1a3ecd5c8b` |
| `research/local-algebras/hilbert-lean/Lower.lean` | `c69c296bbc4e2b4c24b5641e3ef57b1921b67947` |
| `research/local-algebras/hilbert-lean/MatrixChart.lean` | `18ce3e6c8f247aac7124c916933faef1b75253fc` |
| `research/local-algebras/hilbert-lean/MeshAffine.lean` | `c32ffb1b55fafa956496aa0c5a9ef7039eb49342` |
| `research/local-algebras/hilbert-lean/MeshAssignment.lean` | `a5d56b802775e6f720e0cf6f2c12d44351ae502e` |
| `research/local-algebras/hilbert-lean/MeshBadCells.lean` | `eae6eab140f0d7a19817cf527a2d1f2270af2be9` |
| `research/local-algebras/hilbert-lean/MeshBorel.lean` | `e4197046dd47eb0070c0236136b66acc4a04091e` |
| `research/local-algebras/hilbert-lean/MeshBranchCost.lean` | `6e95eaf0fea21f5563262d977fc637f92754c361` |
| `research/local-algebras/hilbert-lean/MeshCapacity.lean` | `0341a5a5b3b3a24e4a4e1b936b51cc62051a3487` |
| `research/local-algebras/hilbert-lean/MeshCarry.lean` | `f5159fef043680e49ae9530106b7d68be8a239f7` |
| `research/local-algebras/hilbert-lean/MeshCells.lean` | `d3a89e88a60f33556ff9e62a7b39eb88cd57e18d` |
| `research/local-algebras/hilbert-lean/MeshCharge.lean` | `d4519fdda7e3bd8eb1cf96f6a05d8bed76fa82fd` |
| `research/local-algebras/hilbert-lean/MeshCore.lean` | `ba0c98e194c1fc0a4b502171883f73624be76c6e` |
| `research/local-algebras/hilbert-lean/MeshCubes.lean` | `678635b1cd44a2cdb26650aca265d3903fbcf738` |
| `research/local-algebras/hilbert-lean/MeshDyadic.lean` | `66840bec3a46494f4a61925760380faffc427846` |
| `research/local-algebras/hilbert-lean/MeshExterior.lean` | `098de2ccae1bbab6735b901d0e8a3fc1b47eb0ae` |
| `research/local-algebras/hilbert-lean/MeshFaces.lean` | `0e4ed40c0c037be390fa48e2dfd612cbec8ffbd4` |
| `research/local-algebras/hilbert-lean/MeshFlatCells.lean` | `2d43908c363f8f87ab1cc02e922b1529cdce3512` |
| `research/local-algebras/hilbert-lean/MeshGrid.lean` | `7c582aa61b4514bde82ef3906ccd0414593432df` |
| `research/local-algebras/hilbert-lean/MeshHeight.lean` | `feeb0f0023efca4e7a002abc364a47df448784fd` |
| `research/local-algebras/hilbert-lean/MeshInterior.lean` | `951e16b7af17e8db9d105b7ba8a54ac519d95027` |
| `research/local-algebras/hilbert-lean/MeshJetExtract.lean` | `d9d6b50ff1ae34ecc8c1a931406bb94fa5fdacaa` |
| `research/local-algebras/hilbert-lean/MeshJetRigidity.lean` | `29cfe58c2d429bb95a2acc77de76ff635da5af60` |
| `research/local-algebras/hilbert-lean/MeshMass.lean` | `62666c50a3118fe657ff7873addda28c4370aced` |
| `research/local-algebras/hilbert-lean/MeshOptimize.lean` | `2c98c01b1a7423b38b0cdec27302bfba557e45b9` |
| `research/local-algebras/hilbert-lean/MeshPositions.lean` | `0258539cbc6a5e683e8687ced21bc4df835db895` |
| `research/local-algebras/hilbert-lean/MeshPositiveCapacity.lean` | `5a665d5569f7cab8609cd9e4c31ae003ed5742f7` |
| `research/local-algebras/hilbert-lean/MeshPositiveParent.lean` | `af8a1e698b647bccef3f2ec2384cc751f9e0a1b0` |
| `research/local-algebras/hilbert-lean/MeshPositiveWeights.lean` | `0b5c90a179789326c62cc0a5d4bfa4a265e61427` |
| `research/local-algebras/hilbert-lean/MeshPositiveWindow.lean` | `f0f4abc7cab55de6a18a83d388cb8b5bdd01111e` |
| `research/local-algebras/hilbert-lean/MeshRank.lean` | `c57b5f6871921cae38b71cb23e1445bda07dd7a2` |
| `research/local-algebras/hilbert-lean/MeshRankStability.lean` | `febab39b4d17447491af98de593bd90b6164f1fb` |
| `research/local-algebras/hilbert-lean/MeshRectanglePrice.lean` | `4459482894c72e5bf8ad5545da3a0495f4416069` |
| `research/local-algebras/hilbert-lean/MeshRectangles.lean` | `48ec7d42612967740f589bea9cc59e466d0dceec` |
| `research/local-algebras/hilbert-lean/MeshRigidity.lean` | `951f77c231a0bacb8d0b4cd0b7ed5f34cc00eddb` |
| `research/local-algebras/hilbert-lean/MeshScore.lean` | `72465f0a405372c4e7a1aaad215b1d391d658a45` |
| `research/local-algebras/hilbert-lean/MeshSmall.lean` | `87beb9f65cc8bdeb9d16ff0ff7c70a33a274f372` |
| `research/local-algebras/hilbert-lean/MeshStaircase.lean` | `2cd106faad14327588df906dcd7d7a90e695262f` |
| `research/local-algebras/hilbert-lean/MeshStaircaseFit.lean` | `194e3a10ad3fc2fc9789e5ef4e3af0e3869b955c` |
| `research/local-algebras/hilbert-lean/MeshTiling.lean` | `0b298509f30d5cbc60fe80f478c4175c4652b192` |
| `research/local-algebras/hilbert-lean/MeshToScheme.lean` | `3f4bf24de0b57a91afe4d0ffedf7719f976af59c` |
| `research/local-algebras/hilbert-lean/MeshVolume.lean` | `ce472d181e1ec284275e14b104f42442dd06913e` |
| `research/local-algebras/hilbert-lean/Monomial.lean` | `58ba7fd95c863540f4f5cef1424881371bdbeb1a` |
| `research/local-algebras/hilbert-lean/MovingSupport.lean` | `ba298ed68162438b4588c24cdc1be0c1038f9bf1` |
| `research/local-algebras/hilbert-lean/NilBox.lean` | `480058483daa7593f715edbac4b9e39624c05e2e` |
| `research/local-algebras/hilbert-lean/Normalize.lean` | `9b7e7f7232c386925f55a3e1c5e3a03876157d07` |
| `research/local-algebras/hilbert-lean/OnePlane.lean` | `a8ae636a255c5333dd37fc9790a5bdf49cdca8fb` |
| `research/local-algebras/hilbert-lean/Overlap.lean` | `8c2f21d5e70a361d3c798f64d60b2f879f5c33c6` |
| `research/local-algebras/hilbert-lean/PaddedLift.lean` | `c8b518656bc1183256901f5f8607227be43e800f` |
| `research/local-algebras/hilbert-lean/Padding.lean` | `9607dc92d1862f580131af51c28d595f6e9c482c` |
| `research/local-algebras/hilbert-lean/ParameterField.lean` | `6c13bbb35eb792b0fee0b81b71feea84a4ab4ac9` |
| `research/local-algebras/hilbert-lean/Parameters.lean` | `2aa6e2aada2d672b6921ce45f6eea5f4235ddcb2` |
| `research/local-algebras/hilbert-lean/Pieces.lean` | `d1e206df7438e9c4276e1811452265f3aa7dcbf8` |
| `research/local-algebras/hilbert-lean/Pins.lean` | `96d49f92675cca64f91ffa7beb8cdde3f7c4fcfc` |
| `research/local-algebras/hilbert-lean/PivotJets.lean` | `80a81a5214f52652da1834c23d2a71b6ff4d334e` |
| `research/local-algebras/hilbert-lean/Plane.lean` | `e16e623b53ba0db9686c373db1836d85d93e9edb` |
| `research/local-algebras/hilbert-lean/PlaneActions.lean` | `22e1f4f7242ce55e8dba9f85bba23aa0497752d3` |
| `research/local-algebras/hilbert-lean/PlaneFlag.lean` | `f13d95a2550c0a8d4e418ef4258bd9808bb4ad6c` |
| `research/local-algebras/hilbert-lean/PlaneRead.lean` | `e2daf84647dcc89d0e431535df8040de4cfc5317` |
| `research/local-algebras/hilbert-lean/Plucker.lean` | `b1558c529a48da4f74cb5ba4ae444507ee1d90ef` |
| `research/local-algebras/hilbert-lean/PointRank.lean` | `d2e345bd2ef877a237e745caac808dbc39122daa` |
| `research/local-algebras/hilbert-lean/PolyModule.lean` | `72388486348838e0f8bd6e3f3e31064d06cce63f` |
| `research/local-algebras/hilbert-lean/PolynomialMap.lean` | `ba3f795b958defcc5880502a640986a1a730c5c5` |
| `research/local-algebras/hilbert-lean/PowerGrid.lean` | `bee59f0e03a2719b33e6a3dc3603b0f443ce68f0` |
| `research/local-algebras/hilbert-lean/PowerProfile.lean` | `53fb4c3bf970acb51f5b26907af6d4f466544a35` |
| `research/local-algebras/hilbert-lean/Prices.lean` | `ff64dc2e6ef4d67a26e82a008cab490722cc2755` |
| `research/local-algebras/hilbert-lean/ProfileCost.lean` | `f364f53db863c6150ebf4f1576f638b9afec09a2` |
| `research/local-algebras/hilbert-lean/ProjectedCross.lean` | `f52bf2f9401196b7fba7c0198995b09a49f55073` |
| `research/local-algebras/hilbert-lean/PunctualRead.lean` | `92be0be718e2cd6d662040769f1ed8bc87fe15dc` |
| `research/local-algebras/hilbert-lean/QuotFunctor.lean` | `cb39303e3cdc986c8ea5dc7107fa12ad0430c383` |
| `research/local-algebras/hilbert-lean/QuotScheme.lean` | `404042b17c7873130b71531080dd6e81b2a933d4` |
| `research/local-algebras/hilbert-lean/QuotientChart.lean` | `073271c2d0d85466df7eba70f62d1d166518c95c` |
| `research/local-algebras/hilbert-lean/QuotientDimension.lean` | `ad1dd41befcdbdad1246e9ad1ab63536f1c90a3c` |
| `research/local-algebras/hilbert-lean/README.md` | `8a536a5b3e475ba12ea2a4bd44d65b57ab9ac747` |
| `research/local-algebras/hilbert-lean/ReadDescent.lean` | `6814162031da6db40b7ab9d914ccd10be443842f` |
| `research/local-algebras/hilbert-lean/Records.lean` | `30c04fd608393755c54e7ef22c3430f9fa2811ab` |
| `research/local-algebras/hilbert-lean/Relations.lean` | `811345d5c4013f3e894ea9a99f19d7f241626389` |
| `research/local-algebras/hilbert-lean/Rigidity.lean` | `8442488891b989c4fa2752d2d42925f4a32300fc` |
| `research/local-algebras/hilbert-lean/RingPoints.lean` | `0a3a5427d7b746ca15e5e36c8118bfcee8fa24bf` |
| `research/local-algebras/hilbert-lean/SampleRows.lean` | `eb552e7e4668865616556e84625815fd9a81e74c` |
| `research/local-algebras/hilbert-lean/Sandwich.lean` | `cf1d8fcef1c1311a7e8b6473f35d139f54e1502a` |
| `research/local-algebras/hilbert-lean/ScalarEntries.lean` | `fbf7f8a77ed47d9c3ac2b85fa439ad650e3fa549` |
| `research/local-algebras/hilbert-lean/SchemeBand.lean` | `b528d69a5516cb0f400d9677b6739c69309098ff` |
| `research/local-algebras/hilbert-lean/SchemeMaps.lean` | `5b2d5d3b8c9b7dfe0ac3393bbcd558e112d77b4f` |
| `research/local-algebras/hilbert-lean/SchemePieces.lean` | `d2cd7732027cac63c6c8aa769f6851d5f56e42ce` |
| `research/local-algebras/hilbert-lean/Sections.lean` | `f0aa23cfa2035349949526f99616cfe6d7eb0de9` |
| `research/local-algebras/hilbert-lean/SeriesMatrix.lean` | `ed48d9e20c9eeab3db44c379b895caffd9673df6` |
| `research/local-algebras/hilbert-lean/Shear.lean` | `d94ad580db8fbe7f2220056a784d0719985242e3` |
| `research/local-algebras/hilbert-lean/ShearAction.lean` | `9caa4b52492bcb6559ac7d4198d5adf1154e6ab6` |
| `research/local-algebras/hilbert-lean/ShiftPower.lean` | `6815757d68ddcedf29259ee181a559f0c4415cf5` |
| `research/local-algebras/hilbert-lean/Simplex.lean` | `c03428e650b3c2ba5a8d41ff840fc4fea9bbfabf` |
| `research/local-algebras/hilbert-lean/SingleBranch.lean` | `52466fa6a4f8e174f5dc2e3ea23d59c38d771254` |
| `research/local-algebras/hilbert-lean/SortedFamily.lean` | `2b79d6f7712e1998afe2570e9045b20814afd1e9` |
| `research/local-algebras/hilbert-lean/SortingPath.lean` | `944f3710cb7c4548521a843dbb5d1f47bf48050a` |
| `research/local-algebras/hilbert-lean/Sparse.lean` | `dc1416443edea42eec729a37af6a0ed160113bd5` |
| `research/local-algebras/hilbert-lean/SpecialFiber.lean` | `efb708acf236e3bf116c90d020d9f75b3babef17` |
| `research/local-algebras/hilbert-lean/Squeeze.lean` | `d68f51c7c38259e2da227d89cab6cbd6b47403d3` |
| `research/local-algebras/hilbert-lean/Stability.lean` | `b82d9ce9d78d6d877e9e0aa6f263d4893b8c2c94` |
| `research/local-algebras/hilbert-lean/Standard.lean` | `6eb5f52b87c47eadbc1d678e5bc90dea2355aa5b` |
| `research/local-algebras/hilbert-lean/StringConductor.lean` | `e0bd97c98fd351aca3fa7e418473f7f6abc7fc70` |
| `research/local-algebras/hilbert-lean/StringExtend.lean` | `aea2c13a2e57e464c844b482560140642eff9e3b` |
| `research/local-algebras/hilbert-lean/StringMap.lean` | `beed818c6c9d9efa91a51ada04836f3e68d0a323` |
| `research/local-algebras/hilbert-lean/StringRead.lean` | `b782b215e60cde7a7b696c1aa87ffcecb9d816d0` |
| `research/local-algebras/hilbert-lean/StringTails.lean` | `289a7e9765d78a27f6f328e797616722225f18f2` |
| `research/local-algebras/hilbert-lean/Subquotient.lean` | `932f017f6d72fdd740b43a6707c367769b73715d` |
| `research/local-algebras/hilbert-lean/SubspaceCost.lean` | `f92d323d8c0d7d4b8e396a8879a185af192a5bfe` |
| `research/local-algebras/hilbert-lean/SuccessorBound.lean` | `c655c8f532760f6be71cff00b2668c052ea2e2c6` |
| `research/local-algebras/hilbert-lean/Successors.lean` | `b27183d8f261c7d1e40e9edc742d7efa47bf88c1` |
| `research/local-algebras/hilbert-lean/Support.lean` | `8a02897080d99446ff63f9300337f961a5c12346` |
| `research/local-algebras/hilbert-lean/TermOrder.lean` | `3b7a30b6d8afaa6d768139b1ee333ad511b30cce` |
| `research/local-algebras/hilbert-lean/Transfer.lean` | `a04a81ce70bd0783ad945a9b5e298e375dafa192` |
| `research/local-algebras/hilbert-lean/TruncatedString.lean` | `ba950a2854d2885fe4e85fb04690ab801f9befa0` |
| `research/local-algebras/hilbert-lean/TwoPlanes.lean` | `144f87fb21586afac254edb0abc4f43778e41759` |
| `research/local-algebras/hilbert-lean/VERIFICATION.md` | `cf011c6429a3a483fa4ace950b533dfcde7bc98d` |
| `research/local-algebras/hilbert-lean/WeightLimit.lean` | `51ecea36a095076cfc0386148096de867a739e8a` |
| `research/local-algebras/hilbert-lean/WeightSlices.lean` | `fe40c1d1ca4f197823b4fca836f64de1c1f42ef0` |
| `research/local-algebras/hilbert-lean/WeightedTerms.lean` | `0c4f5eb1d0fde90129b78ceba1c576e422156002` |
| `research/local-algebras/hilbert-lean/WordFiltration.lean` | `44fe931fca7839f7cecec0afb61dc01acaa820de` |
| `research/local-algebras/hilbert-lean/check-paper.sh` | `7d28447cd0f4d09258e06c8e8838cc6959463fa2` |
| `research/local-algebras/hilbert-lean/geometry-report.txt` | `0032a9f60d396b3261bfab361e06cd9e98159712` |
| `research/local-algebras/hilbert-lean/lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `research/local-algebras/hilbert-lean/module-order.py` | `304369d5dea6602451e81db232c98954830cb84e` |
| `research/local-algebras/hilbert-lean/verify-geometry.sh` | `39b298301ebac6179b2b37340b05a2394e2fe382` |
| `research/local-algebras/hilbert-lean/verify.log` | `0c834f512ef78f3a32fec32a98aaff8658573b15` |
| `research/local-algebras/hilbert-lean/verify.sh` | `d91df4b491c985c8b056782fdd9fc4ef006d47f9` |
