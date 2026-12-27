# The asymptotic dimension of Hilbert and Quot schemes of points — research draft (27 December 2026)

**Jason Gray and Nick Etz.** Draft; specialist mathematical review and exhaustive priority review remain outstanding.

- [Standalone manuscript](Hilbert-Quot.pdf) · [TeX](Hilbert-Quot.tex)
- [Partial Lean verification, expanded checkpoint at 12:42 UTC](hilbert-lean/README.md) · [source-reported kernel audit](hilbert-lean/verify.log)

This manuscript proposes the sharp leading coefficient for punctual and full Hilbert schemes in fixed ambient dimension r≥3, uniformly in characteristic, with rank-e Quot extension for n/e→∞ and near-extremal rigidity. It consolidates the separate [geometric quarter audit](../geometric-quarter-audit-2026-12-27/README.md). The original manuscript and PDF remain byte-identical to the previous release.

## Expanded partial Lean checkpoint

The package now includes `Congruence.lower` for the sharp uniform lower bound on **field-valued polynomial-module quotient charts with designated monomial bases**; the classification and inverse constructions for quotient relations and normalized commuting matrix equations; polynomial chain transfer in both directions; specialization and growth of chains given homogeneous presentation and lift inputs; quantitative support stability given a numerical certificate; discrete balanced inverse-price inequalities and the sharp finite volume-charge inequality on a right-endpoint grid. The included Lean 4.36.0 transcript records 35 module checks and 49 named axiom queries; each named result uses only the listed standard logical axioms or no axioms. This release copies and checks source identity; no fresh Lean replay is claimed.

**Not end-to-end verification of the geometric theorems.** `Congruence.both` and `ChartDimension.both` retain `ChartDimension.upperInput`; growth specialization requires specific presentation/Hilbert-function/lift data. The quotient scheme chart coverage and dimension comparison remain unproved, as do the uniform scalar band estimate, arbitrary downset-to-mesh charge, continuous assignment limit, and geometric rigidity's small-defect hypothesis. The new discrete charge and normalized relation results are genuine supporting steps, not a replacement for those outstanding hypotheses.

## Provenance

Source Math revision `4c989cf17f095dfa4f5caf850b7fc9fbb03e8486` (27 December 2026, 12:42:18 UTC). All listed original Git blobs are byte-identical to the pinned source. Earlier checkpoint: public commit [ef42190f](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/commit/ef42190fa76f0146f9bccb621114e65b886648c2). The previous version remains available in Git history.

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
| `research/local-algebras/hilbert-lean/README.md` | `fb8685d74e9edda3005b7d3c29797288316795d1` |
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
