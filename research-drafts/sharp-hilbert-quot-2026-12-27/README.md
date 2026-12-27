# The asymptotic dimension of Hilbert and Quot schemes of points — research draft (27 December 2026)

**Jason Gray and Nick Etz.** Draft; specialist mathematical review and exhaustive priority review remain outstanding.

- [Standalone manuscript](Hilbert-Quot.pdf) · [TeX](Hilbert-Quot.tex)
- [Partial Lean verification](hilbert-lean/README.md) · [source-reported kernel audit](hilbert-lean/verify.log)

This manuscript proposes the sharp leading coefficient for punctual and full Hilbert schemes in fixed ambient dimension (r\ge3), uniformly in characteristic, with rank-(e) Quot extension for (n/e\to\infty) and near-extremal rigidity. It consolidates the separate [geometric quarter audit](../geometric-quarter-audit-2026-12-27/README.md).

**Verification distinction:** The accompanying standalone Lean 4.36.0/Std package contains arithmetic, combinatorial and chart-space proofs, including the sharp integer quarter estimate and chain construction in polynomial normal-form equation spaces. The source audit records kernel replay and only the stated standard logical axioms. This is **not** an end-to-end formal proof of either main theorem for actual schemes: transfer of these chart chains to Quot schemes, the geometric upper-bound certificate, specialization and degeneration, real assignment and scalar band estimates, and geometric rigidity remain unformalized. The numerical squeeze still requires explicit geometric hypotheses. No fresh Lean replay is claimed by this release.

## Provenance

Source Math revision `528505190a3273b96715814a7986933d5d4a7eae` (27 December 2026, 10:42:08 UTC). All listed original Git blobs are byte-identical to the pinned source. Earlier public editions remain preserved.

| Original path | Git blob SHA |
| --- | --- |
| `research/local-algebras/Hilbert-Quot.tex` | `48e365611325ae4aba39b617757ff9f4a65adbd7` |
| `research/local-algebras/hilbert-lean/Aggregate.lean` | `5b944bb3f12022a604ca2b691765ba97d0213fd5` |
| `research/local-algebras/hilbert-lean/Assignment.lean` | `cc67444b0357b346fb8fc1f7d51ef73eed6e2aae` |
| `research/local-algebras/hilbert-lean/Audit.lean` | `a21ef720ca93f0789fb330037c34e6955b317b68` |
| `research/local-algebras/Hilbert-Quot.pdf` | `77bf7115da8fb1dcb65682a38124d1026ae1c2b8` |
| `research/local-algebras/hilbert-lean/Chart.lean` | `6009017c8948821e50a5d1d0cac03146aa0ea5e5` |
| `research/local-algebras/hilbert-lean/Dimension.lean` | `c6455e200471dba2b461e90e14168f3700b2913c` |
| `research/local-algebras/hilbert-lean/Frames.lean` | `ee81c025de6d8e21bbb572d45c5864d3e4968df9` |
| `research/local-algebras/hilbert-lean/Flags.lean` | `e8ff610af13fb0ef2074fd95dcfe1c16215806aa` |
| `research/local-algebras/hilbert-lean/Band.lean` | `f43802bc534e07d972b0bcb5e2b05589733731a2` |
| `research/local-algebras/hilbert-lean/Jets.lean` | `d3c3e90c5b9fb7e5d5e60f8845d4370f4f7d9a72` |
| `research/local-algebras/hilbert-lean/Line.lean` | `5a6dd4c01c9079d7577f0a42acc36682821cdf49` |
| `research/local-algebras/hilbert-lean/GeometricLower.lean` | `bf9c1805232a17271d8917fcb8ca17b65dd29eb0` |
| `research/local-algebras/hilbert-lean/Lower.lean` | `c69c296bbc4e2b4c24b5641e3ef57b1921b67947` |
| `research/local-algebras/hilbert-lean/Limits.lean` | `318460abd099e0eb24067419337757092c5e4a24` |
| `research/local-algebras/hilbert-lean/README.md` | `08a566ae0920d3fb601a5f1374e501c2e8802d6c` |
| `research/local-algebras/hilbert-lean/Monomial.lean` | `58ba7fd95c863540f4f5cef1424881371bdbeb1a` |
| `research/local-algebras/hilbert-lean/Sandwich.lean` | `cf1d8fcef1c1311a7e8b6473f35d139f54e1502a` |
| `research/local-algebras/hilbert-lean/Squeeze.lean` | `d68f51c7c38259e2da227d89cab6cbd6b47403d3` |
| `research/local-algebras/hilbert-lean/Relations.lean` | `811345d5c4013f3e894ea9a99f19d7f241626389` |
| `research/local-algebras/hilbert-lean/verify.log` | `267d7710915e3bdbea9b14cbad9b573180d4cc7f` |
| `research/local-algebras/hilbert-lean/Transfer.lean` | `a04a81ce70bd0783ad945a9b5e298e375dafa192` |
| `research/local-algebras/hilbert-lean/lean-toolchain` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` |
| `research/local-algebras/hilbert-lean/Support.lean` | `8a02897080d99446ff63f9300337f961a5c12346` |
| `research/local-algebras/hilbert-lean/Standard.lean` | `6eb5f52b87c47eadbc1d678e5bc90dea2355aa5b` |
| `research/local-algebras/hilbert-lean/verify.sh` | `7f205061851c54da87cafd844d0a43190ace2a9f` |
