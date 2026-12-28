# Separated successful completions and intermediate images (28 December 2026)

**Jason Gray and Nick Etz.** Eidetic Arithmetic research drafts. OpenAI Codex and GPT-6.3 Astra assisted as credited in the originals.

- [Separated successful completions at a stopping cell (PDF)](stopping-packings.pdf) · [Source](stopping-packings.md)
- [Which intermediate images can obstruct splitting? (PDF)](intermediate-images.pdf) · [Source](intermediate-images.md)

The stopping-cell theorem controls translated counting by the harmonic mean of packing sizes over all stopping cells on both kernel flags. The stronger universal-open rule allows unsuccessful centers, gives full rank separation above the cutoff, and bounds the fraction of path-endpoint corrections that reduce a pairwise difference below it. The result works over every finite field. A superlinear weighted loss therefore forces a large occupied packing of actual successful completions simultaneously on sampled stopping cells; this is a necessary obstruction, not a proof of unrestricted splitting.

The intermediate-image theorem discards traversable common-image types and bounds the path-obstruction dimension by the sum of deficient-map quotients on both ends divided by the dimension of the residue division algebra. The axis bound gives a sufficient comparison when that sum is linear in module size and traversal allowance bounded. The remaining task is a uniform occupied-packing bound, not a uniform bound on all unoccupied path quotients.

Both PDFs contain Jason Gray and Nick Etz in the author metadata, independently checked from their compressed PDF object streams. Both manuscripts are written research drafts, not newly Lean-verified claims. The exact source checkers and their direct dependencies are supplied for finite replays; the source worker reports 70 records for the stopping checker. No new full proof audit or checker execution is claimed in this release. Historical supporting sources are retained byte-for-byte, including earlier attribution.

## Exact source provenance

Pinned private Math revision `403863fbc8fa66d3530b5ccf84a6ad2e728fe927`. PDF sources are Markdown; all files here are exact originals, with Git blob identities below. Earlier [three-arrow reduction drafts](../morphism-and-projection-counts-2026-12-27/CONTINUATION-0831.md) remain unchanged.

| Original source path | Git blob SHA |
| --- | --- |
| `research/local-algebras/checks/common_kernels.py` | `ee188968d981a9e11273c5f11511093def97f059` |
| `research/local-algebras/checks/continuation_clusters.py` | `02c3eab9bd04acf2426098f0b0358274163e93e5` |
| `research/local-algebras/checks/joint_survival.py` | `12b738c0a2eb3a5548c4ead417b2d85ae9fa9da5` |
| `research/local-algebras/checks/short_prefix.py` | `ad2add95200e580a47cb9c303a12951b38b4aaa1` |
| `research/local-algebras/checks/stopping_packings.py` | `87ec01b196e7c0266195861ec5abaf6e8abcf307` |
| `research/local-algebras/continuation-clusters.md` | `31495cd4eafe1fe9fb009161dc1b9a8bd4de74ac` |
| `research/local-algebras/intermediate-images.md` | `9eda3e44a820c19e37cb2ae043c7547543eb4a13` |
| `research/local-algebras/intermediate-images.pdf` | `7ca84d84a6f97d9ca62596b670b6bc725983c9a2` |
| `research/local-algebras/path-quotients.md` | `a1abb9ce1c59e0978d708e84df0740de836a54ff` |
| `research/local-algebras/rank-drops.tex` | `d2cc4a54156868120e0370041ad7dcd339765bc0` |
| `research/local-algebras/scale-reduction.md` | `df065ccc6da5d3cfa4a12f4af085666dbcf22a95` |
| `research/local-algebras/short-prefix.md` | `57dee46c0c61f3ab51a9adb73e4c4edd0204e713` |
| `research/local-algebras/stopping-packings.md` | `c342cdbe0a0472cacc28f11d10bbe194cf06a8a1` |
| `research/local-algebras/stopping-packings.pdf` | `7c1a3d61f0d7214fe297bb3dc39ec0ecd29ba8f5` |
| `research/local-algebras/tuple-test.tex` | `dc2d3207ffe9417e0c6d4f8dc4b3f8af8f64100d` |

### Finite checker commands

```sh
cd research-drafts/stopping-packings-2026-12-28
python3 -B checks/stopping_packings.py
python3 -B checks/continuation_clusters.py
python3 -B checks/short_prefix.py
```
