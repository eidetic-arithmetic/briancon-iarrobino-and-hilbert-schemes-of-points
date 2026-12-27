# Reversible list tests and per-summand boundary comparison — research drafts (27 December 2026 UTC)

**Research-programme credit:** Jason Gray and Nick Etz (Eidetic Arithmetic). This is a credit-only publication edition; manuscript mathematics, original author lines and acknowledgments are unchanged. The exact earlier source edition is preserved at [the prior public commit](https://github.com/eidetic-arithmetic/briancon-iarrobino-and-hilbert-schemes-of-points/tree/e477e5ef536ff17b855ec69dd0a486d8461bc6ed/research-drafts/reversible-list-tests-2026-12-27). SOURCE-BLOBS.tsv continues to identify the historical original source; [CREDIT-EDITION.tsv](CREDIT-EDITION.tsv) records the original and current blob/checksum identities for the credit-only changes. The first PDF page has the explicit research-programme credit line (incremental PDF addition, not a recompiled proof edition); corresponding TeX includes the title-page credit hook.

Exact source edition `6c7cd8f5062a844eb07237af95651f0bdde21db1` (2026-12-27 00:42:13 UTC) in Jason Gray's local-algebra research program. Continues [deterministic splitting and rank drops](../deterministic-splitting-and-rank-drops-2026-12-26/). The prior edition remains unchanged. All statements are supplied for review, not asserted as independently certified or fully formalized.

## New and updated manuscripts

- [Which individual tests would suffice? Reversible list test](tuple-test.pdf) ([source](tuple-test.tex), [checker](checks/tuple_test.py)): Theorem 1.1 relates the weighted count over any finite-dimensional local algebra with ground residue field to maximum cumulative radical-list counts. Padding by $g+p(g+N)$ simple summands recovers an individual list count within factor 20 after scaling. Theorem 2.1 gives equivalent comparisons with ordered samples from a subspace of $Y^p$. The necessary conditions force large loss to produce gaps even with extra rank allowed after splitting and large quotients along both kernel flags. The arbitrary coupled-subspace comparison is still open.
- [Separate changes in many large summands](many-summands.pdf) ([source](many-summands.tex), [checker](checks/many_summands.py)): updated Theorem 1.1 and Theorem 6.2 allow per-summand square-root boundary distances for the large imaginary quotient summands at the upper ray (dual lower-ray subobject statement). Linear logarithmic loss $O_C(N)$ follows when small pieces have size $O(\sqrt N)$, and the sum of squared distances is $O(N)$ in the relevant orientation. New dual-support reduction recovers cumulative rank counts after restoring free rows and columns. Both arbitrary deep-interior diagonal factors remain open.
- [When the length is close to the generator budget](small-surplus.pdf) ([source](small-surplus.tex), [checker](checks/small_surplus.py)): direct supporting draft previously not in the public repository. With $p=\dim J$ and $\mu=(d-b)_+$, Theorem 1.1 bounds the weighted comparison by $q^{(p^2-1)\mu^2/2+O_p(\mu)}$ for arbitrary flags over a fixed-dimensional local algebra with residue field equal to the ground field. A smaller coefficient $(p^2-1)^2/(4p^2)$ holds under the paper's two-layer, radical-square-zero or low-radical-dimension assumptions. This is not an unrestricted linear comparison when the surplus is large.

Direct mathematical references [graph blocks](graph-blocks.pdf), [grouped arrows](grouped-arrows.pdf), and [rank drops](rank-drops.pdf) are identical to the already public copies and repeated here solely to preserve the original relative PDF hyperlinks. Further proof inputs are the exact previously public [rank updates, near-full, few terms](../graph-translation-2026-12-26/) and [outer blocks](../deterministic-splitting-and-rank-drops-2026-12-26/). Earlier random-arrow manuscript proofs and independent finite review are distinct from these deterministic results.

## Verification

All 22 original files are byte-verified by source/destination Git blob identity and SHA-256. [SHA256SUMS](SHA256SUMS) and [SOURCE-BLOBS.tsv](SOURCE-BLOBS.tsv) identify every exact file. Both original updated finite test programs ran in Python 3 with the exact included import closure held in memory: see [REPLAY-2026-12-27.txt](REPLAY-2026-12-27.txt). Reproduce on disk from this folder:

```sh
sha256sum -c SHA256SUMS
python3 -B checks/many_summands.py
python3 -B checks/tuple_test.py
```

The replay tests finite identities and examples, not asymptotic uniformity or independent full mathematical proof, TeX build, Lean or kernel verification. No changes to the original published paper, earlier public draft files, or all-ideal Lean proof package. The independent all-ideal Lean build/replay remains pending.
