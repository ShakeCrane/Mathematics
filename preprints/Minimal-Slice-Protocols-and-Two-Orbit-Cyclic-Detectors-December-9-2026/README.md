# Exact $n$-Column Minimal Slice Protocols and Two-Orbit Cyclic Full Detectors

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified)
- **Date:** 9 December 2026
- **Primary / Cross-List Categories:** `cs.CC` (cross-list: `math.CO, math.CA`)
- **MSC 2020:** 68Q17, 05D05, 11K38, 42A05
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (Log-Rank desk; tasks `L-log-rank-minimal-slice-protocol`, `L-log-rank-two-orbit-full-detector`; Apache-2.0)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Verification record](support/verification.md)
- [Submission release package](../../submission/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/)

## Verified Lean 4.36.0 Proofs

- [`lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/MinimalSliceProtocol.lean`](../../lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/MinimalSliceProtocol.lean) (`Conjectures.LogRank.MinimalSliceProtocol`, 1602 lines) — `Theorem 2.1 (Exact n-Column Minimal Slice Protocol)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/TwoOrbitFullDetector.lean`](../../lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/TwoOrbitFullDetector.lean) (`Conjectures.LogRank.TwoOrbitFullDetector`, 7564 lines) — `Theorem 2.2 (Two-Orbit Cyclic Full Detector)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)


### Contributor Attribution
As recorded in the source header of `MinimalSliceProtocol.lean`, the rank-sized protocol sub-lemma and its supporting lemmas derive from **Hou Muyang**'s contribution in `CGandGameEngineLearner/goldbach-proofs` PR #88 (commit `94de74a4616ae7fb129c05b5a935bb51d6dbb7f6`, Apache-2.0).

## Scope & Non-Claims

Establishes structural slice-detection and minimal-protocol theorems at density $n=3k+1$; makes no claim to resolve the general Lovász--Saks log-rank conjecture.

## Citation

```bibtex
@misc{goldbach2026logrank,
  author       = {Goldbach-proof-society},
  title        = {Exact n-Column Minimal Slice Protocols and Two-Orbit Cyclic Full Detectors at One-Third Density},
  year         = {2026},
  month        = {December},
  note         = {Preprint, version 1.1 (Lean 4.36.0 kernel-verified; mined from CGandGameEngineLearner/goldbach-proofs)}
}
```
