# Verification Boundary — Minimal Slice Protocols and Two-Orbit Cyclic Detectors

## Formalization Status: `TOP_LINE_COMPLETE`

Both top-line theorems are completely formalized in Lean 4.36.0 against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero `admit`, and zero custom axioms:

| Manuscript Result | Lean Module | Declaration | Axioms |
|---|---|---|---|
| Theorem 2.1 (Exact $n$-Column Minimal Slice Protocol) | `lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/MinimalSliceProtocol.lean` | `Conjectures.LogRank.MinimalSliceProtocol` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.2 (Two-Orbit Cyclic Full Detector) | `lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/TwoOrbitFullDetector.lean` | `Conjectures.LogRank.TwoOrbitFullDetector` | `propext`, `Classical.choice`, `Quot.sound` |

## Prior-Art Boundary

- Prior literature on the log-rank conjecture studies general monochromatic rectangle density (Lovett 2016; Sudakov--Tomon; VibeMathed sub-square-root announcement). Those general rectangle-density results are explicitly excluded from this manuscript.
- Targeted searches found no prior published paper establishing the exact $n$-column simultaneous detection/affine-uniqueness/rank-protocol theorem or the two-orbit cyclic full detector theorem at $n=3k+1$.
- Upstream Apache-2.0 credit for the rank-sized protocol sub-lemma in `MinimalSliceProtocol.lean` (Hou Muyang, `goldbach-proofs` PR #88) is preserved verbatim.
- Completely disjoint from all manuscripts in `ShakeCrane/Mathematics`.
