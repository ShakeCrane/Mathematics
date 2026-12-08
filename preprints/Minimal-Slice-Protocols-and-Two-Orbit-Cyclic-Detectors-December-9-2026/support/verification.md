# Proof Dependency Graph and Verification Record

## Verification Summary
- **Manuscript:** Exact n-Column Minimal Slice Protocols and Two-Orbit Cyclic Full Detectors at One-Third Density (version 1.1, authored by **Goldbach-proof-society**)
- **Top-line Lean formalization:** `TOP_LINE_COMPLETE` (all main theorems formalized and kernel-verified).
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`Lake 5.0.0`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Audit date:** 2026-12-09 (full 12-file `lake env lean` audit exited with code `0`, zero `sorry`, zero `admit`, zero custom axioms).
- **Computational verification:** Purely formal Lean 4.36.0 proofs (9,166 total lines across 2 files; no external numerical script required).

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4.36.0 Checked Declaration | Audited Axioms | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 2.1 (Exact n-Column Minimal Slice Protocol)** | Complete (see `article.pdf`) | `Conjectures.LogRank.MinimalSliceProtocol` (`MinimalSliceProtocol.lean`, 1602 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.2 (Two-Orbit Cyclic Full Detector)** | Complete (see `article.pdf`) | `Conjectures.LogRank.TwoOrbitFullDetector` (`TwoOrbitFullDetector.lean`, 7564 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |

## Recorded Lean 4.36.0 `#print axioms` Output

```text
'Conjectures.LogRank.MinimalSliceProtocol' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.LogRank.TwoOrbitFullDetector' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Upstream Provenance
Mined from `CGandGameEngineLearner/goldbach-proofs` (Log-Rank desk, tasks `L-log-rank-minimal-slice-protocol`, `L-log-rank-two-orbit-full-detector`, Apache-2.0). As recorded in the source header of `MinimalSliceProtocol.lean`, the rank-sized protocol sub-lemma and its supporting lemmas derive from **Hou Muyang**'s contribution in `CGandGameEngineLearner/goldbach-proofs` PR #88 (commit `94de74a4616ae7fb129c05b5a935bb51d6dbb7f6`, Apache-2.0).
