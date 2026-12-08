# Proof Dependency Graph and Verification Record

## Verification Summary
- **Manuscript:** A Dual Fractional-Packing Obstruction to Weighted Point-Piercing Certificates for Packing 17 Unit Squares at Side s = 4.661 and Failure of the 0-45 Degree Angle Reduction (version 1.1, authored by **Goldbach-proof-society**)
- **Top-line Lean formalization:** `TOP_LINE_COMPLETE` (all main theorems formalized and kernel-verified).
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`Lake 5.0.0`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Audit date:** 2026-12-09 (full 12-file `lake env lean` audit exited with code `0`, zero `sorry`, zero `admit`, zero custom axioms).
- **Computational verification:** Exact Python Fraction verification confirmed 0 hits out of 568 rational sites for the admissible square centered at (3/2, 2) with orientation (3/5, 4/5).

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4.36.0 Checked Declaration | Audited Axioms | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 2.1 (Dual Obstruction at s = 4.661)** | Complete (see `article.pdf`) | `Conjectures.SquarePacking.SeventeenWeightedSites4661Refute` (`SeventeenWeightedSites4661Refute.lean`, 1187 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.2 (Failure of 0-45 deg Reduction)** | Complete (see `article.pdf`) | `Conjectures.SquarePacking.SeventeenChargeAngleRefutation` (`SeventeenChargeAngleRefutation.lean`, 172 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |

## Recorded Lean 4.36.0 `#print axioms` Output

```text
'Conjectures.SquarePacking.SeventeenWeightedSites4661Refute' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.SquarePacking.SeventeenChargeAngleRefutation' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Upstream Provenance
Mined from `CGandGameEngineLearner/goldbach-proofs` (Square Packing desk, tasks `L-square-packing-seventeen-weighted-sites-4661-refute`, `L-square-packing-seventeen-charge-angle-refutation`, Apache-2.0).
