# Proof Dependency Graph and Verification Record

## Verification Summary
- **Manuscript:** Exact p-adic Lattice-Index Obstructions for Tame Root Orbits and Three-Slot Theta Witnesses in Arithmetic Teichmuller Models (version 1.1, authored by **Goldbach-proof-society**)
- **Top-line Lean formalization:** `TOP_LINE_COMPLETE` (all main theorems formalized and kernel-verified).
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`Lake 5.0.0`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Audit date:** 2026-12-09 (full 12-file `lake env lean` audit exited with code `0`, zero `sorry`, zero `admit`, zero custom axioms).
- **Computational verification:** Purely formal Lean 4.36.0 proofs (5,530 total lines across 3 files over arbitrary complete ultrametric characteristic-zero extensions K/Q_p).

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4.36.0 Checked Declaration | Audited Axioms | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 2.1 (Exact Tame Root-Orbit Index)** | Complete (see `article.pdf`) | `Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex` (`RedTeamTameRootOrbitIndex.lean`, 1234 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.2 (Seven-Ramified Theta-Orbit Sandwich)** | Complete (see `article.pdf`) | `Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit` (`RedTeamTameThetaOrbitDeficit.lean`, 2451 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.3 (Deep-Tate Three-Witness Index)** | Complete (see `article.pdf`) | `Conjectures.JoshiAbc.DeepThetaWitnessIndex` (`DeepThetaWitnessIndex.lean`, 1845 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |

## Recorded Lean 4.36.0 `#print axioms` Output

```text
'Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.JoshiAbc.DeepThetaWitnessIndex' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Upstream Provenance
Mined from `CGandGameEngineLearner/goldbach-proofs` (Joshi-abc desk, tasks `L-joshi-abc-red-team-tame-root-orbit-index`, `L-joshi-abc-red-team-tame-theta-orbit-deficit`, `L-joshi-abc-deep-theta-witness-index`, Apache-2.0).
