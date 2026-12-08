# Exact $p$-adic Lattice-Index Obstructions for Tame Theta Orbits

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified)
- **Date:** 9 December 2026
- **Primary / Cross-List Categories:** `math.NT` (cross-list: `math.AG, cs.LO`)
- **MSC 2020:** 11S80, 11F27, 11G07, 68V20
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (Joshi-abc desk; tasks `L-joshi-abc-red-team-tame-root-orbit-index`, `L-joshi-abc-red-team-tame-theta-orbit-deficit`, `L-joshi-abc-deep-theta-witness-index`; Apache-2.0)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Verification record](support/verification.md)
- [Submission release package](../../submission/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/)

## Verified Lean 4.36.0 Proofs

- [`lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameRootOrbitIndex.lean`](../../lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameRootOrbitIndex.lean) (`Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex`, 1234 lines) — `Theorem 2.1 (Exact Tame Root-Orbit Index)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameThetaOrbitDeficit.lean`](../../lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameThetaOrbitDeficit.lean) (`Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit`, 2451 lines) — `Theorem 2.2 (Seven-Ramified Theta-Orbit Sandwich)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/DeepThetaWitnessIndex.lean`](../../lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/DeepThetaWitnessIndex.lean) (`Conjectures.JoshiAbc.DeepThetaWitnessIndex`, 1845 lines) — `Theorem 2.3 (Deep-Tate Three-Witness Index)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)


## Scope & Non-Claims

Quantifies exact local $p$-adic lattice-index obstructions in tame arithmetic Teichmüller models; makes no claim to prove or disprove the $abc$ conjecture.

## Citation

```bibtex
@misc{goldbach2026padictheta,
  author       = {Goldbach-proof-society},
  title        = {Exact p-adic Lattice-Index Obstructions for Tame Root Orbits and Three-Slot Theta Witnesses in Arithmetic Teichmuller Models},
  year         = {2026},
  month        = {December},
  note         = {Preprint, version 1.1 (Lean 4.36.0 kernel-verified; mined from CGandGameEngineLearner/goldbach-proofs)}
}
```
