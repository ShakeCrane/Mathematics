# Dual Fractional-Packing Obstruction for 17 Unit Squares at $s = 4.661$

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified)
- **Date:** 9 December 2026
- **Primary / Cross-List Categories:** `math.MG` (cross-list: `math.OC, cs.LO`)
- **MSC 2020:** 52C15, 90C05, 68V20
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (Square Packing desk; tasks `L-square-packing-seventeen-weighted-sites-4661-refute`, `L-square-packing-seventeen-charge-angle-refutation`; Apache-2.0)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Experiment script](support/experiment.py) and [experiment log](support/experiment.log)
- [Verification record](support/verification.md)
- [Submission release package](../../submission/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/)

## Verified Lean 4.36.0 Proofs

- [`lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenWeightedSites4661Refute.lean`](../../lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenWeightedSites4661Refute.lean) (`Conjectures.SquarePacking.SeventeenWeightedSites4661Refute`, 1187 lines) — `Theorem 2.1 (Dual Obstruction at s = 4.661)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenChargeAngleRefutation.lean`](../../lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenChargeAngleRefutation.lean) (`Conjectures.SquarePacking.SeventeenChargeAngleRefutation`, 172 lines) — `Theorem 2.2 (Failure of 0-45 deg Reduction)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)


## Scope & Non-Claims

Refutes single-point weighted piercing certificates at $s\ge 4.661$ and non-symmetric $0^\circ$--$45^\circ$ angle reduction; does not exclude compound-charge lower bounds above $4.661$.

## Citation

```bibtex
@misc{goldbach2026squares17,
  author       = {Goldbach-proof-society},
  title        = {A Dual Fractional-Packing Obstruction to Weighted Point-Piercing Certificates for Packing 17 Unit Squares at Side s = 4.661 and Failure of the 0-45 Degree Angle Reduction},
  year         = {2026},
  month        = {December},
  note         = {Preprint, version 1.1 (Lean 4.36.0 kernel-verified; mined from CGandGameEngineLearner/goldbach-proofs)}
}
```
