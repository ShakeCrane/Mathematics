# Exact Optimality of $3(p-1)$ for the HJSW Two-Periodic Fold Family

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified)
- **Date:** 9 December 2026
- **Primary / Cross-List Categories:** `math.CO` (cross-list: `math.MG, math.NT`)
- **MSC 2020:** 05B25, 52C10, 11B75
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (No-Three-in-Line desk; tasks `L-no-three-in-line-hjsw-fold-upper-bound`, `L-no-three-in-line-fold-optimality-attained`; Apache-2.0)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Experiment script](support/experiment.py) and [experiment log](support/experiment.log)
- [Verification record](support/verification.md)
- [Submission release package](../../submission/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/)

## Verified Lean 4.36.0 Proofs

- [`lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/HjswFoldUpperBound.lean`](../../lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/HjswFoldUpperBound.lean) (`Conjectures.NoThreeInLine.HjswFoldUpperBound`, 252 lines) — `Theorem 2.1 (Universal Upper Bound)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/FoldOptimalityAttained.lean`](../../lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/FoldOptimalityAttained.lean) (`Conjectures.NoThreeInLine.FoldOptimalityAttained`, 722 lines) — `Theorem 2.2 (Exact Attainment)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)


## Scope & Non-Claims

Establishes exact optimality of $3(p-1)$ within the HJSW two-periodic hyperbola fold family; makes no claim regarding the global no-three-in-line constant beyond this family.

## Citation

```bibtex
@misc{goldbach2026hjsw,
  author       = {Goldbach-proof-society},
  title        = {Exact Optimality of 3(p-1) for the Hall--Jackson--Sudbery--Wild Two-Periodic Fold Family in the No-Three-in-Line Problem},
  year         = {2026},
  month        = {December},
  note         = {Preprint, version 1.1 (Lean 4.36.0 kernel-verified; mined from CGandGameEngineLearner/goldbach-proofs)}
}
```
