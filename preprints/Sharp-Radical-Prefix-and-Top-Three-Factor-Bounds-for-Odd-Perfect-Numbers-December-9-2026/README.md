# Sharp Radical Prefix and Top-Three Factor Bounds for Odd Perfect Numbers

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified)
- **Date:** 9 December 2026
- **Primary / Cross-List Categories:** `math.NT` (cross-list: `cs.LO`)
- **MSC 2020:** 11A25, 11N37, 68V20
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (Odd Perfect Numbers desk; tasks `L-odd-perfect-blue-five-start-radical-prefix`, `L-odd-perfect-rough-start-radical-prefix`, `L-odd-perfect-red-b-euler-top-three-product`; Apache-2.0)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Experiment script](support/experiment.py) and [experiment log](support/experiment.log)
- [Verification record](support/verification.md)
- [Submission release package](../../submission/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/)

## Verified Lean 4.36.0 Proofs

- [`lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/BlueFiveStartRadicalPrefix.lean`](../../lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/BlueFiveStartRadicalPrefix.lean) (`Conjectures.OddPerfect.BlueFiveStartRadicalPrefix`, 961 lines) — `Theorem 2.1 (Five-Start Radical Prefix)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RoughStartRadicalPrefix.lean`](../../lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RoughStartRadicalPrefix.lean) (`Conjectures.OddPerfect.RoughStartRadicalPrefix`, 950 lines) — `Theorem 2.2 (Variable-Start Rough Radical Prefix)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)
- [`lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RedBEulerTopThreeProduct.lean`](../../lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RedBEulerTopThreeProduct.lean) (`Conjectures.OddPerfect.RedBEulerTopThreeProduct`, 531 lines) — `Theorem 2.3 (Top-Three Factor Bound (abc)^12 < (2n)^7)` — **VERIFIED** (`[propext, Classical.choice, Quot.sound]`, zero `sorry`)


## Scope & Non-Claims

Establishes quantitative radical-prefix and top-three factor bounds for hypothetical odd perfect numbers; makes no claim to prove the nonexistence of odd perfect numbers.

## Citation

```bibtex
@misc{goldbach2026oddperfect,
  author       = {Goldbach-proof-society},
  title        = {Sharp First-Crossing Radical Prefix Bounds and a 7/12 Top-Three Factor Product Inequality for Odd Perfect Numbers},
  year         = {2026},
  month        = {December},
  note         = {Preprint, version 1.1 (Lean 4.36.0 kernel-verified; mined from CGandGameEngineLearner/goldbach-proofs)}
}
```
