# Public alphaXiv preprints

**Seven public alphaXiv records, checked 9 December 2026.** This index brings together two manuscripts stored on the main branch and five community-authored manuscripts stored on the separate goldbach-proof-society release branch. The machine-readable record, including immutable artifact and Lean-evidence pins, is maintained in [publications.json](publications.json); version semantics and update rules are documented in [PUBLICATION_VERSIONING.md](PUBLICATION_VERSIONING.md).

All seven links point to public preprint records. **Public availability on alphaXiv is not journal publication, peer review, or an independent certification of mathematical correctness.** Lean status below is reported from the corresponding repository verification records; it should not be read as a claim that this index update independently reran every proof.

## Source snapshots

- Main-branch manuscript snapshot: [3292ed98c57d22b16eaf41c2622ac675557bd2a7](https://github.com/ShakeCrane/Mathematics/tree/3292ed98c57d22b16eaf41c2622ac675557bd2a7)
- Community release snapshot: [goldbach-proof-society at 2c41693203d5e50762bbe63c8b2fade38392de46](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46)

The five-paper community release remains on its own branch. This index links to its immutable release commit rather than merging its distinct governance and release snapshot into main.

## Overview

| # | Manuscript | alphaXiv | Version | Lean status in repository record |
|---:|---|---|---|---|
| 1 | Sharp window variance and limiting law for multiplicative singular series | [2612.multiplicative-singular-series-window-variance](https://www.alphaxiv.org/abs/2612.multiplicative-singular-series-window-variance) | 0.3.1 | AUXILIARY_ONLY |
| 2 | Critical-scale additive energy of short intervals of squares | [2612.critical-scale-square-additive-energy](https://www.alphaxiv.org/abs/2612.critical-scale-square-additive-energy) | 0.3 | TOP_LINE_COMPLETE |
| 3 | Dual fractional-packing obstruction for 17 unit squares | [2612.fractional-packing-point-piercing-squares](https://www.alphaxiv.org/abs/2612.fractional-packing-point-piercing-squares) | 1.1 | TOP_LINE_COMPLETE |
| 4 | Exact optimality of the HJSW two-periodic fold family | [2612.hjsw-two-periodic-fold-optimality](https://www.alphaxiv.org/abs/2612.hjsw-two-periodic-fold-optimality) | 1.1 | TOP_LINE_COMPLETE |
| 5 | Minimal slice protocols and two-orbit cyclic detectors | [2612.minimal-slice-protocols-cyclic-detectors](https://www.alphaxiv.org/abs/2612.minimal-slice-protocols-cyclic-detectors) | 1.1 | TOP_LINE_COMPLETE |
| 6 | p-adic lattice-index obstructions for tame theta orbits | [2612.padic-lattice-index-theta-witnesses](https://www.alphaxiv.org/abs/2612.padic-lattice-index-theta-witnesses) | 1.1 | TOP_LINE_COMPLETE |
| 7 | Radical-prefix and top-three factor bounds for odd perfect numbers | [2612.odd-perfect-number-factor-bounds](https://www.alphaxiv.org/abs/2612.odd-perfect-number-factor-bounds) | 1.1 | TOP_LINE_COMPLETE |

Copyable citations: [PUBLICATIONS.bib](PUBLICATIONS.bib).

---

## 1. Sharp window variance, range topology, and continuity of the limiting law for multiplicative singular series

- **Authors:** Shaoxun Fang and AI Assistant
- **Public date / version:** 5 December 2026 / v0.3.1
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.multiplicative-singular-series-window-variance)
- **Main-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/build/source/main.tex) · [verification boundary](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/support/verification.md)
- **Lean:** [WindowVariance.lean](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/lean/auxiliary/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/WindowVariance.lean). Status AUXILIARY_ONLY: 17 checked declarations and one supporting lemma; the infinite analytic top-line results are not fully formalized. The repository records exact integer/rational Python checks as passing.

## 2. Critical-scale additive energy of short intervals of squares

- **Authors:** Shaoxun Fang and AI Assistant
- **Public date / version:** 9 December 2026 / v0.3
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.critical-scale-square-additive-energy)
- **Main-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/build/source/main.tex) · [verification boundary](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/support/verification.md)
- **Lean:** [CriticalScaleSquareEnergy.lean](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/lean/CriticalScaleSquareEnergy.lean) · [MainTheorem.lean](https://github.com/ShakeCrane/Mathematics/blob/3292ed98c57d22b16eaf41c2622ac675557bd2a7/lean/CriticalScaleSquareEnergy/MainTheorem.lean). Status TOP_LINE_COMPLETE in the main-branch documentation: all manuscript theorems, lemmas, and propositions are covered by eight modules and 13 axiom-audited declarations, with zero sorry and standard Lean/Mathlib axioms only.

## 3. A dual fractional-packing obstruction to weighted point-piercing certificates for packing 17 unit squares at side s = 4.661 and failure of the 0°–45° angle reduction

- **Author:** Goldbach-proof-society (community collective)
- **Public date / version / category:** 9 December 2026 / v1.1 / math.MG (cross-list math.OC, cs.LO)
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.fractional-packing-point-piercing-squares)
- **Release-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/build/source/main.tex) · [verification record](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/support/verification.md) · [submission package](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46/submission/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026)
- **Lean:** [SeventeenWeightedSites4661Refute.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenWeightedSites4661Refute.lean) · [SeventeenChargeAngleRefutation.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenChargeAngleRefutation.lean). Release record: TOP_LINE_COMPLETE; both main declarations are listed with zero sorry and audited standard axioms.

## 4. Exact optimality of 3(p-1) for the Hall--Jackson--Sudbery--Wild two-periodic fold family in the no-three-in-line problem

- **Author:** Goldbach-proof-society (community collective)
- **Public date / version / category:** 9 December 2026 / v1.1 / math.CO (cross-list math.MG, math.NT)
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.hjsw-two-periodic-fold-optimality)
- **Release-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/build/source/main.tex) · [verification record](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/support/verification.md) · [submission package](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46/submission/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026)
- **Lean:** [HjswFoldUpperBound.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/HjswFoldUpperBound.lean) · [FoldOptimalityAttained.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/FoldOptimalityAttained.lean). Release record: TOP_LINE_COMPLETE; both main declarations are listed with zero sorry and audited standard axioms.

## 5. Exact n-column minimal slice protocols and two-orbit cyclic full detectors at one-third density

- **Author:** Goldbach-proof-society (community collective)
- **Public date / version / category:** 9 December 2026 / v1.1 / cs.CC (cross-list math.CO, math.CA)
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.minimal-slice-protocols-cyclic-detectors)
- **Release-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/build/source/main.tex) · [verification record](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/support/verification.md) · [submission package](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46/submission/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026)
- **Lean:** [MinimalSliceProtocol.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/MinimalSliceProtocol.lean) · [TwoOrbitFullDetector.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/TwoOrbitFullDetector.lean). Release record: TOP_LINE_COMPLETE; both main declarations are listed with zero sorry and audited standard axioms. The release README explicitly attributes the rank-sized protocol sub-lemma to Hou Muyang's upstream PR #88.

## 6. Exact p-adic lattice-index obstructions for tame root orbits and three-slot theta witnesses in arithmetic Teichmüller models

- **Author:** Goldbach-proof-society (community collective)
- **Public date / version / category:** 9 December 2026 / v1.1 / math.NT (cross-list math.AG, cs.LO)
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.padic-lattice-index-theta-witnesses)
- **Release-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/build/source/main.tex) · [verification record](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/support/verification.md) · [submission package](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46/submission/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026)
- **Lean:** [RedTeamTameRootOrbitIndex.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameRootOrbitIndex.lean) · [RedTeamTameThetaOrbitDeficit.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameThetaOrbitDeficit.lean) · [DeepThetaWitnessIndex.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/DeepThetaWitnessIndex.lean). Release record: TOP_LINE_COMPLETE; all three main declarations are listed with zero sorry and audited standard axioms.

## 7. Sharp first-crossing radical prefix bounds and a 7/12 top-three factor product inequality for odd perfect numbers

- **Author:** Goldbach-proof-society (community collective)
- **Public date / version / category:** 9 December 2026 / v1.1 / math.NT (cross-list cs.LO)
- **alphaXiv:** [Open preprint](https://www.alphaxiv.org/abs/2612.odd-perfect-number-factor-bounds)
- **Release-branch artifacts:** [manuscript README](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/README.md) · [PDF](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/article.pdf) · [LaTeX source](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/build/source/main.tex) · [verification record](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/preprints/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/support/verification.md) · [submission package](https://github.com/ShakeCrane/Mathematics/tree/2c41693203d5e50762bbe63c8b2fade38392de46/submission/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026)
- **Lean:** [BlueFiveStartRadicalPrefix.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/BlueFiveStartRadicalPrefix.lean) · [RoughStartRadicalPrefix.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RoughStartRadicalPrefix.lean) · [RedBEulerTopThreeProduct.lean](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RedBEulerTopThreeProduct.lean). Release record: TOP_LINE_COMPLETE; all three main declarations are listed with zero sorry and audited standard axioms.

## Formalization boundary

- The main-branch CriticalScaleSquareEnergy manuscript is documented as fully formalized.
- The main-branch WindowVariance Lean file is auxiliary only; its infinite analytic main results are not fully formalized.
- The five community-release manuscripts are marked TOP_LINE_COMPLETE in the release branch's lean/formalization.yaml, lean/README.md, and per-paper verification records.
- See [main-branch Lean documentation](../lean/README.md) and the [community-release Lean documentation](https://github.com/ShakeCrane/Mathematics/blob/2c41693203d5e50762bbe63c8b2fade38392de46/lean/README.md).
