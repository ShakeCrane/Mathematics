# Decimal Rearrangements and Twelve Companion Results in Lean 4

- **Author:** Goldbach-proof-society (community collective following `CGandGameEngineLearner/goldbach-proofs` attribution norms)
- **Status:** Preprint, version 1.1 (`TOP_LINE_COMPLETE` — Lean 4.36.0 kernel-verified; expository and formalization companion)
- **Date:** 23 December 2026
- **Primary / Cross-List Categories:** `math.NT` (cross-list: `math.CO, cs.LO`)
- **MSC 2020:** 11A63, 05C15, 05C05, 68V20
- **Upstream Source:** `CGandGameEngineLearner/goldbach-proofs` (Center Manuscripts desk; 12 published Apache-2.0 catalogue files + 1 locally verified alternative submission `MordellModelSearch`; Zenodo project DOI `10.5281/zenodo.25247742`; upstream manuscripts by Ziyu Neroli, Our Proof Project / Nero Ziyu Li & Zihao Shen, and Taoyu Zhu)

## Files

- [Compiled PDF](article.pdf)
- [LaTeX source](build/source/main.tex)
- [Experiment script](support/experiment.py) and [experiment log](support/experiment.log)
- [Verification, attribution, and receipt record](support/verification.md)
- [Lean verification transcript](support/lean.log)
- [Third-party provenance and licensing notice](../../lean/Conjectures/CenterManuscripts/NOTICE)
- [Submission release package](../../submission/Decimal-Rearrangements-and-Twelve-Companion-Results-in-Lean-4-December-23-2026/)

## Verified Lean 4.36.0 Proofs

All thirteen proof modules live under [`lean/Conjectures/CenterManuscripts/`](../../lean/Conjectures/CenterManuscripts/) (imported together by [`lean/Conjectures/CenterManuscripts.lean`](../../lean/Conjectures/CenterManuscripts.lean)) and are preserved byte-for-byte from the accepted Goldbach Proofs submissions. Every declaration is independently checked against its frozen task type in [`StatementCheck.lean`](../../lean/Conjectures/CenterManuscripts/StatementCheck.lean) and audited in [`AxiomAudit.lean`](../../lean/Conjectures/CenterManuscripts/AxiomAudit.lean) with zero `sorry` and standard axioms `[propext, Classical.choice, Quot.sound]` only:

- [`FractionClassification.lean`](../../lean/Conjectures/CenterManuscripts/FractionClassification.lean) — Theorem 2.1 (`Conjectures.CenterManuscripts.FractionClassification`, published; incorporates Ziyu Neroli's 11-file Lean development in `Some-conjectures@846b13f23c`)
- [`PyramidNeighbourParity.lean`](../../lean/Conjectures/CenterManuscripts/PyramidNeighbourParity.lean) — Proposition 2.5 (`Conjectures.CenterManuscripts.PyramidNeighbourParity`, published)
- [`BookCommonNeighbours.lean`](../../lean/Conjectures/CenterManuscripts/BookCommonNeighbours.lean) — Proposition 3.1 (`Conjectures.CenterManuscripts.BookCommonNeighbours`, published)
- [`BookCriticalFailure.lean`](../../lean/Conjectures/CenterManuscripts/BookCriticalFailure.lean) — Theorem 3.2 (`Conjectures.CenterManuscripts.BookCriticalFailure`, published)
- [`CriticalNumeratorBound.lean`](../../lean/Conjectures/CenterManuscripts/CriticalNumeratorBound.lean) — Proposition 3.3 (`Conjectures.CenterManuscripts.CriticalNumeratorBound`, published)
- [`DistanceJoinColors.lean`](../../lean/Conjectures/CenterManuscripts/DistanceJoinColors.lean) — Proposition 3.4 (`Conjectures.CenterManuscripts.DistanceJoinColors`, published)
- [`LargestDistinctUnique.lean`](../../lean/Conjectures/CenterManuscripts/LargestDistinctUnique.lean) — Proposition 3.5 (`Conjectures.CenterManuscripts.LargestDistinctUnique`, published)
- [`TreeParityFraction.lean`](../../lean/Conjectures/CenterManuscripts/TreeParityFraction.lean) — Proposition 4.1 (`Conjectures.CenterManuscripts.TreeParityFraction`, published)
- [`TreeResidualTestBound.lean`](../../lean/Conjectures/CenterManuscripts/TreeResidualTestBound.lean) — Proposition 4.2 (`Conjectures.CenterManuscripts.TreeResidualTestBound`, published)
- [`TreeConditionalTest.lean`](../../lean/Conjectures/CenterManuscripts/TreeConditionalTest.lean) — Proposition 4.3 (`Conjectures.CenterManuscripts.TreeConditionalTest`, published)
- [`GlobalCellMass.lean`](../../lean/Conjectures/CenterManuscripts/GlobalCellMass.lean) — Proposition 4.4 (`Conjectures.CenterManuscripts.GlobalCellMass`, published)
- [`EliminationTransverse.lean`](../../lean/Conjectures/CenterManuscripts/EliminationTransverse.lean) — Proposition 5.1 (`Conjectures.CenterManuscripts.EliminationTransverse`, published)
- [`MordellModelSearch.lean`](../../lean/Conjectures/CenterManuscripts/MordellModelSearch.lean) — Proposition 5.2 (`Conjectures.CenterManuscripts.MordellModelSearch`, locally verified alternative submission for the same frozen statement)

## Scope & Non-Claims

This is an **expository and formalization companion manuscript**, not a claim of mathematical priority. Mathematical credit for the underlying theorems and parent manuscripts belongs to Ziyu Neroli (`Some-conjectures`), Our Proof Project / Nero Ziyu Li & Zihao Shen (`1-plus-2`, Zenodo `24603388`), and Taoyu Zhu (`deciding-rational-points-on-plane-curves`). As documented in the branch [`NOTICE`](../../NOTICE) and directory [`NOTICE`](../../lean/Conjectures/CenterManuscripts/NOTICE), the upstream repository `GFRIEND-Eunha-Yuju/Some-conjectures` (commit `846b13f23c`) contains no explicit `LICENSE` file; no ownership of the source manuscripts or upstream proofs is claimed here.

## Citation

```bibtex
@misc{goldbach2026decimalrearrangements,
  author       = {Goldbach-proof-society},
  title        = {Decimal Rearrangements and Twelve Companion Results in Lean 4},
  year         = {2026},
  month        = {December},
  note         = {Expository and formalization preprint, version 1.1 (Lean 4.36.0 kernel-verified; compiled from CGandGameEngineLearner/goldbach-proofs Center Manuscripts desk)}
}
```
