# Dual fractional-packing obstruction for 17 unit squares at side $s = 4.661$

Shaoxun Fang and AI Assistant — 9 December 2026

**Status: manuscript candidate, version 1.0 (`TOP_LINE_COMPLETE` in Lean 4.36.0).** Both main theorems—the LP-duality refutation of all weighted rational point-piercing certificates at side $s\ge 4.661$ via a 560-square (70-orbit) fractional packing, and the explicit 568-site counterexample refuting the $0^\circ$--$45^\circ$ angle reduction—are completely formalized in Lean 4.36.0 with Mathlib (`fc4f59e5`) and audited against standard axioms only. The manuscript has not been independently peer reviewed.

## Main theorems

1. **Dual obstruction at $s=4.661$ (`Conjectures.SquarePacking.SeventeenWeightedSites4661Refute`):** There is no finite rational weighted site set $(X_j,Y_j,w_j)$ and $q>0$ with $\sum_j w_j < 17q$ piercing every admissible open unit square in $[0,4.661]^2$. Witness: 560 admissible open unit squares (70 $D_4$-orbits), total weight $136{,}270{,}632 = 17\cdot 8{,}015{,}919 + 9$, pointwise depth $\le 8{,}015{,}919$ certified across 49 exact rational boxes.
2. **Failure of $0^\circ$--$45^\circ$ angle reduction (`Conjectures.SquarePacking.SeventeenChargeAngleRefutation`):** An explicit 568-site rational configuration pierces every admissible unit square with $0\le b\le a$ ($a^2+b^2=1$), yet misses the admissible unit square centered at $(3/2,2)$ with orientation $(3/5,4/5)$.

## Provenance and verification boundary

- Mined and verified from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0; tasks `L-square-packing-seventeen-weighted-sites-4661-refute` and `L-square-packing-seventeen-charge-angle-refutation`).
- `build/source/main.tex` is the authoritative LaTeX source; `article.pdf` is compiled directly from it via Tectonic.
- `lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenWeightedSites4661Refute.lean` and `SeventeenChargeAngleRefutation.lean` formally prove both top-line theorems (`[propext, Classical.choice, Quot.sound]`).
- `support/experiment.py` and `support/experiment.log` independently verify the 568-site angle counterexample by exact rational arithmetic.
- `support/verification.md` records the theorem-to-Lean map and prior-art boundary.

## Build

```sh
tectonic build/source/main.tex --outdir build
cp build/main.pdf article.pdf
```

## Citation

```bibtex
@misc{fang2026squarepacking17,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {A Dual Fractional-Packing Obstruction to Weighted Point-Piercing Certificates for Packing 17 Unit Squares at Side $s = 4.661$ and Failure of the $0^\circ$--$45^\circ$ Angle Reduction},
  year   = {2026},
  note   = {Manuscript candidate, version 1.0 (Lean 4.36.0 TOP\_LINE\_COMPLETE)}
}
```
