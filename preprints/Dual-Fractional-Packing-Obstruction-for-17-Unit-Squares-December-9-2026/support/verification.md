# Verification Boundary — Dual Fractional-Packing Obstruction for 17 Unit Squares

## Formalization Status: `TOP_LINE_COMPLETE`

Both top-line theorems are completely formalized in Lean 4.36.0 against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero `admit`, and zero custom axioms:

| Manuscript Result | Lean Module | Declaration | Axioms |
|---|---|---|---|
| Theorem 2.1 (Obstruction at $s=4.661$) | `lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenWeightedSites4661Refute.lean` | `Conjectures.SquarePacking.SeventeenWeightedSites4661Refute` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.2 (Angle-Reduction Refutation) | `lean/auxiliary/Dual-Fractional-Packing-Obstruction-for-17-Unit-Squares-December-9-2026/SeventeenChargeAngleRefutation.lean` | `Conjectures.SquarePacking.SeventeenChargeAngleRefutation` | `propext`, `Classical.choice`, `Quot.sound` |

## Prior-Art Boundary

- Prior work on $n=17$ unit square packing gives upper bound $4.67553009\dots$ (Bidwell) and compound-charge lower bound $4.66044275$ (SquareMath R071).
- No prior paper establishes a machine-checked LP-dual fractional packing refuting all weighted single-point piercing certificates at $s=4.661$ or formally refutes the $0^\circ$--$45^\circ$ angle-reduction shortcut for arbitrary weighted site sets.
- Completely disjoint from all manuscripts in `ShakeCrane/Mathematics`.
