# Verification Boundary — Exact Optimality of the HJSW Two-Periodic Fold Family

## Formalization Status: `TOP_LINE_COMPLETE`

Both top-line theorems of the manuscript are fully formalized in Lean 4.36.0 against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero `admit`, and zero custom axioms:

| Manuscript Result | Lean Module | Declaration | Axioms |
|---|---|---|---|
| Theorem 2.1 (Universal Upper Bound) | `lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/HjswFoldUpperBound.lean` | `Conjectures.NoThreeInLine.HjswFoldUpperBound` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.2 (Exact Attainment) | `lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/FoldOptimalityAttained.lean` | `Conjectures.NoThreeInLine.FoldOptimalityAttained` | `propext`, `Classical.choice`, `Quot.sound` |

## Prior-Art Boundary

- Hall, Jackson, Sudbery, and Wild (1975) established the lower-bound construction attaining $3(p-1)$ points on the $2p\times 2p$ grid.
- Targeted searches across arXiv, Google Scholar, and open no-three-in-line literature found no prior proof of the universal upper bound $\le 3(p-1)$ over all shifts $t\in\mathbb{F}_p$ and arbitrary per-fibre masks $R$ in the two-periodic hyperbola lift family.
- This is distinct from all six manuscripts in `ShakeCrane/Mathematics` (none of which study the no-three-in-line problem).

## Independent Computational Check

`support/experiment.py` independently verifies (1) exhaustive optimality $\max=12=3(5-1)$ across all $16^4=65{,}536$ masks for $p=5$ and all shifts $t\in\mathbb{F}_5$, and (2) validity and exact cardinality $3(p-1)$ of the deleted-corner construction for all odd primes $3\le p\le 31$.
