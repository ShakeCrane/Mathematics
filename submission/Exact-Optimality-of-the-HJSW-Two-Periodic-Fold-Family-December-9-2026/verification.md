# Proof Dependency Graph and Verification Record

## Verification Summary
- **Manuscript:** Exact Optimality of 3(p-1) for the Hall--Jackson--Sudbery--Wild Two-Periodic Fold Family in the No-Three-in-Line Problem (version 1.1, authored by **Goldbach-proof-society**)
- **Top-line Lean formalization:** `TOP_LINE_COMPLETE` (all main theorems formalized and kernel-verified).
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`Lake 5.0.0`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Audit date:** 2026-12-09 (full 12-file `lake env lean` audit exited with code `0`, zero `sorry`, zero `admit`, zero custom axioms).
- **Computational verification:** Verified exact attainment for all 10 odd primes p <= 31 and exhaustively checked all 5 * 16^4 masks at p = 5 (max = 12 = 3*(5-1)).

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4.36.0 Checked Declaration | Audited Axioms | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 2.1 (Universal Upper Bound)** | Complete (see `article.pdf`) | `Conjectures.NoThreeInLine.HjswFoldUpperBound` (`HjswFoldUpperBound.lean`, 252 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.2 (Exact Attainment)** | Complete (see `article.pdf`) | `Conjectures.NoThreeInLine.FoldOptimalityAttained` (`FoldOptimalityAttained.lean`, 722 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |

## Recorded Lean 4.36.0 `#print axioms` Output

```text
'Conjectures.NoThreeInLine.HjswFoldUpperBound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.NoThreeInLine.FoldOptimalityAttained' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Upstream Provenance
Mined from `CGandGameEngineLearner/goldbach-proofs` (No-Three-in-Line desk, tasks `L-no-three-in-line-hjsw-fold-upper-bound`, `L-no-three-in-line-fold-optimality-attained`, Apache-2.0).
