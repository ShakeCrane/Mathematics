# Proof Dependency Graph and Verification Record

## Verification Summary
- **Manuscript:** Sharp First-Crossing Radical Prefix Bounds and a 7/12 Top-Three Factor Product Inequality for Odd Perfect Numbers (version 1.1, authored by **Goldbach-proof-society**)
- **Top-line Lean formalization:** `TOP_LINE_COMPLETE` (all main theorems formalized and kernel-verified).
- **Lean toolchain:** `leanprover/lean4:v4.36.0` (`Lake 5.0.0`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- **Audit date:** 2026-12-09 (full 12-file `lake env lean` audit exited with code `0`, zero `sorry`, zero `admit`, zero custom axioms).
- **Computational verification:** Exact Python Fraction verification confirmed first-crossing radical prefixes for start = 5, 7, 11 strictly satisfy F_k(8/5) and F_k(3/2).

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4.36.0 Checked Declaration | Audited Axioms | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 2.1 (Five-Start Radical Prefix)** | Complete (see `article.pdf`) | `Conjectures.OddPerfect.BlueFiveStartRadicalPrefix` (`BlueFiveStartRadicalPrefix.lean`, 961 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.2 (Variable-Start Rough Radical Prefix)** | Complete (see `article.pdf`) | `Conjectures.OddPerfect.RoughStartRadicalPrefix` (`RoughStartRadicalPrefix.lean`, 950 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |
| **Theorem 2.3 (Top-Three Factor Bound (abc)^12 < (2n)^7)** | Complete (see `article.pdf`) | `Conjectures.OddPerfect.RedBEulerTopThreeProduct` (`RedBEulerTopThreeProduct.lean`, 531 lines) | `[propext, Classical.choice, Quot.sound]` | None (`TOP_LINE_COMPLETE`) |

## Recorded Lean 4.36.0 `#print axioms` Output

```text
'Conjectures.OddPerfect.BlueFiveStartRadicalPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.OddPerfect.RoughStartRadicalPrefix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Conjectures.OddPerfect.RedBEulerTopThreeProduct' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Upstream Provenance
Mined from `CGandGameEngineLearner/goldbach-proofs` (Odd Perfect Numbers desk, tasks `L-odd-perfect-blue-five-start-radical-prefix`, `L-odd-perfect-rough-start-radical-prefix`, `L-odd-perfect-red-b-euler-top-three-product`, Apache-2.0).
