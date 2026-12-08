# Verification Boundary — Radical Prefix and Top-Three Factor Bounds for Odd Perfect Numbers

## Formalization Status: `TOP_LINE_COMPLETE`

All three top-line theorems are completely formalized in Lean 4.36.0 against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero `admit`, and zero custom axioms:

| Manuscript Result | Lean Module | Declaration | Axioms |
|---|---|---|---|
| Theorem 2.1 (Five-Start Radical Prefix) | `lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/BlueFiveStartRadicalPrefix.lean` | `Conjectures.OddPerfect.BlueFiveStartRadicalPrefix` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.2 (Rough-Start Radical Prefix) | `lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RoughStartRadicalPrefix.lean` | `Conjectures.OddPerfect.RoughStartRadicalPrefix` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.3 (Top-Three Factor Bound) | `lean/auxiliary/Sharp-Radical-Prefix-and-Top-Three-Factor-Bounds-for-Odd-Perfect-Numbers-December-9-2026/RedBEulerTopThreeProduct.lean` | `Conjectures.OddPerfect.RedBEulerTopThreeProduct` | `propext`, `Classical.choice`, `Quot.sound` |

## Prior-Art Boundary

- Prior literature includes Dickson (1913), Nielsen (2003), and Stone's first-crossing radical bounds.
- No prior published paper proves the sharpened $F_k(8/5)$ / $F_k(3/2)$ rough-start envelopes or the strict $(abc)^{12}<(2n)^7$ bound in Lean 4.
- Completely disjoint from all manuscripts in `ShakeCrane/Mathematics`.
