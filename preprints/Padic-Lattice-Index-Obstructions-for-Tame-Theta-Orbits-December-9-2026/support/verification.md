# Verification Boundary — $p$-adic Lattice-Index Obstructions for Tame Theta Orbits

## Formalization Status: `TOP_LINE_COMPLETE`

All three top-line theorems are completely formalized in Lean 4.36.0 against Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry`, zero `admit`, and zero custom axioms:

| Manuscript Result | Lean Module | Declaration | Axioms |
|---|---|---|---|
| Theorem 2.1 (Exact Tame Root-Orbit Index) | `lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameRootOrbitIndex.lean` | `Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.2 (Seven-Ramified Theta-Orbit Deficit) | `lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/RedTeamTameThetaOrbitDeficit.lean` | `Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2.3 (Deep-Tate Three-Witness Index) | `lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/DeepThetaWitnessIndex.lean` | `Conjectures.JoshiAbc.DeepThetaWitnessIndex` | `propext`, `Classical.choice`, `Quot.sound` |

## Prior-Art Boundary

- Prior literature includes Scholze--Stix (2018) on Mochizuki's IUT and Joshi's arithmetic Teichmüller preprints (2023--2026).
- No prior published paper derives or machine-checks these exact $p$-adic lattice indices ($p^{e(e-1)(t+1)/2}$, $p^{21t}\le [W:C_\Theta]\le p^{21t+3}$, $p^{3(e-2)t}$).
- Completely disjoint from all manuscripts in `ShakeCrane/Mathematics`.
