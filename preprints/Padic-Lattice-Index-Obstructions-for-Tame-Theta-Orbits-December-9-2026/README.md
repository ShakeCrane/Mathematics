# Exact $p$-adic lattice-index obstructions for tame root orbits and three-slot theta witnesses

Shaoxun Fang and AI Assistant — 9 December 2026

**Status: manuscript candidate, version 1.0 (`TOP_LINE_COMPLETE` in Lean 4.36.0).** All three main theorems—the exact tame root-orbit index $p^{e(e-1)(t+1)/2}$, the seven-ramified theta-orbit deficit sandwich $p^{21t}\le [W:C_\Theta]\le p^{21t+3}$, and the deep-Tate three-witness lattice index $p^{3(e-2)t}$—are completely formalized in Lean 4.36.0 with Mathlib (`fc4f59e5`) and audited against standard axioms only. The manuscript has not been independently peer reviewed.

## Main theorems

Over any complete ultrametric characteristic-zero extension $K/\mathbb{Q}_p$ with uniformizer $\pi$ ($\pi^e=p\eta$, $e<p$), Tate depth $r=p^t\alpha\pi$, and ambient ball $W=r\mathcal{O}_K$:

1. **Exact tame root-orbit index (`Conjectures.JoshiAbc.RedTeamTameRootOrbitIndex`):** $[W:C]=p^{e(e-1)(t+1)/2}$ for $C=\sum_{j=0}^{e-1}\mathbb{Z}_p\,\tau_p(\zeta^j r)$.
2. **Seven-ramified theta-orbit deficit sandwich (`Conjectures.JoshiAbc.RedTeamTameThetaOrbitDeficit`):** For $e=7<p$ and $q=r^{14}$, $p^{21t}\le [W:C_\Theta]\le p^{21t+3}$ for the span of the full root orbit and two genuine Jacobi theta-ratio orbits.
3. **Deep-Tate three-witness lattice index (`Conjectures.JoshiAbc.DeepThetaWitnessIndex`):** For $e\ge 3<p$ and $L=r^4\mathcal{O}_K$, the three explicit theta witnesses have exact index $p^{3(e-2)t}$ in $W/L$, together with a general covering bound for any three witnesses.

## Provenance and verification boundary

- Mined and verified from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0; tasks `L-joshi-abc-red-team-tame-root-orbit-index`, `L-joshi-abc-red-team-tame-theta-orbit-deficit`, `L-joshi-abc-deep-theta-witness-index`).
- `build/source/main.tex` is the authoritative LaTeX source; `article.pdf` is compiled directly from it via Tectonic.
- `lean/auxiliary/Padic-Lattice-Index-Obstructions-for-Tame-Theta-Orbits-December-9-2026/` contains all three self-contained Lean 4.36.0 proofs (`[propext, Classical.choice, Quot.sound]`).
- `support/verification.md` records the theorem-to-Lean map and prior-art boundary.

## Build

```sh
tectonic build/source/main.tex --outdir build
cp build/main.pdf article.pdf
```

## Citation

```bibtex
@misc{fang2026padictheta,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Exact $p$-adic Lattice-Index Obstructions for Tame Root Orbits and Three-Slot Theta Witnesses in Arithmetic Teichm\"uller Models},
  year   = {2026},
  note   = {Manuscript candidate, version 1.0 (Lean 4.36.0 TOP\_LINE\_COMPLETE)}
}
```
