# Exact optimality of $3(p-1)$ for the HJSW two-periodic fold family

Shaoxun Fang and AI Assistant — 9 December 2026

**Status: manuscript candidate, version 1.0 (`TOP_LINE_COMPLETE` in Lean 4.36.0).** Both main theorems—the universal upper bound $\le 3(p-1)$ over all shifts $t\in\mathbb{F}_p$ and all masks $R$, and exact attainment $= 3(p-1)$ for every odd prime $p$—are completely formalized in Lean 4.36.0 with Mathlib (`fc4f59e5`) and audited against standard axioms only. The manuscript has not been independently peer reviewed.

## Main theorems

For any odd prime $p$, shift $t\in\mathbb{F}_p$, and mask $R:\mathbb{F}_p^\times\to\mathcal{P}(\{0,1\}^2)$, let
\[
S(t,R)=\bigcup_{x\in\mathbb{F}_p^\times}\bigl\{(\operatorname{val}(x+t)+ip,\;\operatorname{val}(x^{-1})+jp):(i,j)\in R(x)\bigr\}.
\]

1. **Universal upper bound (`Conjectures.NoThreeInLine.HjswFoldUpperBound`):** If $S(t,R)$ has no three collinear points, then $\sum_{x\in\mathbb{F}_p^\times}|R(x)|\le 3(p-1)$.
2. **Exact attainment (`Conjectures.NoThreeInLine.FoldOptimalityAttained`):** For $t_0=(p-1)/2\bmod p$ and the deleted-corner mask $R_0(x)=\{0,1\}^2\setminus\{(\mathbf{1}_{\operatorname{val}(x)>(p-1)/2},\mathbf{1}_{\operatorname{val}(x^{-1})\le(p-1)/2})\}$, $S(t_0,R_0)$ has no three collinear points and cardinality $3(p-1)$.

## Provenance and verification boundary

- Mined and verified from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0; tasks `L-no-three-in-line-hjsw-fold-upper-bound` and `L-no-three-in-line-fold-optimality-attained`).
- `build/source/main.tex` is the authoritative LaTeX source; `article.pdf` is compiled directly from it via Tectonic.
- `lean/auxiliary/Exact-Optimality-of-the-HJSW-Two-Periodic-Fold-Family-December-9-2026/HjswFoldUpperBound.lean` and `FoldOptimalityAttained.lean` formally prove both top-line theorems (`#print axioms` prints only `[propext, Classical.choice, Quot.sound]`).
- `support/experiment.py` and `support/experiment.log` provide independent finite verification for odd primes $p\le 31$ and exhaustive mask search at $p=5$.
- `support/verification.md` records the theorem-to-Lean map and prior-art boundary.

## Build

```sh
tectonic build/source/main.tex --outdir build
cp build/main.pdf article.pdf
```

## Citation

```bibtex
@misc{fang2026hjswfold,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Exact Optimality of $3(p-1)$ for the Hall--Jackson--Sudbery--Wild Two-Periodic Fold Family in the No-Three-in-Line Problem},
  year   = {2026},
  note   = {Manuscript candidate, version 1.0 (Lean 4.36.0 TOP\_LINE\_COMPLETE)}
}
```
