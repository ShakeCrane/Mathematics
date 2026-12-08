# Exact $n$-column minimal slice protocols and two-orbit cyclic detectors at one-third density

Shaoxun Fang and AI Assistant — 9 December 2026

**Status: manuscript candidate, version 1.0 (`TOP_LINE_COMPLETE` in Lean 4.36.0).** Both main theorems—the exact $n$-column minimal slice protocol and the two-orbit cyclic full detector for all sufficiently large $k$ ($n=3k+1$)—are completely formalized in Lean 4.36.0 with Mathlib (`fc4f59e5`) and audited against standard axioms only. The manuscript has not been independently peer reviewed.

## Main theorems

For all sufficiently large $k$ and $n=3k+1$:

1. **Exact $n$-column minimal slice protocol (`Conjectures.LogRank.MinimalSliceProtocol`):** There exists a family $Y\subseteq\binom{[n]}{k}$ of exact cardinality $|Y|=n$ that detects every interior row ($2\le |A|\le n-2$), forces affine uniqueness on the entire $k$-slice, and yields a deterministic $(\operatorname{rank}(M)+1)$-message protocol for every shifted-intersection $\{0,1\}$-matrix $M_{i,B}=|A_i\cap B|-a$ on $Y$.
2. **Two-orbit cyclic full detector (`Conjectures.LogRank.TwoOrbitFullDetector`):** There exists a single $k$-subset $S\subseteq\mathbb{Z}/n\mathbb{Z}$ such that $\operatorname{orbit}(I)\cup\operatorname{orbit}(S)$ detects every interior row, proved via a self-contained Spencer discrepancy + Rudin--Shapiro + Fejér smoothing + probabilistic perturbation pipeline.

## Provenance and verification boundary

- Mined and verified from `CGandGameEngineLearner/goldbach-proofs` (Apache-2.0; tasks `L-log-rank-minimal-slice-protocol` and `L-log-rank-two-orbit-full-detector`). The rank-sized protocol sub-lemma credits Hou Muyang's PR #88 (`94de74a4`, Apache-2.0).
- `build/source/main.tex` is the authoritative LaTeX source; `article.pdf` is compiled directly from it via Tectonic.
- `lean/auxiliary/Minimal-Slice-Protocols-and-Two-Orbit-Cyclic-Detectors-December-9-2026/MinimalSliceProtocol.lean` (1,600 lines) and `TwoOrbitFullDetector.lean` (7,562 lines) formally prove both top-line theorems (`[propext, Classical.choice, Quot.sound]`).
- `support/verification.md` records the theorem-to-Lean map and prior-art boundary.

## Build

```sh
tectonic build/source/main.tex --outdir build
cp build/main.pdf article.pdf
```

## Citation

```bibtex
@misc{fang2026minimalslice,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Exact $n$-Column Minimal Slice Protocols and Two-Orbit Cyclic Full Detectors at One-Third Density},
  year   = {2026},
  note   = {Manuscript candidate, version 1.0 (Lean 4.36.0 TOP\_LINE\_COMPLETE)}
}
```
