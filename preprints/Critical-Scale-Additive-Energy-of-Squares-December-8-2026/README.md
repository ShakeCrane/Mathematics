# Critical-scale additive energy of short intervals of squares

Shaoxun Fang and AI Assistant — 8 December 2026

**Status: unreviewed manuscript candidate, version 0.1.** The main asymptotic and its error term are paper proofs only. Independent proof review and a comprehensive priority search are pending.

## Main claim

For fixed \(\lambda>0\), let
\[
A_n(\lambda)=\{j^2:n\le j\le n+\lfloor\lambda\sqrt n\rfloor\}.
\]
Writing \(E^*(A)=E_+(A)-2|A|^2+|A|\) for the nontrivial ordered additive energy, the manuscript claims
\[
\sum_{X\le n<2X}E^*(A_n(\lambda))
=C(\lambda)X^{3/2}+O_\lambda(X),
\]
with an explicit finite divisor-sum expression for \(C(\lambda)\). The claimed onset is \(\lambda=\sqrt8\): the excess is zero at or below the threshold and the leading coefficient is positive above it.

The manuscript does **not** claim a new square Sidon threshold. Its proposed contribution is the mean-energy asymptotic above the threshold.

## Verification boundary

- The collision parametrization, CRT density, lattice-sum passage, integral evaluation, and asymptotic are supplied as a paper proof; they have not been independently audited.
- `support/experiment.py` enumerates finite parameter pairs and windows using integer arithmetic for the combinatorial decisions. Floating point is used to display the transcendental coefficient and normalized ratios.
- `support/experiment.log` is the archived output for selected \(\lambda\) and \(X\). It is a consistency check, not a proof of the asymptotic or the \(O_\lambda(X)\) error.
- No top-line Lean formalization is included.
- No independent human review or comprehensive priority search has been completed.
- No PDF is included in version 0.3.2; `build/source/main.tex` is the authoritative draft.

## Build

From `build/source/`, run two passes:

```sh
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

A generated PDF should only be copied to `article.pdf` after visual inspection and a successful build.

## Citation

```bibtex
@misc{fang2026criticalenergy,
  author = {Fang, Shaoxun and {AI Assistant}},
  title  = {Critical-Scale Additive Energy of Short Intervals of Squares},
  year   = {2026},
  note   = {Unreviewed manuscript candidate, version 0.1},
  url    = {https://github.com/ShakeCrane/Mathematics/tree/main/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026}
}
```
