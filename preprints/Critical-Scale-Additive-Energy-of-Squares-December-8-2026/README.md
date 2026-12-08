# Critical-scale additive energy of short intervals of squares

Shaoxun Fang and AI Assistant — 8 December 2026

**Status: revised manuscript candidate, version 0.3.** Every theorem,
lemma, and proposition in the manuscript—Theorem 5.1 (dyadic mean-value
asymptotic and $O_\lambda(X)$ error term), Lemmas 2.1, 2.2, 3.1, 3.2,
and 4.1, vanishing below $\sqrt8$, positivity of $C(\lambda)$, and
Proposition 5.2 ($C^1$ regularity, derivative formula (5.2), and
first-threshold onset (5.3))—is formally verified in Lean 4
(`lean/CriticalScaleSquareEnergy`, 8 modules, 13 axiom-audited
declarations, zero `sorry`, standard axioms only). The manuscript has
not been independently peer reviewed.

## Main theorem

For fixed lambda>0, let
\[
A_n(\lambda)=\{j^2:n\le j\le n+\lfloor\lambda\sqrt n\rfloor\}.
\]
Writing E^*(A)=E_+(A)-2|A|^2+|A| for the nontrivial ordered additive
energy, the manuscript proves
\[
\sum_{X\le n<2X}E^*(A_n(\lambda))
=C(\lambda)X^{3/2}+O_\lambda(X),
\]
where
\[
C(\lambda)=\frac{16}{3}(2\sqrt2-1)
\sum_{1\le k<\lambda^2/8}
\left(\sum_{d\mid2k}\frac{\varphi(d)}d\right)
\left(
\lambda\operatorname{arcosh}\frac{\lambda}{\sqrt{8k}}
-\sqrt{\lambda^2-8k}
\right).
\]
The excess vanishes identically for lambda<=sqrt(8), and the
coefficient is positive for lambda>sqrt(8). The threshold sqrt(8)
is already known from the square Sidon literature; the proposed
contribution is the explicit dyadic mean-energy law and its error term.

## Verification boundary

- build/source/main.tex is the authoritative LaTeX source.
- support/experiment.py gives exact finite-window counts and numerical
  displays of the main coefficient.
- support/experiment.log is regenerated from the script; the exact
  counts at X=10^5 were corrected in version 0.2.
- support/parametrization_check.py independently compares direct
  ordered-energy enumeration with the exact collision parametrization
  for 800 small test cases.
- support/verification.md records the mathematical and computational
  verification boundary.
- `lean/CriticalScaleSquareEnergy/` contains the full Lean 4
  formalization of every theorem, lemma, and proposition in the
  manuscript (Theorem 5.1, Lemmas 2.1–4.1, and Proposition 5.2; Lean
  4.36.0, Mathlib `fc4f59e5`, 8 modules, 13 axiom-audited declarations),
  with axiom-audit output archived in `support/lean.log`.
- The PDF article.pdf is a rendered copy of the current source; PDF
  compilation is not mathematical verification.

## Build

From build/source/, run two passes:

    pdflatex -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -interaction=nonstopmode -halt-on-error main.tex

After successful compilation, the reviewed PDF is stored as
article.pdf in this manuscript directory.

## Citation

    @misc{fang2026criticalenergy,
      author = {Fang, Shaoxun and {AI Assistant}},
      title  = {Critical-Scale Additive Energy of Short Intervals of Squares},
      year   = {2026},
      note   = {Revised manuscript candidate, version 0.3 (Lean 4 top-line formalized)},
      url    = {https://github.com/ShakeCrane/Mathematics/tree/main/preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026}
    }
