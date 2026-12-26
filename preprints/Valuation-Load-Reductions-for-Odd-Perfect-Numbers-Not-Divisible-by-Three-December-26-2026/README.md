# Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three

Shaoxun Fang and AI Assistant · Westlake University

Family 009 · Version 1.1 · 26 December 2026 · Unreviewed repository preprint

## Results

For an odd perfect number $N$ with $3\nmid N$, four exact squares (at $5,11,2801,17351$) force $41\nmid N$ and $v_{21787}(N)\ge6$. The general bound $11\omega(N)\le4\Omega(N)+8$ remains open. Theorem 5.1(4) uses the abundance of a nine-prime divisor and needs no bound on any other exponent.

Theorem 2.2 gives sufficient conditions for the target. Theorems 3.1 and 4.1 specify their additional counting hypotheses. In the zero branch the reduced size of at least 136 is assumed. The two lower bounds 53 and 85 are sharp for that integer model. Theorems 5.2 and 5.3 require a host identity and separate numerical assumptions. The [verification record](support/verification.md) details the relation to earlier factor chains and the limits of the formalization.

## Files and checks

- [Article](article.pdf) (8 A4 pages), [LaTeX](build/source/main.tex), [BibTeX](citation.bib) and [submission guide](../../submission/Valuation-Load-Reductions-for-Odd-Perfect-Numbers-Not-Divisible-by-Three/submission-guide.md).
- [Lean library](../../lean/RedBValuationLoad.lean), [audit](../../lean/RedBValuationLoad/AxiomAudit.lean) and [build log](support/lean.log). Lean 4.36.0 checks all 8 numbered results under their stated hypotheses. The audit covers 43 public lemmas and theorems across 8 proof modules, using only standard axioms.
- [Finite checks](support/experiment.py) and [output](support/experiment.log) for the factorizations, two abundance certificates, residue classes, counting examples and comparison tables.

The manuscript and documentation use [CC BY 4.0](../../LICENSE-CC-BY-4.0). The Lean and Python code use [Apache-2.0](../../LICENSE-APACHE).
