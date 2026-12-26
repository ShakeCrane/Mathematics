# Valuation-Load Reductions for Odd Perfect Numbers Not Divisible by Three

**Authors:** Shaoxun Fang and AI Assistant (Westlake University)  
**Date:** 26 December 2026  
**Family:** 009  
**MSC (2020):** Primary 11A25; Secondary 11Y99, 68V20

## Summary

This preprint develops a modular, Lean 4.36.0 machine-checked reduction framework toward the linear prime-factor bound

$$11\,\omega(N) \le 4\,\Omega(N) + 8 \quad\Longleftrightarrow\quad \Omega(N) \ge \tfrac{11}{4}\omega(N) - 2$$

for odd perfect numbers $N$ not divisible by $3$, strictly above the best published bound $\Omega(N) \ge \frac{51}{19}\omega(N) - \frac{46}{19}$ (Clayton and Hansen, 2023). The unconditional inequality and the existence of odd perfect numbers remain open; every numbered lemma, proposition, and theorem in this manuscript is completely verified in `lean/RedBValuationLoad/` with zero `sorry`, zero `native_decide`, and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Files

- `article.pdf` — Compiled 7-page A4 PDF (built with Tectonic 0.17.0).
- `build/source/main.tex` — Complete LaTeX source (`amsart`).
- `citation.bib` — BibTeX citation entry.
- `support/experiment.py` & `support/experiment.log` — Independent Python verification of all factorizations, abundance ratios, congruences, exponential host bounds, and literature comparisons.
- `support/lean.log` — Full `lake build RedBValuationLoad` and `RedBValuationLoad/AxiomAudit.lean` verification log.
- `support/verification.md` — Concise verification checklist and scope boundary.

## License

Dual-licensed under CC BY 4.0 (manuscript) and Apache-2.0 (Lean 4 and Python verification code); see the repository root `LICENSE*` files.
