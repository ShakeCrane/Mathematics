# Exact Symbol-Size Bounds for Pure Kleene Frege Proof Systems: A Mechanized Lean 4 Library of Deduction Combinators and Closed Derivations

Shaoxun Fang and AI Assistant — December 21, 2026

## Overview
A self-contained, fully mechanized Lean 4.36.0 library (`lean/PureKleeneFrege/`, 14 modules, 12 axiom-audited theorems, zero `sorry`, standard axioms only) establishing exact symbol-size upper bounds for a plain twelve-scheme Kleene Frege proof system with modus ponens as its sole inference rule.

**Honest scope:** This manuscript claims no new super-polynomial Frege lower bound and no separation of complexity classes. Its contribution is a machine-verified, exact-constant proof-complexity foundation in Lean 4.

## Files
- `article.pdf` — Compiled preprint PDF (`amsart`, `tectonic`)
- `build/source/main.tex` — LaTeX source
- `../../lean/PureKleeneFrege/` — Complete Lean 4.36.0 formalization & `AxiomAudit.lean`
- `support/lean.log` — Verbatim Lean 4.36.0 compilation & `#print axioms` audit log
- `support/experiment.py` & `support/experiment.log` — Independent Python finite bound & zero-sorry audit
- `support/verification.md` — Verification boundary statement
