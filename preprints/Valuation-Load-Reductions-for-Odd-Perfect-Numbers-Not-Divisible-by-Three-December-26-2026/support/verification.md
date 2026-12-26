# Verification Summary — Family 009

## Lean 4.36.0 Formalization

- Library: `lean/RedBValuationLoad/` (7 modules, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`).
- Build command: `lake build RedBValuationLoad` (`EXIT_BUILD=0`, 18,266 jobs).
- Axiom audit: `lake env lean RedBValuationLoad/AxiomAudit.lean` (`EXIT_AUDIT=0`).
- Result: All 20 audited declarations depend strictly on standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- Full log: `support/lean.log`.

## Independent Python Verification

- Script: `support/experiment.py`
- Log: `support/experiment.log` (`ALL CHECKS PASSED.`)
- Verified facts:
  - $\sigma(911^2) = 830833$ (prime)
  - $\sigma(2801^2) = 37 \cdot 43 \cdot 4933$
  - $\sigma(17351^2) = 13 \cdot 1063 \cdot 21787$
  - $\sigma(21787^4) = 41 \cdot 491 \cdot 67231 \cdot 166484861$
  - $\{U_{12}, S_{5,41}\}$ abundance lower bound ($q = 13$) = `2.0333442519 > 2`
  - Allowed $q \bmod 120$ for $v_q = 9, 5 \nmid \sigma(q)$: `{73, 97}`
  - Exponential host lower bound for $|B|=8$: $2 \cdot 71^4 = 50{,}823{,}362$
  - Slope and intercept comparison against Zelinsky (2018) and Clayton–Hansen (2023)

## LaTeX Compilation

- Compiler: Tectonic 0.17.0
- Source: `build/source/main.tex`
- Output: `article.pdf` (7 pages, A4, 0 compilation errors, 0 undefined references)

## Open Boundary

- The unconditional inequality $11\,\omega(N) \le 4\,\Omega(N) + 8$ and the existence of odd perfect numbers remain **open**.
- Every lemma, proposition, and theorem explicitly stated in Sections 2–5 is fully machine-checked in Lean 4.36.0.
