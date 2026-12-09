# Submission Metadata

- **Final Title:** Critical-Scale Additive Energy of Short Intervals of Squares
- **Version:** 0.3 (2026-12-08)
- **Public Repository Credit Line:** Shaoxun Fang and AI Assistant
- **Human Accountable Author (for venues restricting AI co-authorship):** Shaoxun Fang (human review and final sign-off required prior to submission to arXiv or journals)
- **Recommended Primary Venue:** alphaXiv AI Track (`https://www.alphaxiv.org/docs/submission-policy`); secondary candidates after human sign-off: arXiv (`math.NT`) / short-note number theory journal (*Integers*, *J. Number Theory*, *Bull. Aust. Math. Soc.*)
- **Recommended Subject Classification:**
  - MSC 2020: Primary `11B30` (Arithmetic combinatorics; higher degree uniformity); Secondary `11B13` (Additive bases, including sumsets), `11N37` (Asymptotic results on arithmetic functions), `11P21` (Lattice points in specified regions)
  - arXiv / alphaXiv Category: `math.NT` (Number Theory); cross-list `math.CO` (Combinatorics)
- **Keywords:** additive energy, squares in short intervals, Sidon threshold, dyadic mean value, divisor sum, lattice points, Chinese Remainder Theorem, Lean 4 formalization
- **GitHub Repository:** `https://github.com/ShakeCrane/Mathematics`
- **Manuscript Directory:** `preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/`
- **Lean 4 Proof Library:** `lean/CriticalScaleSquareEnergy/` (Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Verification Status:**
  - **Lean 4 formalization (100% of manuscript):** All theorems, lemmas, and propositions (Theorem 5.1, Lemmas 2.1, 2.2, 3.1, 3.2, and 4.1, vanishing below $\sqrt8$, positivity of $C(\lambda)$, and Proposition 5.2) are formally verified across 8 modules with 13 axiom-audited declarations, zero `sorry`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Axiom-audit log archived in `support/lean.log`. `top_line_formalized: 1`.
  - **Paper proofs:** Audited line-by-line against the Lean 4 development and independent prior-art search; no fatal or major errors identified. Independent human mathematical peer review pending.
  - **Exact Python verification:** `support/parametrization_check.py` (800/800 exact comparisons PASS) and `support/experiment.py` (exact integer-arithmetic dyadic counts at $X=10^4, 10^5$ matching `support/experiment.log`).
- **License:** Manuscript text, LaTeX source, and PDF are licensed under **CC BY 4.0** (`SPDX-License-Identifier: CC-BY-4.0`); the Lean 4 formalization (`lean/CriticalScaleSquareEnergy/`) and Python verification scripts are licensed under **Apache-2.0** (`SPDX-License-Identifier: Apache-2.0`). See repository root `LICENSE` for full dual-license terms and third-party/community attribution rules. (Note: CC BY 4.0 is irrevocable once posted on alphaXiv/arXiv; confirm target journal compatibility before any later journal submission.)

- **Related Prior Literature:**
  - Cilleruelo & Córdoba (1992), *Proc. Amer. Math. Soc.* 115(4), 899–905
  - Cilleruelo & Granville (2007), *CRM Proc. Lecture Notes* 43, 241–262 (`arXiv:math/0608109`)
  - Bloom, Chow, Gafni & Walker (2018), *Mathematika* 64(3), 679–700 (`doi:10.1112/S0025579318000207`, `arXiv:1709.02634`)
  - Gabdullin (2024), *J. Fourier Anal. Appl.* 30(1), Paper No. 2 (`doi:10.1007/s00041-023-10064-w`, `arXiv:2205.13611`)
  - Garaev, Garayev & Konyagin (2026), *Analysis Mathematica* 52(3), 949–970 (`doi:10.1007/s10476-026-00184-y`, `arXiv:2602.08807`)
