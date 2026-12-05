# Submission Metadata

- **Final Title:** Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series
- **Version:** 0.3.1 (2026-12-05)
- **Public Repository Credit Line:** Shaoxun Fang And AI Assistant
- **Human Accountable Author (for venues restricting AI co-authorship):** Shaoxun Fang (human review and final sign-off required prior to submission to arXiv or journals)
- **Recommended Primary Venue:** alphaXiv AI Track (`https://www.alphaxiv.org/docs/submission-policy`)
- **Recommended Subject Classification:**
  - MSC 2020: Primary `11P32` (Goldbach-type theorems; other additive questions involving primes); Secondary `11N37` (Asymptotic results on arithmetic functions), `11K65` (Arithmetic functions in probabilistic number theory)
  - arXiv / alphaXiv Category: `math.NT` (Number Theory); cross-list `math.PR` (Probability)
- **Keywords:** Goldbach singular series, multiplicative Ramanujan expansion, window variance, random squarefree modulus, profinite group, atomless limiting distribution, range gap
- **GitHub Repository:** `https://github.com/ShakeCrane/Mathematics`
- **Manuscript Directory:** `preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/`
- **Verification Status:**
  - Paper proofs: audited in two independent passes (author pass + adversarial referee pass); no fatal errors identified. Independent human mathematical peer review pending.
  - Exact Python verification (`support/experiment.py`): PASS (standard library only, exact integer/rational arithmetic, zero float decisions, includes secondary range-gap certificate at `P_17 = 255255`, `y = 10000`).
  - Auxiliary Lean 4 formalization (`WindowVariance.lean`): 17 checked declarations + 1 supporting lemma, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), `top_line_formalized: 0`.
- **License (User Decision Required Before Upload):** No additional license has been selected. alphaXiv's default hosting grant is non-exclusive, perpetual and irrevocable while authors retain copyright. Optional CC BY 4.0 (and other listed CC licenses) applies to that version and cannot be revoked; choose it only after deciding that broad reuse is intended. Check the target journal's policy before any later journal submission.

- **Related Prior Literature:**
  - Friedlander & Goldston (1995), *Illinois J. Math.* 39, 158–180 (`doi:10.1215/ijm/1255986635`)
  - Languasco (1998), *Acta Arith.* 83, 171–179 (`EuDML:207113`)
  - Gadiyar & Padma (1999), *Physica A* 269, 503–510 (`doi:10.1016/S0378-4371(99)00171-5`)
  - Montgomery & Soundararajan (2004), *Commun. Math. Phys.* 252, 589–617 (`arXiv:math/0409258`)
  - Goldston, Hunts & Ngotiaoco (2017), *Funct. Approx. Comment. Math.* 56, 117–141 (`arXiv:1409.2151`)
  - Goldston & Suriajaya (2021), *J. Number Theory* 227, 144–157 (`doi:10.1016/j.jnt.2021.03.004`)
