# Verification boundary — Family 004

**Manuscript version:** 0.3

**Status:** 100% Lean 4 formalization of the manuscript verified
(Theorem 5.1, Lemmas 2.1–4.1, and Proposition 5.2; 8 modules, 13
axiom-audited declarations, zero `sorry`, standard axioms only);
finite exact checks reproduced; no independent human peer review.

## Mathematical proof and Lean 4 formalization scope

The revised source in `build/source/main.tex` supplies complete paper proofs,
and `lean/CriticalScaleSquareEnergy/` (Lean 4.36.0, Mathlib `fc4f59e5`)
formally verifies every theorem, lemma, and proposition in the paper:

- `Defs.lean`: definitions and trivial-quadruple count (`card_trivial_quadruples`,
  `nontrivialEnergy_eq_card_nontrivial`);
- `Parametrization.lean`: Lemmas 2.1 and 2.2 (`param_forward`, `param_converse`,
  `exact_energy_count`, `vanishing_below_threshold`);
- `CRTDensity.lean`: Lemma 3.1 Eq. (3.1) (`card_zero_product_pairs`);
- `Integral.lean`: Lemma 4.1 (`main_integral_eval`);
- `LatticeSum.lean`: Lemma 3.1 Eq. (3.2) (`riemann_sum_lipschitz`,
  `lattice_sum_bound`);
- `WindowApprox.lean`: Lemma 3.2 Eq. (3.3) (`windowCount_middle_approx`,
  `endpoint_strip_card`, `window_count_asymptotic`);
- `MainTheorem.lean`: Theorem 5.1 (`main_asymptotic`) and positivity
  characterization (`mainConstant_pos_iff`);
- `Regularity.lean`: Proposition 5.2 (`mainConstant_hasDerivAt` for Eq. (5.2),
  `mainConstantDeriv_continuousOn` for $C^1$ regularity on $(0,\infty)$, and
  `mainConstant_onset` for Eq. (5.3)).

All 13 `#print axioms` declarations across `MainTheorem.lean` (10) and
`Regularity.lean` (3) (archived in `support/lean.log`) depend strictly on
`{propext, Classical.choice, Quot.sound}` with zero `sorryAx` and zero custom
axioms.

## Reproducible computations

- experiment.py enumerates the finite parameter pairs and windows.
  Divisibility, integer square roots, and interval membership are decided
  with integer arithmetic; floating point is used only to display
  C(lambda) and normalized ratios.
- experiment.log was regenerated directly from experiment.py.
  The exact X=10^5 energy counts are:
  - lambda=3: 17,688,472;
  - lambda=4: 319,575,236;
  - lambda=5: 1,086,014,060;
  - lambda=6: 2,600,419,908.
- parametrization_check.py independently computes the ordered additive
  energy by direct pair-sum enumeration and compares it with the
  (k,u,v) parametrization for lambda=1,...,8 and n=1,...,100.
  All 800 comparisons pass.

These finite checks support the exact counting identity in tested ranges.
They do not prove the asymptotic or its O_lambda(X) error.

## Prior-art boundary

The public sources checked for this revision include:

- Garaev–Garayev–Konyagin (2026), Theorems 2.1 and 2.3, for the sharp
  square Sidon threshold;
- Gabdullin (2024), for L^4 bounds for trigonometric polynomials with
  square frequencies in short intervals;
- Cilleruelo–Córdoba (1992), for the related lattice-point and
  trigonometric-polynomial framework;
- Bloom–Chow–Gafni–Walker (2018), for the global additive-energy and
  metric-Poissonian framework, distinguished from the local moving-window
  mean studied here.

The manuscript claims the dyadic mean-value formula and its explicit
coefficient, not a new Sidon threshold. The priority search is not
claimed to be exhaustive across all subscription databases.
