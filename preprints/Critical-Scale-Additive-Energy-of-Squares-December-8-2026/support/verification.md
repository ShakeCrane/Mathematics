# Verification boundary — Family 004

**Manuscript version:** 0.2

**Status:** revised paper proof; finite exact checks reproduced; no Lean
top-line formalization and no independent human peer review.

## Mathematical proof scope

The revised source in build/source/main.tex supplies paper proofs of:

- the exact collision parametrization and the ordered-energy multiplicity;
- the residue-class density for q dividing uv;
- the compact-support / piecewise-Lipschitz lattice-sum estimate;
- the two endpoint-strip estimates in the window-count approximation;
- the uniform O_lambda(1) approximation to the number of admissible
  window starts for a fixed parameter pair;
- the integral evaluation and the main dyadic mean-value theorem;
- the C^1 regularity and first-threshold onset of C(lambda).

The asymptotic lattice-point argument is a paper proof, not a Lean proof.
The repository contains no Lean declaration for this manuscript.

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
