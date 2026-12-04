# Proof Dependency Graph and Verification Record

## Verification Summary
- **Top-line Lean formalization:** `top_line_formalized: 0` (infinite analytic limits, weak convergence on $\Omega_{\mathcal{P}}$, and top-line theorems are paper proofs).
- **Auxiliary Lean 4.36.0 formalization:** 17 checked declarations + 1 supporting lemma in `lean/auxiliary/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/WindowVariance.lean`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`.
- **Exact Python verification:** `support/experiment.py` (standard library only, exact integer and rational arithmetic, zero floating-point decisions) — PASS.

## Theorem-to-Artifact Dependency Map

| Paper Result | Paper Proof | Lean 4 Checked Ingredients | Exact Python Certificate / Test | Remaining Unformalized Obligations |
|---|---|---|---|---|
| **Theorem 4.1** (Exact variance & random modulus) | Complete (Section 5) | `crt_pair_card`, `crt_count_covariance`, `covariance_scaling`, `local_gcd_probability`, `general_local_identities`, `bernoulli_period_variance` | 1278 finite-product windows + 134 direct period checks + signed $\alpha$ check ($P=105$, $H=1\dots 24$) | Uniform $L^2$ truncation tail, $T\to\infty$ limit, infinite Möbius sum interchange |
| **Theorem 4.2** (Sharp extrema, mean, rate) | Complete (Section 5) | `odd_residue_gap`, `odd_residue_gap_eq`, `simultaneous_residue`, `weighted_gap_bound`, `local_factor`, `period_kernel_sum` (+ `sum_cast_range`) | Exact maximizers at $P=3,15,105,1155$; $10^{24}$-scaled enclosure of $M=(K-1)/4$ | Dominated convergence on infinite primorial sequence, integral tail bound |
| **Theorem 4.3** (Weak limit & atomlessness) | Complete (Section 6) | `sqrt_sub_le_sqrt_sub`, `quadratic_fiber_width` | — | Profinite extension on $\Omega_{\mathcal{P}}$, CRT progression residue bijection, Fubini integration |
| **Theorem 4.4** (Three-band range separation) | Complete (Section 7) | `range_gap_arithmetic`, `cond_div_residue_gap`, `expected_gcd15_sq` | Exact integer/rational second-gap certificate at $P_{17}=255255$, $y=10000$: $\sup_{15\mid H}V\le 0.0295877 < 0.0297240 \le \inf_{3\mid H, 5\nmid H}V$ | Elementary bounds on $J \ge 11/12$ and $K \le 31/16$; infinite-product tail factorization |
| **Theorem 4.5** (Uniform finite-sample bound `63`) | Complete (Section 8) | — | — | Dirichlet convolution $u = a * h$, Euler product bounds $U_b < 4.5$, $U_c < 12.2$, $C_2 < 0.7$ |
