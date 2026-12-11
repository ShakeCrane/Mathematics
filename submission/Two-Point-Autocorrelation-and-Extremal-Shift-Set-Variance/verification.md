# Verification and Provenance

## Provenance

Synthesized from internal independent research notes on two-point autocorrelation of the Goldbach singular series and arbitrary finite shift-set variance (December 2026). No external platform frozen-task submission receipt or private task log is included.

## Verification Level and Boundary

- **Top-line infinite analytic theorems:** `MATHEMATICAL_ONLY` (`top_line_formalized: 0`, `status: auxiliary_only`). Specifically, $B^2$ convergence and limit interchanges in Theorems 1.1, 1.3, and 1.4, integral comparison tails in Theorem 1.2, and the prime-number-theorem bounded-Lipschitz rate $O(\log^{-3}X / \log\log X)$ are proved on paper and checked numerically, not yet formalized over infinite `tsum`/`tprod` in Lean.
- **Lean 4.36.0 auxiliary formalization (`LOCAL_COMPILE`):** 22 axiom-audited declarations in `lean/auxiliary/Two-Point-Autocorrelation-and-Extremal-Shift-Set-Variance-December-10-2026/AutocorrelationAndShiftVariance.lean`, compiled against Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` with zero `sorry` and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). See `support/lean.log`.
  - Section 1 (Discrete residue balancing & shift-set collisions): `nat_square_balanced`, `nat_square_excess`, `balanced_residue_sum_lower_bound`, `balanced_residue_sum_eq_iff`, `sum_residueCount_eq_card`, `collisionCount_eq_sum_sq`, `collisionCount_ge_balanced`, `collisionCount_upper`, `collisionCount_strict_lt_sq`, `intInterval_card`, `crt_pair_card`.
  - Section 2 (Finite-truncation shift-set variance extremals & diagonal stability): `truncShiftVariance_ge_balanced`, `truncShiftVariance_le_upper`, `truncShiftVariance_lower_stability`, `truncShiftVariance_upper_stability`.
  - Section 3 (Local autocorrelation factors, exponent-7 second moment, mod-3 means, sharp sign-gap arithmetic, finite product bounds): `local_variance_factor`, `local_autocorr_not_div`, `local_autocorr_delta_identity`, `random_lag_local_first_moment`, `random_lag_local_second_moment`, `mod3_two_band_means`, `sharp_sign_gap_arithmetic`, `prod_one_add_le_inv_one_sub`, `one_sub_sum_le_prod_one_sub`.
- **Exact Python verification (`PASS`):** `support/experiment.py` (standard library `fractions` and `math`) certifies in exact rational arithmetic the tail bounds $J \ge 715/768$, $P_5 \le 32/31$, forbidden interval $(-1/31, 15/128)$ of width $593/3968$, all local identities for odd primes $p \le 200$, exact Fejér bridge and non-interval minimizer $2 \cdot I_H$ over truncated prime sets, and empirical Cesàro agreement up to $X = 20000$. See `support/experiment.log`.

## Prior-Art Comparison

| Source | Object & Scope | Overlap | Distinct Contribution Here |
| --- | --- | --- | --- |
| Fang & AI Assistant (v0.3.1, Dec 2026) | Contiguous window variance $V(H)$, range topology, atomless limiting law | Same singular series $W(n)$, constant $G_3$, interval baseline $V(H)$ | Extends $V(H)$ to arbitrary finite shift sets $A \subset \mathbb{Z}$ with iff minimizer characterization, strict unattainment, primorial saturation, and two-point autocorrelation $R(h)$ |
| Anderson (v14, Dec 3, 2026, unrefereed) | Shifted-prime singular series $S_0(p+h)$, joint random Euler products, $p=3$ sign phenomenon | Random-Euler-product method, qualitative $p=3$ sign dominance, $G_3$ | All-integer stationary Ramanujan spectrum $\varphi(q)^{-4}$, Fejér/shift-set bridge, tightened rational gap $(-1/31, 15/128)$, exact exponent-7 Cesàro second moment, $O(\log^{-3}X/\log\log X)$ BL rate, and shift-set extremals |

## Integrity

Authoritative cross-platform SHA-256 checksums for archived files are maintained in `tools/SHA256SUMS` and checked via `python3 tools/verify.py`.
