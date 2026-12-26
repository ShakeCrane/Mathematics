-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib

@[expose] public section
namespace RedBT47ZeroMasterCollapse

private lemma sigma_four_eq (r : ℕ) (hr : r.Prime) :
    (r ^ 4).divisors.sum id = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [Nat.divisors_prime_pow hr]
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_four_lt_succ_pow_four {r : ℕ} (hr : r.Prime) :
    (r ^ 4).divisors.sum id < (r + 1) ^ 4 := by
  rw [sigma_four_eq r hr]
  have hr2 : 2 ≤ r := hr.two_le
  have hexp : (r + 1) ^ 4 = r ^ 4 + 4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 1 := by ring
  rw [hexp]
  nlinarith [sq_nonneg r]

/-- If `B` is a finite set of natural numbers each `≥ 71` satisfying `∏_{p ∈ B} p < p₀`,
then **`71 ^ B.card < p₀`** and **`5041 ^ B.card < p₀² + p₀ + 1`**. -/
theorem pow_seventyone_lt_p0_and_q {B : Finset ℕ} {p₀ q : ℕ}
    (hge : ∀ p ∈ B, 71 ≤ p)
    (hprod : (∏ p ∈ B, p) < p₀)
    (hq : q = p₀ ^ 2 + p₀ + 1) :
    71 ^ B.card < p₀ ∧ 5041 ^ B.card < q := by
  have hle : 71 ^ B.card ≤ ∏ p ∈ B, p := by
    calc 71 ^ B.card = ∏ _p ∈ B, (71 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod hge
  have h1 : 71 ^ B.card < p₀ := lt_of_le_of_lt hle hprod
  have hsq : (71 ^ B.card) ^ 2 < p₀ ^ 2 := Nat.pow_lt_pow_left h1 (by decide)
  have h5041 : 5041 ^ B.card = (71 ^ B.card) ^ 2 := by
    rw [show (5041 : ℕ) = 71 ^ 2 by norm_num, ← pow_mul, ← pow_mul, mul_comm 2 B.card]
  refine ⟨h1, ?_⟩
  rw [h5041, hq]
  omega

/-- Conditional exponential lower bound on a `p₀²`-host `r₀`:
if `∀ p ∈ B, 71 ≤ p`, `∏_{p ∈ B} p < p₀`, `σ(r₀⁴) = p₀² * m` with `m ≥ 41`,
then **`6 * 71 ^ B.card < (r₀ + 1)²`**. -/
theorem six_mul_pow_seventyone_lt_succ_sq {B : Finset ℕ} {p₀ r₀ m : ℕ}
    (hge : ∀ p ∈ B, 71 ≤ p)
    (hprod : (∏ p ∈ B, p) < p₀)
    (hr₀ : r₀.Prime) (hm : 41 ≤ m)
    (heq : (r₀ ^ 4).divisors.sum id = p₀ ^ 2 * m) :
    6 * 71 ^ B.card < (r₀ + 1) ^ 2 := by
  have hle : 71 ^ B.card ≤ ∏ p ∈ B, p := by
    calc 71 ^ B.card = ∏ _p ∈ B, (71 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ B, p := Finset.prod_le_prod hge
  have h1 : 71 ^ B.card < p₀ := lt_of_le_of_lt hle hprod
  have hlt : p₀ ^ 2 * m < (r₀ + 1) ^ 4 := by
    rw [← heq]; exact sigma_four_lt_succ_pow_four hr₀
  have h36 : (6 * p₀) ^ 2 < ((r₀ + 1) ^ 2) ^ 2 := by
    have ha : (6 * p₀) ^ 2 = 36 * p₀ ^ 2 := by ring
    have hb : ((r₀ + 1) ^ 2) ^ 2 = (r₀ + 1) ^ 4 := by ring
    rw [ha, hb]; nlinarith
  have h6p : 6 * p₀ < (r₀ + 1) ^ 2 := by
    by_contra h
    have hle' : (r₀ + 1) ^ 2 ≤ 6 * p₀ := by omega
    have := Nat.pow_le_pow_left hle' 2
    omega
  omega

/-- For even `B.card = 2 * k` under the product and host hypotheses,
the host prime satisfies **`2 * 71 ^ k ≤ r₀`**. -/
theorem two_mul_pow_seventyone_le_r_of_even_card {B : Finset ℕ} {p₀ r₀ m k : ℕ}
    (hge : ∀ p ∈ B, 71 ≤ p)
    (hcard : B.card = 2 * k)
    (hprod : (∏ p ∈ B, p) < p₀)
    (hr₀ : r₀.Prime) (hm : 41 ≤ m)
    (heq : (r₀ ^ 4).divisors.sum id = p₀ ^ 2 * m) :
    2 * 71 ^ k ≤ r₀ := by
  have h6 := six_mul_pow_seventyone_lt_succ_sq hge hprod hr₀ hm heq
  rw [hcard] at h6
  have hsq : (2 * 71 ^ k) ^ 2 < (r₀ + 1) ^ 2 := by
    have h1 : (2 * 71 ^ k) ^ 2 = 4 * 71 ^ (2 * k) := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num
    rw [h1]
    have hpos : 1 ≤ 71 ^ (2 * k) := Nat.one_le_pow _ _ (by decide)
    omega
  by_contra h
  have hle' : r₀ + 1 ≤ 2 * 71 ^ k := by omega
  have := Nat.pow_le_pow_left hle' 2
  omega

/-- Concrete benchmark for `B.card = 8` (`k = 4`): `2 * 71⁴ = 50,823,362 ≤ r₀`
(improving `2 * 5⁴ = 1,250` by over `40,000×`). -/
theorem r0_ge_fifty_million_of_card_eight {B : Finset ℕ} {p₀ r₀ m : ℕ}
    (hge : ∀ p ∈ B, 71 ≤ p)
    (hcard : B.card = 8)
    (hprod : (∏ p ∈ B, p) < p₀)
    (hr₀ : r₀.Prime) (hm : 41 ≤ m)
    (heq : (r₀ ^ 4).divisors.sum id = p₀ ^ 2 * m) :
    50823362 ≤ r₀ := by
  have h := two_mul_pow_seventyone_le_r_of_even_card (k := 4) hge hcard hprod hr₀ hm heq
  norm_num at h
  exact h

end RedBT47ZeroMasterCollapse
