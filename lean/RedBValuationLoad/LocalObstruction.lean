-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib

/-! A local obstruction for actual perfect numbers, independent of any count model. -/
@[expose] public section
namespace RedBLocalObstruction

private lemma component {n p a : ℕ} (hn : n.Perfect) (hp : p.Prime)
    (ha : n.factorization p = a) :
    (∑ i ∈ Finset.range (a + 1), p ^ i) ∣ 2 * n := by
  subst a
  obtain ⟨m, hm⟩ := Nat.ordProj_dvd n p
  have hc : Nat.Coprime (p ^ n.factorization p) m := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd]
    rintro ⟨b, hb⟩
    have h : p ^ (n.factorization p + 1) ∣ n := by
      refine ⟨b, ?_⟩
      rw [pow_succ, mul_assoc, ← hb]
      exact hm
    exact (Nat.not_succ_le_self _) ((hp.pow_dvd_iff_le_factorization hn.2.ne').mp h)
  have hs := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn
  refine ⟨∑ d ∈ m.divisors, d, ?_⟩
  rw [← hs]
  conv_lhs => rw [hm, Nat.Coprime.sum_divisors_mul hc, Nat.sum_divisors_prime_pow hp]

private lemma forced {n p r : ℕ} (hn : n.Perfect) (hp : p.Prime)
    (ha : n.factorization p = 2) (hr : Nat.Coprime r 2)
    (hd : r ∣ p ^ 2 + p + 1) : r ∣ n := by
  have hs := component hn hp ha
  rw [show (∑ i ∈ Finset.range (2 + 1), p ^ i) = p ^ 2 + p + 1 by
    simp [Finset.sum_range_succ]; ring] at hs
  exact hr.dvd_of_dvd_mul_left (hd.trans hs)

private lemma square {n p : ℕ} (hn : n.Perfect) (ho : Odd n)
    (hp : p.Prime) (hd : p ∣ n) (hm : 4 ∣ p + 1) : p ^ 2 ∣ n := by
  have he := (hp.pow_dvd_iff_le_factorization hn.2.ne' (k := 1)).mp (by simpa using hd)
  apply (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr
  by_contra h
  have hs := component hn hp (show n.factorization p = 1 by omega)
  rw [show (∑ i ∈ Finset.range (1 + 1), p ^ i) = p + 1 by simp [Finset.sum_range_succ, add_comm]] at hs
  have hf : 4 ∣ 2 * n := hm.trans hs
  obtain ⟨k, hk⟩ := ho
  omega

private lemma abundant_divisor :
    Nat.Abundant (5^2 * 7^2 * 11^2 * 19^2 * 31^2 * 13^1 * 37^1 * 41^1 * 43^1) := by
  rw [Nat.abundant_iff_sum_divisors]
  repeat' rw [Nat.Coprime.sum_divisors_mul (by decide)]
  repeat' rw [Nat.sum_divisors_prime_pow (by norm_num)]
  norm_num [Finset.sum_range_succ]

private lemma large_exponent {n a : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n) (hx : ¬ 41 ∣ n)
    (h2 : 2 ≤ a) (hc : (∑ i ∈ Finset.range (a + 1), 21787 ^ i) ∣ 2 * n) : 6 ≤ a := by
  have h4 : ¬ 4 ∣ 2 * n := by obtain ⟨k, hk⟩ := ho; omega
  by_contra h
  interval_cases a
  · exact h3 ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left
      (dvd_trans (by norm_num [Finset.sum_range_succ]) hc))
  · exact h4 (dvd_trans (by norm_num [Finset.sum_range_succ]) hc)
  · exact hx ((show Nat.Coprime 41 2 by decide).dvd_of_dvd_mul_left
      (dvd_trans (by norm_num [Finset.sum_range_succ]) hc))
  · exact h4 (dvd_trans (by norm_num [Finset.sum_range_succ]) hc)

/-- Four exact squares force a high exponent outside the square and fourth-power classes.
No global upper bound on exponents and no prescribed Euler prime are needed. -/
theorem four_squares_force_high {n : ℕ} (ho : Odd n) (hn : n.Perfect) (h3 : ¬ 3 ∣ n)
    (h5 : n.factorization 5 = 2) (h11 : n.factorization 11 = 2)
    (h2801 : n.factorization 2801 = 2) (h17351 : n.factorization 17351 = 2) :
    ¬ 41 ∣ n ∧ 6 ≤ n.factorization 21787 := by
  have h7 : 7 ∣ n := forced hn (by norm_num) h11 (by decide) (by decide)
  have h19 : 19 ∣ n := forced hn (by norm_num) h11 (by decide) (by decide)
  have h31 : 31 ∣ n := forced hn (by norm_num) h5 (by decide) (by decide)
  have h13 : 13 ∣ n := forced hn (by norm_num) h17351 (by decide) (by decide)
  have h37 : 37 ∣ n := forced hn (by norm_num) h2801 (by decide) (by decide)
  have h43 : 43 ∣ n := forced hn (by norm_num) h2801 (by decide) (by decide)
  have h21787 : 21787 ∣ n := forced hn (by norm_num) h17351 (by decide) (by decide)
  have hx : ¬ 41 ∣ n := by
    intro h41
    apply ((Nat.perfect_iff_not_abundant_and_not_deficient hn.2.ne).mp hn).1
    apply abundant_divisor.of_dvd _ hn.2.ne'
    iterate 8 apply Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide)
    · rw [← h5]; exact Nat.ordProj_dvd n 5
    · exact square hn ho (by norm_num) h7 (by decide)
    · rw [← h11]; exact Nat.ordProj_dvd n 11
    · exact square hn ho (by norm_num) h19 (by decide)
    · exact square hn ho (by norm_num) h31 (by decide)
    all_goals rwa [pow_one]
  refine ⟨hx, ?_⟩
  have hp : Nat.Prime 21787 := by norm_num
  have h2 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (square hn ho hp h21787 (by decide))
  exact large_exponent ho h3 hx h2 (component hn hp rfl)

end RedBLocalObstruction
