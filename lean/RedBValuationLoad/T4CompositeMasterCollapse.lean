-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib

@[expose] public section
namespace RedBT4CompositeMasterCollapse

private lemma sigma_four_eq (r : ℕ) (hr : r.Prime) :
    (r ^ 4).divisors.sum id = r ^ 4 + r ^ 3 + r ^ 2 + r + 1 := by
  rw [Nat.divisors_prime_pow hr]
  simp [Finset.sum_range_succ]
  ring

private lemma exists_prime_mod_three_two :
    ∀ m : ℕ, m % 3 = 2 → ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hge2 : 2 ≤ m := by omega
    obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    by_cases hp2 : p % 3 = 2
    · exact ⟨p, hp, hpm, hp2⟩
    · have hp_not3 : p % 3 ≠ 0 := by
        intro h0
        have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h0).trans hpm)
        omega
      have hp1 : p % 3 = 1 := by omega
      set k := m / p
      have hmul : p * k = m := Nat.mul_div_cancel' hpm
      have hk_lt : k < m := Nat.div_lt_self (by omega) hp.one_lt
      have hk2 : k % 3 = 2 := by
        have : m % 3 = ((p % 3) * (k % 3)) % 3 := by rw [← hmul, Nat.mul_mod]
        rw [hm, hp1, one_mul, Nat.mod_mod] at this
        exact this.symm
      obtain ⟨q, hq, hqk, hq2⟩ := ih k hk_lt hk2
      exact ⟨q, hq, hqk.trans ⟨p, by linarith⟩, hq2⟩

/-- A local host with a common multiple M of the divisor-sum product and a
strict bound on its p₀-adic valuation. The host identity is a hypothesis. -/
theorem master_p0_sq_host_collapse
    {t4 t4_prime : Finset ℕ} {p₀ r₀ m M gap : ℕ}
    (hp₀ : p₀.Prime) (hp₀_mod : p₀ % 60 = 11) (hp₀_ge : 71 ≤ p₀)
    (hr₀_mem : r₀ ∈ t4) (hr₀ : r₀.Prime) (hr₀_odd : Odd r₀)
    (hr₀_3 : r₀ % 3 = 1) (hr₀_5 : r₀ % 5 ≠ 1)
    (heq : (r₀ ^ 4).divisors.sum id = p₀ ^ 2 * m)
    (hprod : (∏ r ∈ t4, (r ^ 4).divisors.sum id) ∣ M)
    (hnot3 : ¬ p₀ ^ 3 ∣ M)
    (ht4p_spec : ∀ r ∈ t4_prime, ((r ^ 4).divisors.sum id).Prime)
    (hgap : 5 ^ gap < p₀) :
    r₀ ∈ t4 \ t4_prime ∧
    m % 60 = 41 ∧ 41 ≤ m ∧ ¬ p₀ ∣ m ∧
    37 ≤ r₀ ∧
    6 * 5 ^ gap < (r₀ + 1) ^ 2 ∧
    (∀ r ∈ t4, r ≠ r₀ → ¬ p₀ ∣ (r ^ 4).divisors.sum id) ∧
    (∃ pm : ℕ, pm.Prime ∧ pm ∣ m ∧ pm % 3 = 2 ∧ pm ≠ p₀ ∧ 11 ≤ pm) := by
  have hdvd : p₀ ^ 2 ∣ (r₀ ^ 4).divisors.sum id := ⟨m, heq⟩
  -- 1. r₀ ∈ t₄ \ t₄_prime
  have hr₀_notp : r₀ ∉ t4_prime := by
    intro hmem
    have hpr := ht4p_spec r₀ hmem
    have hp_dvd : p₀ ∣ (r₀ ^ 4).divisors.sum id :=
      (dvd_pow_self p₀ (by decide : 2 ≠ 0)).trans hdvd
    have hp_eq := (Nat.prime_dvd_prime_iff_eq hp₀ hpr).mp hp_dvd
    rw [← hp_eq] at hdvd
    have hle : p₀ ^ 2 ≤ p₀ := Nat.le_of_dvd hp₀.pos hdvd
    nlinarith
  have hmem_diff : r₀ ∈ t4 \ t4_prime := Finset.mem_sdiff.mpr ⟨hr₀_mem, hr₀_notp⟩
  -- 2. m % 60 = 41, 41 ≤ m, ¬ p₀ ∣ m
  have hp2_60 : p₀ ^ 2 % 60 = 1 := by rw [Nat.pow_mod, hp₀_mod]
  have hs4 : (r₀ ^ 4).divisors.sum id % 4 = 1 := by
    rw [sigma_four_eq r₀ hr₀]
    have h2 : r₀ % 2 = 1 := by obtain ⟨k, rfl⟩ := hr₀_odd; omega
    have h4 : r₀ % 4 = 1 ∨ r₀ % 4 = 3 := by omega
    have hred : (r₀ ^ 4 + r₀ ^ 3 + r₀ ^ 2 + r₀ + 1) % 4 =
        ((r₀ % 4) ^ 4 + (r₀ % 4) ^ 3 + (r₀ % 4) ^ 2 + (r₀ % 4) + 1) % 4 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hred]
    rcases h4 with h | h <;> rw [h] <;> norm_num
  have hs3 : (r₀ ^ 4).divisors.sum id % 3 = 2 := by
    rw [sigma_four_eq r₀ hr₀]; simp [Nat.add_mod, Nat.pow_mod, hr₀_3]
  have hs5 : (r₀ ^ 4).divisors.sum id % 5 = 1 := by
    rw [sigma_four_eq r₀ hr₀]
    have hred : (r₀ ^ 4 + r₀ ^ 3 + r₀ ^ 2 + r₀ + 1) % 5 =
        ((r₀ % 5) ^ 4 + (r₀ % 5) ^ 3 + (r₀ % 5) ^ 2 + (r₀ % 5) + 1) % 5 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hred]
    have hc : r₀ % 5 = 0 ∨ r₀ % 5 = 2 ∨ r₀ % 5 = 3 ∨ r₀ % 5 = 4 := by omega
    rcases hc with h | h | h | h <;> rw [h] <;> norm_num
  have hs60 : (r₀ ^ 4).divisors.sum id % 60 = 41 := by omega
  have hm60 : m % 60 = 41 := by
    have hmul : (p₀ ^ 2 * m) % 60 = ((p₀ ^ 2 % 60) * (m % 60)) % 60 := Nat.mul_mod _ _ _
    rw [← heq, hs60, hp2_60, one_mul, Nat.mod_mod] at hmul
    exact hmul.symm
  have hm41 : 41 ≤ m := by omega
  have hnotp0 : ¬ p₀ ∣ m := by
    intro hp0m
    apply hnot3
    have h3s : p₀ ^ 3 ∣ (r₀ ^ 4).divisors.sum id := by
      rcases hp0m with ⟨k, hk⟩
      exact ⟨k, by rw [heq, hk]; ring⟩
    have hsing : (r₀ ^ 4).divisors.sum id ∣ ∏ r ∈ t4, (r ^ 4).divisors.sum id :=
      Finset.dvd_prod_of_mem _ hr₀_mem
    exact (h3s.trans hsing).trans hprod
  -- 3. 37 ≤ r₀
  have hr₀_37 : 37 ≤ r₀ := by
    have hbig : 206681 ≤ r₀ ^ 4 + r₀ ^ 3 + r₀ ^ 2 + r₀ + 1 := by
      rw [← sigma_four_eq r₀ hr₀, heq]; nlinarith
    by_contra hlt
    have hge22 : 22 ≤ r₀ := by
      by_contra h
      have hle21 : r₀ ≤ 21 := by omega
      have h2 := Nat.pow_le_pow_left hle21 2
      have h3 := Nat.pow_le_pow_left hle21 3
      have h4 := Nat.pow_le_pow_left hle21 4
      omega
    have hle36 : r₀ ≤ 36 := by omega
    interval_cases r₀ <;> (try omega) <;> norm_num at hr₀
  -- 4. 6 * 5^gap < (r₀ + 1)^2
  have hgap_bd : 6 * 5 ^ gap < (r₀ + 1) ^ 2 := by
    have hlt : p₀ ^ 2 * m < (r₀ + 1) ^ 4 := by
      rw [← heq, sigma_four_eq r₀ hr₀]
      have hexp : (r₀ + 1) ^ 4 = r₀ ^ 4 + 4 * r₀ ^ 3 + 6 * r₀ ^ 2 + 4 * r₀ + 1 := by ring
      rw [hexp]; nlinarith [sq_nonneg r₀]
    have h36 : (6 * p₀) ^ 2 < ((r₀ + 1) ^ 2) ^ 2 := by
      have h1 : (6 * p₀) ^ 2 = 36 * p₀ ^ 2 := by ring
      have h2 : ((r₀ + 1) ^ 2) ^ 2 = (r₀ + 1) ^ 4 := by ring
      rw [h1, h2]; nlinarith
    have h6p : 6 * p₀ < (r₀ + 1) ^ 2 := by
      by_contra h
      have hle : (r₀ + 1) ^ 2 ≤ 6 * p₀ := by omega
      have := Nat.pow_le_pow_left hle 2
      omega
    omega
  -- 5. Uniqueness of r₀ in t₄
  have hunique : ∀ r ∈ t4, r ≠ r₀ → ¬ p₀ ∣ (r ^ 4).divisors.sum id := by
    intro r hr hne hpr
    apply hnot3
    have hsub : ({r₀, r} : Finset ℕ) ⊆ t4 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : (r₀ ^ 4).divisors.sum id * (r ^ 4).divisors.sum id ∣
        ∏ x ∈ t4, (x ^ 4).divisors.sum id := by
      have hdv := Finset.prod_dvd_prod_of_subset ({r₀, r} : Finset ℕ) t4
        (fun x => (x ^ 4).divisors.sum id) hsub
      rwa [Finset.prod_pair hne.symm] at hdv
    have h3ab : p₀ ^ 3 ∣ (r₀ ^ 4).divisors.sum id * (r ^ 4).divisors.sum id := by
      rw [show p₀ ^ 3 = p₀ ^ 2 * p₀ by ring]
      exact Nat.mul_dvd_mul hdvd hpr
    exact (h3ab.trans hpair).trans hprod
  -- 6. Distinct prime pm ∣ m, pm ≠ p₀, pm ≥ 11
  obtain ⟨pm, hpm, hpm_dvd, hpm_3⟩ := exists_prime_mod_three_two m (by omega)
  have hpm_ne : pm ≠ p₀ := fun h => hnotp0 (h ▸ hpm_dvd)
  have hpm_odd : Odd pm := hpm.odd_of_ne_two (by
    intro h2; subst h2; have := Nat.mod_eq_zero_of_dvd hpm_dvd; omega)
  have hpm_ne5 : pm ≠ 5 := by
    intro h5; subst h5; have := Nat.mod_eq_zero_of_dvd hpm_dvd; omega
  have hpm_11 : 11 ≤ pm := by
    have : pm % 2 = 1 := by obtain ⟨k, rfl⟩ := hpm_odd; omega
    omega
  exact ⟨hmem_diff, hm60, hm41, hnotp0, hr₀_37, hgap_bd, hunique,
    pm, hpm, hpm_dvd, hpm_3, hpm_ne, hpm_11⟩

end RedBT4CompositeMasterCollapse
