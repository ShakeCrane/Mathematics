import CriticalScaleSquareEnergy.WindowApprox

open Finset Real Filter Asymptotics

namespace CriticalScaleSquareEnergy

/-- Exact decomposition of the dyadic-block sum `E_λ(X)` by `k ∈ kRange lam` and
    parameter pairs `(u, v) ∈ [1, U]²` with `2k ∣ uv`, for `X ≥ 1` and `U = ⌈λ √(2X)⌉`. -/
theorem dyadicEnergy_eq_sum_windowCount {lam : ℝ} (hlam : 0 < lam) {X : ℕ} (hX : 1 ≤ X) :
    let U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
    (dyadicEnergy lam X : ℝ) =
      4 * ∑ k ∈ kRange lam,
        ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
          (windowCount k lam X p.1 p.2 : ℝ) := by
  intro U
  have hnat : dyadicEnergy lam X =
      4 * ∑ k ∈ kRange lam,
        ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
          windowCount k lam X p.1 p.2 := by
    unfold dyadicEnergy
    have hstep1 : ∑ n ∈ Finset.Ico X (2 * X), nontrivialEnergy (squareInterval lam n) =
        4 * ∑ n ∈ Finset.Ico X (2 * X), (activeParams lam n).card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn).1
      exact exact_energy_count hlam hn1
    rw [hstep1]
    congr 1
    -- Swap `∑_{n ∈ Ico X (2X)}` with `∑_{k ∈ kRange lam} ∑_{p ∈ Box_k}`:
    have hH_le_U : ∀ n ∈ Finset.Ico X (2 * X), windowHeight lam n ≤ U := by
      intro n hn
      have hn2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).2.le
      have h1 : (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) := by
        calc (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
          _ ≤ lam * Real.sqrt (2 * (X : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn2X) hlam.le
      have h2 : (windowHeight lam n : ℝ) ≤ (U : ℝ) := le_trans h1 (Nat.le_ceil _)
      exact_mod_cast h2
    have hcard_n : ∀ n ∈ Finset.Ico X (2 * X),
        (activeParams lam n).card =
          ∑ k ∈ kRange lam,
            ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
              if n + k ≤ p.1 * p.2 / (2 * k) ∧
                 p.1 * p.2 / (2 * k) + p.1 + p.2 + k ≤ n + windowHeight lam n
              then 1 else 0 := by
      intro n hn
      have hU_n := hH_le_U n hn
      unfold activeParams
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_filter]
      have hite : ∀ p : ℕ × ℕ,
          (if (2 * k) ∣ p.1 * p.2 ∧ n + k ≤ p.1 * p.2 / (2 * k) ∧
              p.1 * p.2 / (2 * k) + p.1 + p.2 + k ≤ n + windowHeight lam n then (1 : ℕ) else 0) =
          (if (2 * k) ∣ p.1 * p.2 then
            if n + k ≤ p.1 * p.2 / (2 * k) ∧
              p.1 * p.2 / (2 * k) + p.1 + p.2 + k ≤ n + windowHeight lam n then 1 else 0
           else 0) := by
        intro p; by_cases h1 : (2 * k) ∣ p.1 * p.2 <;> simp [h1]
      simp_rw [hite]
      -- Expand `Icc 1 (windowHeight lam n)²` to `Icc 1 U²` since any contributing `(u, v)` has `u, v ≤ H_n`.
      refine Finset.sum_subset (Finset.product_subset_product (Finset.Icc_subset_Icc_right hU_n)
        (Finset.Icc_subset_Icc_right hU_n)) ?_
      intro ⟨u, v⟩ _ hnot
      split_ifs with h1 h2
      · exfalso
        apply hnot
        rcases h2 with ⟨hlo, hhi⟩
        simp only [Finset.mem_product, Finset.mem_Icc]
        -- Since `u, v ≥ 1` and `n + k ≤ uv/(2k)` and `uv/(2k) + u + v + k ≤ n + H_n`,
        -- we have `u + v ≤ H_n`, so `u ≤ H_n` and `v ≤ H_n`!
        have hu1 : 1 ≤ u := by
          by_contra h0; push Not at h0
          have : u = 0 := by omega
          subst this; simp at hlo
          have hk1 : 1 ≤ k := (mem_kRange.mp hk).1
          have hn1 : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn).1
          omega
        have hv1 : 1 ≤ v := by
          by_contra h0; push Not at h0
          have : v = 0 := by omega
          subst this; simp at hlo
          have hk1 : 1 ≤ k := (mem_kRange.mp hk).1
          have hn1 : 1 ≤ n := le_trans hX (Finset.mem_Ico.mp hn).1
          omega
        exact ⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩
      · rfl
      · rfl
    rw [Finset.sum_congr rfl hcard_n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold windowCount
    rw [Finset.card_filter]
  exact_mod_cast hnat

/-- Main constant identity: `4 ∑_{k ∈ kRange lam} ρ(2k) I(2k, λ) = C(λ)`. -/
lemma four_sum_eq_mainConstant (lam : ℝ) :
    4 * ∑ k ∈ kRange lam,
        crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam =
      mainConstant lam := by
  unfold mainConstant crtDensity mainIntegralFormula
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (mem_kRange.mp hk).1
  have h2k_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 2 * k ≠ 0 by omega)
  have hsq : 2 * Real.sqrt ((2 * k : ℕ) : ℝ) = Real.sqrt (8 * (k : ℝ)) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h2, ← Real.sqrt_mul (by norm_num)]
    congr 1; push_cast; ring
  have h4q : 4 * ((2 * k : ℕ) : ℝ) = 8 * (k : ℝ) := by push_cast; ring
  have h2k_cast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
  rw [hsq, h4q, h2k_cast]
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  field_simp [hk_ne]
  ring

/-- **Theorem 5.1 (Main Theorem — Critical-Scale Mean Additive Energy)**:
    For every fixed `λ > 0`,
    `∑_{X ≤ n < 2X} E*(A_n(λ)) - C(λ) X^(3/2) = O_λ(X)` as `X → ∞`. -/
theorem main_asymptotic (lam : ℝ) (hlam : 0 < lam) :
    (fun X : ℕ => (dyadicEnergy lam X : ℝ) - mainConstant lam * (X : ℝ) ^ ((3 : ℝ) / 2))
      =O[atTop] (fun X : ℕ => (X : ℝ)) := by
  -- For each `k ∈ kRange lam`, obtain the explicit constant `C_k ≥ 0` from Lemma 3.2 (`window_count_asymptotic`).
  have hex : ∀ k ∈ kRange lam, ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      let U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
      |∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
          (windowCount k lam X p.1 p.2 : ℝ) -
        crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam * (X : ℝ) ^ ((3 : ℝ) / 2)| ≤
        C * (X : ℝ) := by
    intro k hk
    rw [mem_kRange] at hk
    have h2sq : 2 * Real.sqrt ((2 * k : ℕ) : ℝ) < lam := by
      have hsq : (2 * Real.sqrt ((2 * k : ℕ) : ℝ)) ^ 2 < lam ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        push_cast; linarith [hk.2]
      nlinarith [Real.sqrt_nonneg ((2 * k : ℕ) : ℝ)]
    exact window_count_asymptotic hk.1 h2sq
  choose Cfun hCnn hCbd using hex
  set C_tot : ℝ := 4 * ∑ k ∈ (kRange lam).attach, Cfun k.1 k.2
  rw [Asymptotics.isBigO_iff]
  refine ⟨C_tot, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨1, fun X hX => ?_⟩
  have hXabs : |(X : ℝ)| = (X : ℝ) := abs_of_nonneg (Nat.cast_nonneg X)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hXabs]
  rw [dyadicEnergy_eq_sum_windowCount hlam hX, ← four_sum_eq_mainConstant lam]
  set U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
  have hrearr :
      4 * (∑ k ∈ kRange lam,
          ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
            (windowCount k lam X p.1 p.2 : ℝ)) -
        4 * (∑ k ∈ kRange lam, crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam) *
          (X : ℝ) ^ ((3 : ℝ) / 2) =
      4 * ∑ k ∈ (kRange lam).attach,
        ((∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k.1) ∣ p.1 * p.2)),
            (windowCount k.1 lam X p.1 p.2 : ℝ)) -
          crtDensity (2 * k.1) * mainIntegralFormula ((2 * k.1 : ℕ) : ℝ) lam * (X : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [mul_assoc, Finset.sum_mul, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact (Finset.sum_attach (kRange lam) (fun k =>
      (∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
          (windowCount k lam X p.1 p.2 : ℝ)) -
        crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam * (X : ℝ) ^ ((3 : ℝ) / 2))).symm
  rw [hrearr, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc 4 * |∑ k ∈ (kRange lam).attach, _|
      ≤ 4 * ∑ k ∈ (kRange lam).attach, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ 4 * ∑ k ∈ (kRange lam).attach, (Cfun k.1 k.2 * (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hCbd k.1 k.2 X hX) (by norm_num)
    _ = C_tot * (X : ℝ) := by rw [← Finset.sum_mul]; dsimp [C_tot]; ring

/-- Positivity characterization of `C(λ)`: for `λ > 0`, `C(λ) > 0 ↔ λ > √8`. -/
theorem mainConstant_pos_iff {lam : ℝ} (hlam : 0 < lam) :
    0 < mainConstant lam ↔ Real.sqrt 8 < lam := by
  have hA0 : 0 < (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith
  have hterm_pos : ∀ k ∈ kRange lam,
      0 < divisorWeight (2 * k) *
        (lam * Real.arcosh (lam / Real.sqrt (8 * (k : ℝ))) - Real.sqrt (lam ^ 2 - 8 * (k : ℝ))) := by
    intro k hk
    rw [mem_kRange] at hk
    have hW : 0 < divisorWeight (2 * k) := by
      unfold divisorWeight
      refine Finset.sum_pos (fun d hd => ?_) ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
      exact div_pos (by exact_mod_cast Nat.totient_pos.mpr hd_pos) (by exact_mod_cast hd_pos)
    have hbr : 0 < lam * Real.arcosh (lam / Real.sqrt (8 * (k : ℝ))) - Real.sqrt (lam ^ 2 - 8 * (k : ℝ)) := by
      -- Since `x = lam / √(8k) > 1`, `x * arcosh x - √(x^2 - 1) > 0`:
      -- Let `u = arcosh x > 0`. Then `x = cosh u`, `√(x^2 - 1) = sinh u`, and `u * cosh u > sinh u`!
      -- Even simpler: `I(2k, lam) = ∫_{s0}^{s3} innerIntegral > 0`!
      set a := Real.sqrt (8 * (k : ℝ))
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have ha_lt : a < lam := by
        have : a ^ 2 < lam ^ 2 := by rw [Real.sq_sqrt (by positivity)]; exact hk.2
        nlinarith
      set x := lam / a
      have hx1 : 1 < x := (one_lt_div ha_pos).mpr ha_lt
      set u := Real.arcosh x
      have hu_pos : 0 < u := by
        unfold u; rw [Real.arcosh]
        exact Real.log_pos (by linarith [Real.sqrt_nonneg (x ^ 2 - 1)])
      have hcosh : Real.cosh u = x := Real.cosh_arcosh hx1.le
      have hsinh : Real.sinh u = Real.sqrt (x ^ 2 - 1) := by
        have h1 : Real.sinh u ^ 2 = x ^ 2 - 1 := by
          have := Real.cosh_sq_sub_sinh_sq u; rw [hcosh] at this; linarith
        have h2 : 0 ≤ Real.sinh u := Real.sinh_nonneg_iff.mpr hu_pos.le
        rw [← Real.sqrt_sq h2, h1]
      -- Elementary inequality: `sinh u < u * cosh u` for `u > 0`, via `f'(t) = t * sinh t > 0`!
      have hf_pos : 0 < u * Real.cosh u - Real.sinh u := by
        have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t := by
          intro t _
          have h1 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t)
          have h2 := h1.sub (Real.hasDerivAt_sinh t)
          exact h2.congr_deriv (by ring)
        have hcont : ContinuousOn (fun t => t * Real.sinh t) (Set.Icc 0 u) :=
          continuousOn_id.mul Real.continuous_sinh.continuousOn
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hu_pos.le] at ht))
          (by rw [← Set.uIcc_of_le hu_pos.le] at hcont; exact hcont.intervalIntegrable)
        simp only [zero_mul, Real.sinh_zero, sub_zero] at hint
        rw [← hint]
        have hpos_int : 0 < ∫ t in (0 : ℝ)..u, t * Real.sinh t := by
          apply intervalIntegral.integral_pos hu_pos hcont
          · intro t ht; exact mul_nonneg ht.1.le (Real.sinh_nonneg_iff.mpr ht.1.le)
          · exact ⟨u, ⟨hu_pos.le, le_rfl⟩, mul_pos hu_pos (Real.sinh_pos_iff.mpr hu_pos)⟩
        exact hpos_int
      have hrad : Real.sqrt (lam ^ 2 - 8 * (k : ℝ)) = a * Real.sqrt (x ^ 2 - 1) := by
        rw [← Real.sqrt_sq ha_pos.le, ← Real.sqrt_mul (sq_nonneg a)]
        congr 1; dsimp [x]; field_simp [ha_pos.ne']; rw [Real.sq_sqrt (by positivity)]
      have hlam_eq : lam = a * x := by dsimp [x]; field_simp [ha_pos.ne']
      rw [hrad, ← hsinh, hlam_eq, ← hcosh]
      nlinarith
    exact mul_pos hW hbr
  constructor
  · intro hpos
    by_contra hle
    push Not at hle
    have hempty : kRange lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk; rw [mem_kRange] at hk
      have hsq : lam ^ 2 ≤ 8 := by
        have := mul_self_le_mul_self hlam.le hle
        rwa [← sq, Real.mul_self_sqrt (by norm_num)] at this
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
      linarith
    unfold mainConstant at hpos
    rw [hempty, Finset.sum_empty, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hgt
    have h1mem : 1 ∈ kRange lam := by
      rw [mem_kRange]
      refine ⟨le_rfl, ?_⟩
      have hsq : 8 < lam ^ 2 := by
        have := mul_self_lt_mul_self (Real.sqrt_nonneg 8) hgt
        rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
      push_cast; linarith
    unfold mainConstant
    exact mul_pos hA0 (Finset.sum_pos hterm_pos ⟨1, h1mem⟩)

#print axioms param_forward
#print axioms param_converse
#print axioms exact_energy_count
#print axioms card_zero_product_pairs
#print axioms main_integral_eval
#print axioms lattice_sum_bound
#print axioms window_count_asymptotic
#print axioms main_asymptotic
#print axioms vanishing_below_threshold
#print axioms mainConstant_pos_iff

end CriticalScaleSquareEnergy
