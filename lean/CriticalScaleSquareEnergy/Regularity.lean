import CriticalScaleSquareEnergy.MainTheorem

open Finset Real Filter Topology

namespace CriticalScaleSquareEnergy

/-- Single-threshold summand `g_a(x) = x arcosh(x/a) - √(x² - a²)` for `x > a` and `0` otherwise. -/
noncomputable def gTerm (a x : ℝ) : ℝ :=
  if a < x then x * Real.arcosh (x / a) - Real.sqrt (x ^ 2 - a ^ 2) else 0

/-- Derivative of `g_a`: `g_a'(x) = arcosh(x/a)` for `x > a` and `0` otherwise. -/
noncomputable def gTermDeriv (a x : ℝ) : ℝ :=
  if a < x then Real.arcosh (x / a) else 0

/-- Closed-form derivative `C'(λ)` from Proposition 5.2, eq. (5.2). -/
noncomputable def mainConstantDeriv (lam : ℝ) : ℝ :=
  (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
    ∑ k ∈ kRange lam,
      divisorWeight (2 * k) * Real.arcosh (lam / Real.sqrt (8 * (k : ℝ)))

private lemma arcosh_one : Real.arcosh 1 = 0 := by
  rw [Real.arcosh]; norm_num

private lemma gTermDeriv_eq_arcosh_max {a : ℝ} (ha : 0 < a) (x : ℝ) :
    gTermDeriv a x = Real.arcosh (max 1 (x / a)) := by
  unfold gTermDeriv
  by_cases h : a < x
  · simp only [h, ↓reduceIte]
    have h1 : 1 ≤ x / a := (one_le_div ha).mpr h.le
    rw [max_eq_right h1]
  · simp only [h, ↓reduceIte]
    push Not at h
    have h1 : x / a ≤ 1 := (div_le_one ha).mpr h
    rw [max_eq_left h1, arcosh_one]

private lemma gTermDeriv_continuous {a : ℝ} (ha : 0 < a) : Continuous (gTermDeriv a) := by
  have heq : gTermDeriv a = fun x => Real.log (max 1 (x / a) + Real.sqrt ((max 1 (x / a)) ^ 2 - 1)) := by
    ext x; rw [gTermDeriv_eq_arcosh_max ha x, Real.arcosh]
  rw [heq]
  have hmax : Continuous (fun x : ℝ => max 1 (x / a)) :=
    continuous_const.max (continuous_id.div_const a)
  refine Continuous.log ?_ ?_
  · exact hmax.add ((hmax.pow 2).sub continuous_const).sqrt
  · intro x
    have h1 : 1 ≤ max 1 (x / a) := le_max_left _ _
    have h2 : 0 ≤ Real.sqrt ((max 1 (x / a)) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith

private lemma hasDerivAt_arcosh_div {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    HasDerivAt (fun t => Real.arcosh (t / a)) (1 / Real.sqrt (x ^ 2 - a ^ 2)) x := by
  have heq : (fun t => Real.arcosh (t / a)) =
      fun t => Real.log (t / a + Real.sqrt ((t / a) ^ 2 - 1)) := by
    ext t; rw [Real.arcosh]
  rw [heq]
  have hx1 : 1 < x / a := (one_lt_div ha).mpr hx
  have hrad_pos : 0 < (x / a) ^ 2 - 1 := by nlinarith
  have hsq_pos : 0 < Real.sqrt ((x / a) ^ 2 - 1) := Real.sqrt_pos.mpr hrad_pos
  have hsum_pos : 0 < x / a + Real.sqrt ((x / a) ^ 2 - 1) := by linarith
  have hdiv : HasDerivAt (fun t => t / a) (1 / a) x := (hasDerivAt_id' x).div_const a
  have hpow : HasDerivAt (fun t => (t / a) ^ 2 - 1) (2 * (x / a) * (1 / a)) x := by
    have h1 := (hdiv.pow 2).sub_const 1
    simpa [Nat.cast_ofNat, pow_one] using h1
  have hsqrt : HasDerivAt (fun t => Real.sqrt ((t / a) ^ 2 - 1))
      ((2 * (x / a) * (1 / a)) / (2 * Real.sqrt ((x / a) ^ 2 - 1))) x :=
    hpow.sqrt hrad_pos.ne'
  have hlog := (hdiv.add hsqrt).log hsum_pos.ne'
  refine hlog.congr_deriv ?_
  dsimp only [Pi.add_apply]
  have hxa : Real.sqrt (x ^ 2 - a ^ 2) = a * Real.sqrt ((x / a) ^ 2 - 1) := by
    conv_rhs => lhs; rw [← Real.sqrt_sq ha.le]
    rw [← Real.sqrt_mul (sq_nonneg a)]
    congr 1; field_simp [ha.ne']
  rw [hxa]
  set r := Real.sqrt ((x / a) ^ 2 - 1)
  have hne1 : a ≠ 0 := ha.ne'
  have hne2 : r ≠ 0 := hsq_pos.ne'
  have hne3 : x / a + r ≠ 0 := hsum_pos.ne'
  have hne4 : a * r + x ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hne3]
  rw [add_comm x (a * r), div_self hne4]

private lemma hasDerivAt_gTerm_of_gt {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    HasDerivAt (gTerm a) (Real.arcosh (x / a)) x := by
  have hev : gTerm a =ᶠ[𝓝 x] (fun t => t * Real.arcosh (t / a) - Real.sqrt (t ^ 2 - a ^ 2)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    simp only [gTerm, ht, ↓reduceIte]
  rw [hev.hasDerivAt_iff]
  have hrad_pos : 0 < x ^ 2 - a ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (x ^ 2 - a ^ 2) := Real.sqrt_pos.mpr hrad_pos
  have h1 : HasDerivAt (fun t => t * Real.arcosh (t / a))
      (1 * Real.arcosh (x / a) + x * (1 / Real.sqrt (x ^ 2 - a ^ 2))) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_arcosh_div ha hx)
  have h2 : HasDerivAt (fun t => Real.sqrt (t ^ 2 - a ^ 2))
      ((2 * x) / (2 * Real.sqrt (x ^ 2 - a ^ 2))) x := by
    have hpow : HasDerivAt (fun t => t ^ 2 - a ^ 2) (2 * x) x := by
      simpa [pow_one] using ((hasDerivAt_id' x).pow 2).sub_const (a ^ 2)
    exact hpow.sqrt hrad_pos.ne'
  refine (h1.sub h2).congr_deriv ?_
  field_simp [hsq_pos.ne']
  ring

private lemma gTerm_continuousOn_Ici {a : ℝ} (ha : 0 < a) : ContinuousOn (gTerm a) (Set.Ici a) := by
  have heq : Set.EqOn (gTerm a)
      (fun t => t * gTermDeriv a t - Real.sqrt (t ^ 2 - a ^ 2)) (Set.Ici a) := by
    intro t ht
    unfold gTerm gTermDeriv
    by_cases h : a < t
    · simp [h]
    · have hta : t = a := le_antisymm (not_lt.mp h) ht
      subst hta
      simp [Real.sqrt_zero]
  refine ContinuousOn.congr ?_ heq
  exact (continuous_id.mul (gTermDeriv_continuous ha)).continuousOn.sub
    (((continuous_id.pow 2).sub continuous_const).sqrt).continuousOn

private lemma gTerm_hasDerivAt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (gTerm a) (gTermDeriv a x) x := by
  rcases lt_trichotomy a x with hgt | rfl | hlt
  · simp only [gTermDeriv, hgt, ↓reduceIte]
    exact hasDerivAt_gTerm_of_gt ha hgt
  · simp only [gTermDeriv, lt_irrefl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hga : gTerm a a = 0 := by simp [gTerm]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        0 ≤ t⁻¹ * (gTerm a (a + t) - gTerm a a) ∧
        t⁻¹ * (gTerm a (a + t) - gTerm a a) ≤ gTermDeriv a (a + |t|) := by
      intro t ht
      rw [hga, sub_zero]
      by_cases htp : 0 < t
      · have hcont : ContinuousOn (gTerm a) (Set.Icc a (a + t)) :=
          (gTerm_continuousOn_Ici ha).mono (fun y hy => hy.1)
        have hdiff : ∀ y ∈ Set.Ioo a (a + t), HasDerivAt (gTerm a) (Real.arcosh (y / a)) y :=
          fun y hy => hasDerivAt_gTerm_of_gt ha hy.1
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (gTerm a) (fun y => Real.arcosh (y / a))
          (by linarith : a < a + t) hcont hdiff
        rw [hga, sub_zero, add_sub_cancel_left] at hslope
        have hratio : t⁻¹ * gTerm a (a + t) = Real.arcosh (c / a) := by
          rw [hslope]; ring
        rw [hratio]
        have hc1 : 1 < c / a := (one_lt_div ha).mpr hc.1
        have hle : c / a ≤ (a + |t|) / a := by
          rw [abs_of_pos htp]
          exact div_le_div_of_nonneg_right hc.2.le ha.le
        have harcosh_nonneg : 0 ≤ Real.arcosh (c / a) := by
          rw [Real.arcosh]
          exact Real.log_nonneg (by linarith [Real.sqrt_nonneg ((c / a) ^ 2 - 1)])
        have harcosh_mono : Real.arcosh (c / a) ≤ Real.arcosh ((a + |t|) / a) := by
          rw [Real.arcosh, Real.arcosh]
          apply Real.log_le_log
          · linarith [Real.sqrt_nonneg ((c / a) ^ 2 - 1)]
          · gcongr
        have hgt_abs : a < a + |t| := by linarith [abs_pos.mpr ht]
        simp only [gTermDeriv, hgt_abs, ↓reduceIte]
        exact ⟨harcosh_nonneg, harcosh_mono⟩
      · have htn : t < 0 := lt_of_le_of_ne (not_lt.mp htp) ht
        have hzero : gTerm a (a + t) = 0 := by
          unfold gTerm; simp [not_lt.mpr (by linarith : a + t ≤ a)]
        rw [hzero, mul_zero]
        refine ⟨le_rfl, ?_⟩
        have hgt_abs : a < a + |t| := by linarith [abs_pos.mpr ht]
        simp only [gTermDeriv, hgt_abs, ↓reduceIte, Real.arcosh]
        have h1 : 1 ≤ (a + |t|) / a := (one_le_div ha).mpr hgt_abs.le
        exact Real.log_nonneg (by linarith [Real.sqrt_nonneg (((a + |t|) / a) ^ 2 - 1)])
    have hupper : Tendsto (fun t : ℝ => gTermDeriv a (a + |t|)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ => gTermDeriv a (a + |t|)) :=
        (gTermDeriv_continuous ha).comp (continuous_const.add continuous_abs)
      have h0 : gTermDeriv a a = 0 := by simp [gTermDeriv]
      have hlim : Tendsto (fun t : ℝ => gTermDeriv a (a + |t|)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [h0] using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact hlim.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [smul_eq_mul] using (hbound t ht).1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [smul_eq_mul] using (hbound t ht).2
  · have hnot : ¬ a < x := not_lt.mpr hlt.le
    simp only [gTermDeriv, hnot, ↓reduceIte]
    have hev : gTerm a =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hlt] with t ht
      have hnt : ¬ a < t := not_lt.mpr ht.le
      simp only [gTerm, hnt, ↓reduceIte]
    rw [hev.hasDerivAt_iff]
    exact hasDerivAt_const x 0

/-- Locally near any `λ > 0`, `mainConstant` and `mainConstantDeriv` agree with fixed finite sums
    of `gTerm` and `gTermDeriv` over `1 ≤ k ≤ N`. -/
private lemma mainConstant_eventuallyEq_sum {lam : ℝ} (hlam : 0 < lam) :
    ∃ N : ℕ,
      (mainConstant =ᶠ[𝓝 lam] fun t =>
        (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
          ∑ k ∈ Finset.Icc 1 N, divisorWeight (2 * k) * gTerm (Real.sqrt (8 * (k : ℝ))) t) ∧
      (mainConstantDeriv =ᶠ[𝓝 lam] fun t =>
        (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
          ∑ k ∈ Finset.Icc 1 N, divisorWeight (2 * k) * gTermDeriv (Real.sqrt (8 * (k : ℝ))) t) := by
  refine ⟨Nat.ceil ((lam + 1) ^ 2 / 8) + 1, ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhds (by linarith : lam / 2 < lam) (by linarith : lam < lam + 1)] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold mainConstant
    congr 1
    have hsub : kRange t ⊆ Finset.Icc 1 (Nat.ceil ((lam + 1) ^ 2 / 8) + 1) := by
      intro k hk
      rw [mem_kRange] at hk
      rw [Finset.mem_Icc]
      refine ⟨hk.1, ?_⟩
      have h1 : (k : ℝ) < (lam + 1) ^ 2 / 8 := by
        have ht2 : t ^ 2 < (lam + 1) ^ 2 := by nlinarith [ht.2]
        linarith [hk.2]
      have h2 : k ≤ Nat.ceil ((lam + 1) ^ 2 / 8) := by
        exact_mod_cast le_trans h1.le (Nat.le_ceil _)
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_kRange] at hk
      have hlt : Real.sqrt (8 * (k : ℝ)) < t := by
        have hsq : Real.sqrt (8 * (k : ℝ)) ^ 2 < t ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; exact hk.2
        nlinarith [Real.sqrt_nonneg (8 * (k : ℝ))]
      simp only [gTerm, hlt, ↓reduceIte, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 8 * (k : ℝ))]
    · intro k hk hnot
      have hle : t ≤ Real.sqrt (8 * (k : ℝ)) := by
        by_contra hlt; push Not at hlt
        apply hnot; rw [mem_kRange]
        refine ⟨(Finset.mem_Icc.mp hk).1, ?_⟩
        have hsq : Real.sqrt (8 * (k : ℝ)) ^ 2 < t ^ 2 := by
          nlinarith [Real.sqrt_nonneg (8 * (k : ℝ))]
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hnt : ¬ Real.sqrt (8 * (k : ℝ)) < t := not_lt.mpr hle
      simp only [gTerm, hnt, ↓reduceIte, mul_zero]
  · filter_upwards [Ioo_mem_nhds (by linarith : lam / 2 < lam) (by linarith : lam < lam + 1)] with t ht
    have ht0 : 0 < t := by linarith [ht.1]
    unfold mainConstantDeriv
    congr 1
    have hsub : kRange t ⊆ Finset.Icc 1 (Nat.ceil ((lam + 1) ^ 2 / 8) + 1) := by
      intro k hk
      rw [mem_kRange] at hk
      rw [Finset.mem_Icc]
      refine ⟨hk.1, ?_⟩
      have h1 : (k : ℝ) < (lam + 1) ^ 2 / 8 := by
        have ht2 : t ^ 2 < (lam + 1) ^ 2 := by nlinarith [ht.2]
        linarith [hk.2]
      have h2 : k ≤ Nat.ceil ((lam + 1) ^ 2 / 8) := by
        exact_mod_cast le_trans h1.le (Nat.le_ceil _)
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_kRange] at hk
      have hlt : Real.sqrt (8 * (k : ℝ)) < t := by
        have hsq : Real.sqrt (8 * (k : ℝ)) ^ 2 < t ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; exact hk.2
        nlinarith [Real.sqrt_nonneg (8 * (k : ℝ))]
      simp only [gTermDeriv, hlt, ↓reduceIte]
    · intro k hk hnot
      have hle : t ≤ Real.sqrt (8 * (k : ℝ)) := by
        by_contra hlt; push Not at hlt
        apply hnot; rw [mem_kRange]
        refine ⟨(Finset.mem_Icc.mp hk).1, ?_⟩
        have hsq : Real.sqrt (8 * (k : ℝ)) ^ 2 < t ^ 2 := by
          nlinarith [Real.sqrt_nonneg (8 * (k : ℝ))]
        rwa [Real.sq_sqrt (by positivity)] at hsq
      have hnt : ¬ Real.sqrt (8 * (k : ℝ)) < t := not_lt.mpr hle
      simp only [gTermDeriv, hnt, ↓reduceIte, mul_zero]

/-- **Proposition 5.2 (Part 1 — Derivative formula, eq. (5.2))**:
    For every `λ > 0`, `C` is differentiable at `λ` with derivative `mainConstantDeriv λ`. -/
theorem mainConstant_hasDerivAt {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt mainConstant (mainConstantDeriv lam) lam := by
  obtain ⟨N, hC, hCd⟩ := mainConstant_eventuallyEq_sum hlam
  rw [hC.hasDerivAt_iff, hCd.eq_of_nhds]
  have hsum : HasDerivAt
      (fun t => ∑ k ∈ Finset.Icc 1 N, divisorWeight (2 * k) * gTerm (Real.sqrt (8 * (k : ℝ))) t)
      (∑ k ∈ Finset.Icc 1 N, divisorWeight (2 * k) * gTermDeriv (Real.sqrt (8 * (k : ℝ))) lam)
      lam := by
    refine HasDerivAt.fun_sum fun k hk => ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Icc.mp hk).1; omega)
    have ha_pos : 0 < Real.sqrt (8 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    exact (gTerm_hasDerivAt ha_pos lam).const_mul (divisorWeight (2 * k))
  exact hsum.const_mul ((16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1))

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hadd : Continuous (fun x => f a x + ∑ i ∈ s, f i x) := hfa.add hfs
    simpa [Finset.sum_insert ha] using hadd

/-- **Proposition 5.2 (Part 2 — `C¹` regularity on `(0, ∞)`)**:
    The derivative `mainConstantDeriv` is continuous on `(0, ∞)`. -/
theorem mainConstantDeriv_continuousOn :
    ContinuousOn mainConstantDeriv (Set.Ioi 0) := by
  intro lam hlam
  have hlam_pos : 0 < lam := hlam
  obtain ⟨N, _, hCd⟩ := mainConstant_eventuallyEq_sum hlam_pos
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_congr hCd]
  refine Continuous.continuousAt ?_
  refine continuous_const.mul (continuous_sum_finset (Finset.Icc 1 N) _ fun k hk => ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by have := (Finset.mem_Icc.mp hk).1; omega)
  have ha_pos : 0 < Real.sqrt (8 * (k : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  exact continuous_const.mul (gTermDeriv_continuous ha_pos)

/-! ### First-threshold `(λ - √8)^(3/2)` onset (Proposition 5.2, eq. (5.3)) -/

private lemma sinh_ge_id {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt (fun t => Real.sinh t - t) (Real.cosh t - 1) t := by
    intro t _; exact (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
  have hcont : ContinuousOn (fun t => Real.cosh t - 1) (Set.Icc 0 u) :=
    Real.continuous_cosh.continuousOn.sub continuousOn_const
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hu] at ht))
    (by rw [← Set.uIcc_of_le hu] at hcont; exact hcont.intervalIntegrable)
  simp only [Real.sinh_zero, sub_zero] at hint
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..u, (Real.cosh t - 1) := by
    apply intervalIntegral.integral_nonneg hu
    intro t _; linarith [Real.one_le_cosh t]
  linarith

private lemma sinh_le_mul_cosh {u t : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u) :
    Real.sinh t ≤ t * Real.cosh u := by
  have hderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt Real.sinh (Real.cosh s) s :=
    fun s _ => Real.hasDerivAt_sinh s
  have hcont : ContinuousOn Real.cosh (Set.Icc 0 t) := Real.continuous_cosh.continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv s (by rwa [Set.uIcc_of_le ht0] at hs))
    (by rw [← Set.uIcc_of_le ht0] at hcont; exact hcont.intervalIntegrable)
  simp only [Real.sinh_zero, sub_zero] at hint
  rw [← hint]
  have hle : ∫ s in (0 : ℝ)..t, Real.cosh s ≤ ∫ _ in (0 : ℝ)..t, Real.cosh u := by
    apply intervalIntegral.integral_mono_on ht0
      (by rw [← Set.uIcc_of_le ht0] at hcont; exact hcont.intervalIntegrable)
      intervalIntegrable_const
    intro s hs
    exact Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hs.1, abs_of_nonneg (le_trans ht0 htu)]; exact le_trans hs.2 htu)
  simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle

private lemma tendsto_u_cosh_sub_sinh_div_cube :
    Tendsto (fun u : ℝ => (u * Real.cosh u - Real.sinh u) / u ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hbounds : ∀ u : ℝ, 0 < u →
      (1 / 3 : ℝ) ≤ (u * Real.cosh u - Real.sinh u) / u ^ 3 ∧
      (u * Real.cosh u - Real.sinh u) / u ^ 3 ≤ (1 / 3 : ℝ) * Real.cosh u := by
    intro u hu
    have hderiv : ∀ t ∈ Set.Icc 0 u, HasDerivAt (fun t => t * Real.cosh t - Real.sinh t) (t * Real.sinh t) t := by
      intro t _
      exact ((hasDerivAt_id' t).mul (Real.hasDerivAt_cosh t) |>.sub (Real.hasDerivAt_sinh t)).congr_deriv (by ring)
    have hcont : ContinuousOn (fun t => t * Real.sinh t) (Set.Icc 0 u) :=
      continuousOn_id.mul Real.continuous_sinh.continuousOn
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hu.le] at ht))
      (by rw [← Set.uIcc_of_le hu.le] at hcont; exact hcont.intervalIntegrable)
    simp only [zero_mul, Real.sinh_zero, sub_zero] at hint
    have hint_sq : ∫ t in (0 : ℝ)..u, t ^ 2 = u ^ 3 / 3 := by
      rw [integral_pow]; norm_num
    have hlo : u ^ 3 / 3 ≤ u * Real.cosh u - Real.sinh u := by
      rw [← hint, ← hint_sq]
      apply intervalIntegral.integral_mono_on hu.le
        ((continuous_pow 2).intervalIntegrable 0 u)
        (by rw [← Set.uIcc_of_le hu.le] at hcont; exact hcont.intervalIntegrable)
      intro t ht
      have := sinh_ge_id ht.1
      nlinarith [ht.1]
    have hhi : u * Real.cosh u - Real.sinh u ≤ (u ^ 3 / 3) * Real.cosh u := by
      rw [← hint, ← hint_sq, ← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_mono_on hu.le
        (by rw [← Set.uIcc_of_le hu.le] at hcont; exact hcont.intervalIntegrable)
        (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 u)
      intro t ht
      have := sinh_le_mul_cosh ht.1 ht.2
      dsimp only [Pi.mul_apply]
      nlinarith [ht.1]
    have hu3 : 0 < u ^ 3 := pow_pos hu 3
    constructor
    · rw [le_div_iff₀ hu3]; linarith
    · rw [div_le_iff₀ hu3]; linarith
  have hupper : Tendsto (fun u : ℝ => (1 / 3 : ℝ) * Real.cosh u) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    have h1 : Tendsto (fun u : ℝ => (1 / 3 : ℝ) * Real.cosh u) (𝓝 0) (𝓝 ((1 / 3 : ℝ) * Real.cosh 0)) :=
      (continuous_const.mul Real.continuous_cosh).continuousAt.tendsto
    simpa [Real.cosh_zero] using h1.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu; exact (hbounds u hu).1
  · filter_upwards [self_mem_nhdsWithin] with u hu; exact (hbounds u hu).2

private lemma tendsto_cosh_sub_one_div_sq :
    Tendsto (fun u : ℝ => (Real.cosh u - 1) / u ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hderiv : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  have hsinh_lim : Tendsto (fun y : ℝ => Real.sinh y / y) (𝓝[≠] 0) (𝓝 1) := by
    have h := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, Real.sinh_zero, sub_zero, div_eq_inv_mul] using h
  have hhalf : Tendsto (fun u : ℝ => u / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun u : ℝ => u / 2) := continuous_id.div_const 2
      have hlim : Tendsto (fun u : ℝ => u / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using hcont.continuousAt (x := (0 : ℝ)) |>.tendsto
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      have hu' : 0 < u := hu
      exact ne_of_gt (by linarith : 0 < u / 2)
  have hcomp : Tendsto (fun u : ℝ => (1 / 2 : ℝ) * (Real.sinh (u / 2) / (u / 2)) ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.mul ((hsinh_lim.comp hhalf).pow 2)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  have hdouble : Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
    have h1 := Real.cosh_add (u / 2) (u / 2)
    have h2 := Real.cosh_sq_sub_sinh_sq (u / 2)
    rw [add_halves] at h1
    nlinarith
  rw [hdouble]
  field_simp [hu'.ne']

private lemma divisorWeight_two : divisorWeight 2 = 3 / 2 := by
  unfold divisorWeight
  have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
  rw [hdiv, Finset.sum_pair (by decide)]
  norm_num

/-- **Proposition 5.2 (Part 3 — First-threshold onset, eq. (5.3))**:
    As `λ ↓ √8`,
    `C(λ) / (λ - √8)^(3/2) → (16/3)(2√2 - 1) · 2^(-1/4)`. -/
theorem mainConstant_onset :
    Tendsto (fun lam : ℝ => mainConstant lam / (lam - Real.sqrt 8) ^ ((3 : ℝ) / 2))
      (𝓝[>] (Real.sqrt 8))
      (𝓝 ((16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) * (2 : ℝ) ^ (-(1 : ℝ) / 4))) := by
  set a : ℝ := Real.sqrt 8
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have ha_lt_4 : a < 4 := by
    have : a ^ 2 < 4 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith
  have hu_tendsto : Tendsto (fun lam : ℝ => Real.arcosh (lam / a)) (𝓝[>] a) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun lam : ℝ => Real.log (lam / a + Real.sqrt ((lam / a) ^ 2 - 1))) a := by
        refine ContinuousAt.log ?_ ?_
        · exact (continuous_id.div_const a).continuousAt.add
            ((((continuous_id.div_const a).pow 2).sub continuous_const).sqrt).continuousAt
        · simp [ha_pos.ne']
      have h0 : Real.log (a / a + Real.sqrt ((a / a) ^ 2 - 1)) = 0 := by simp [ha_pos.ne']
      rw [← h0]
      have heq : (fun lam : ℝ => Real.arcosh (lam / a)) =
          fun lam => Real.log (lam / a + Real.sqrt ((lam / a) ^ 2 - 1)) := by
        ext lam; rw [Real.arcosh]
      rw [heq]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam hlam
      have hx1 : 1 < lam / a := (one_lt_div ha_pos).mpr hlam
      rw [Set.mem_Ioi, Real.arcosh]
      exact Real.log_pos (by linarith [Real.sqrt_nonneg ((lam / a) ^ 2 - 1)])
  have hratio_u : Tendsto
      (fun u : ℝ => ((u * Real.cosh u - Real.sinh u) / u ^ 3) /
        ((Real.cosh u - 1) / u ^ 2) ^ ((3 : ℝ) / 2))
      (𝓝[>] 0)
      (𝓝 ((1 / 3 : ℝ) / (1 / 2 : ℝ) ^ ((3 : ℝ) / 2))) := by
    refine tendsto_u_cosh_sub_sinh_div_cube.div ?_ ?_
    · exact tendsto_cosh_sub_one_div_sq.rpow_const (Or.inl (by norm_num))
    · exact ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  set K : ℝ := (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) * (3 / 2 : ℝ) * a ^ (-(1 : ℝ) / 2)
  have hscaled : Tendsto
      (fun lam : ℝ => K *
        (((Real.arcosh (lam / a) * Real.cosh (Real.arcosh (lam / a)) - Real.sinh (Real.arcosh (lam / a))) /
            (Real.arcosh (lam / a)) ^ 3) /
          ((Real.cosh (Real.arcosh (lam / a)) - 1) / (Real.arcosh (lam / a)) ^ 2) ^ ((3 : ℝ) / 2)))
      (𝓝[>] a)
      (𝓝 (K * ((1 / 3 : ℝ) / (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)))) :=
    tendsto_const_nhds.mul (hratio_u.comp hu_tendsto)
  have hconst_eq : K * ((1 / 3 : ℝ) / (1 / 2 : ℝ) ^ ((3 : ℝ) / 2)) =
      (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) * (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have ha_pow : a = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
      dsimp [a]
      rw [Real.sqrt_eq_rpow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul h2pos.le]
      norm_num
    have ha_inv : a ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 4) := by
      rw [ha_pow, ← Real.rpow_mul h2pos.le]; norm_num
    have hhalf_pow : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [one_div, Real.inv_rpow h2pos.le, ← Real.rpow_neg h2pos.le]; congr 1; ring
    have hcomb : (2 : ℝ) ^ (-(3 : ℝ) / 4) * ((1 / 3 : ℝ) / (2 : ℝ) ^ (-(3 : ℝ) / 2)) * (3 / 2 : ℝ) =
        (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
      have hdiv_rpow : (2 : ℝ) ^ (-(3 : ℝ) / 4) / (2 : ℝ) ^ (-(3 : ℝ) / 2) = (2 : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_sub h2pos]; norm_num
      have hhalf2 : (2 : ℝ) ^ ((3 : ℝ) / 4) / 2 = (2 : ℝ) ^ (-(1 : ℝ) / 4) := by
        conv_lhs => rhs; rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num]
        rw [← Real.rpow_sub h2pos]; norm_num
      calc (2 : ℝ) ^ (-(3 : ℝ) / 4) * ((1 / 3 : ℝ) / (2 : ℝ) ^ (-(3 : ℝ) / 2)) * (3 / 2 : ℝ)
          = ((2 : ℝ) ^ (-(3 : ℝ) / 4) / (2 : ℝ) ^ (-(3 : ℝ) / 2)) / 2 := by ring
        _ = (2 : ℝ) ^ ((3 : ℝ) / 4) / 2 := by rw [hdiv_rpow]
        _ = (2 : ℝ) ^ (-(1 : ℝ) / 4) := hhalf2
    calc K * ((1 / 3 : ℝ) / (1 / 2 : ℝ) ^ ((3 : ℝ) / 2))
        = (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
            ((2 : ℝ) ^ (-(3 : ℝ) / 4) * ((1 / 3 : ℝ) / (2 : ℝ) ^ (-(3 : ℝ) / 2)) * (3 / 2 : ℝ)) := by
          dsimp [K]; rw [ha_inv, hhalf_pow]; ring
      _ = (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) * (2 : ℝ) ^ (-(1 : ℝ) / 4) := by rw [hcomb]
  rw [hconst_eq] at hscaled
  refine hscaled.congr' ?_
  have hmem : Set.Ioo a 4 ∈ 𝓝[>] a := Ioo_mem_nhdsGT ha_lt_4
  filter_upwards [hmem] with lam hlam
  have hlam_gt : a < lam := hlam.1
  have hlam_lt : lam < 4 := hlam.2
  have hkRange_eq : kRange lam = {1} := by
    ext k
    simp only [mem_kRange, Finset.mem_singleton]
    have hsq_lo : 8 < lam ^ 2 := by
      have := mul_self_lt_mul_self ha_pos.le hlam_gt
      rwa [Real.mul_self_sqrt (by norm_num), ← sq] at this
    have hsq_hi : lam ^ 2 < 16 := by nlinarith
    constructor
    · rintro ⟨hk1, hklt⟩
      have hk_lt2 : k < 2 := by
        by_contra hge; push Not at hge
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        linarith
      omega
    · rintro rfl; exact ⟨le_rfl, by push_cast; linarith⟩
  have hC_eq : mainConstant lam =
      (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) * (3 / 2 : ℝ) *
        (lam * Real.arcosh (lam / a) - Real.sqrt (lam ^ 2 - 8)) := by
    unfold mainConstant
    rw [hkRange_eq, Finset.sum_singleton]
    simp only [Nat.cast_one, mul_one, divisorWeight_two]
    dsimp [a]; ring
  set u := Real.arcosh (lam / a)
  have hx1 : 1 < lam / a := (one_lt_div ha_pos).mpr hlam_gt
  have hu_pos : 0 < u := by
    dsimp [u]; rw [Real.arcosh]
    exact Real.log_pos (by linarith [Real.sqrt_nonneg ((lam / a) ^ 2 - 1)])
  have hcosh : Real.cosh u = lam / a := Real.cosh_arcosh hx1.le
  have hsinh : Real.sinh u = Real.sqrt ((lam / a) ^ 2 - 1) := by
    have h1 : Real.sinh u ^ 2 = (lam / a) ^ 2 - 1 := by
      have := Real.cosh_sq_sub_sinh_sq u; rw [hcosh] at this; linarith
    rw [← Real.sqrt_sq (Real.sinh_nonneg_iff.mpr hu_pos.le), h1]
  have hlam_eq : lam = a * Real.cosh u := by rw [hcosh]; field_simp [ha_pos.ne']
  have ha_sq : a ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hrad_eq : Real.sqrt (lam ^ 2 - 8) = a * Real.sinh u := by
    rw [hsinh]
    conv_rhs => lhs; rw [← Real.sqrt_sq ha_pos.le]
    rw [← Real.sqrt_mul (sq_nonneg a)]
    congr 1; field_simp [ha_pos.ne']; rw [ha_sq]
  have hnum : lam * u - Real.sqrt (lam ^ 2 - 8) = a * (u * Real.cosh u - Real.sinh u) := by
    rw [hrad_eq, hlam_eq]; ring
  have hdiff : lam - a = a * (Real.cosh u - 1) := by rw [hlam_eq]; ring
  have hcosh_sub_pos : 0 < Real.cosh u - 1 := by
    rw [hcosh]; linarith
  have hpow_diff : (lam - a) ^ ((3 : ℝ) / 2) =
      a ^ ((3 : ℝ) / 2) * (((Real.cosh u - 1) / u ^ 2) ^ ((3 : ℝ) / 2) * u ^ 3) := by
    rw [hdiff, Real.mul_rpow ha_pos.le hcosh_sub_pos.le]
    congr 1
    have h1 : Real.cosh u - 1 = ((Real.cosh u - 1) / u ^ 2) * u ^ 2 := by
      field_simp [hu_pos.ne']
    conv_lhs => rw [h1]
    rw [Real.mul_rpow (by positivity) (sq_nonneg u)]
    congr 1
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
    norm_num
  have ha_ratio : a / a ^ ((3 : ℝ) / 2) = a ^ (-(1 : ℝ) / 2) := by
    conv_lhs => lhs; rw [show a = a ^ (1 : ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_sub ha_pos]; norm_num
  rw [hC_eq, hnum, hpow_diff]
  dsimp [K]
  have hne_u3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu_pos.ne'
  have hne_apow : a ^ ((3 : ℝ) / 2) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ha_pos _)
  have hne_cpow : ((Real.cosh u - 1) / u ^ 2) ^ ((3 : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
  rw [← ha_ratio]
  field_simp [hne_u3, hne_apow, hne_cpow]

#print axioms mainConstant_hasDerivAt
#print axioms mainConstantDeriv_continuousOn
#print axioms mainConstant_onset

end CriticalScaleSquareEnergy
