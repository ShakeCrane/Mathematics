import CriticalScaleSquareEnergy.Defs

open Real Set MeasureTheory intervalIntegral

namespace CriticalScaleSquareEnergy

/-- The exponential threshold ratio `α = exp(arcosh(λ / (2 √q))) > 1`. -/
noncomputable def alpha (q lam : ℝ) : ℝ :=
  Real.exp (Real.arcosh (lam / (2 * Real.sqrt q)))

noncomputable def s0 (q lam : ℝ) : ℝ := Real.sqrt q / alpha q lam
noncomputable def s1 (q lam : ℝ) : ℝ := Real.sqrt (2 * q) / alpha q lam
noncomputable def s2 (q lam : ℝ) : ℝ := Real.sqrt q * alpha q lam
noncomputable def s3 (q lam : ℝ) : ℝ := Real.sqrt (2 * q) * alpha q lam

noncomputable def tLo (q lam s : ℝ) : ℝ := max (q / s) (s / (alpha q lam) ^ 2)
noncomputable def tHi (q lam s : ℝ) : ℝ := min (2 * q / s) (s * (alpha q lam) ^ 2)

/-- Explicit 1D antiderivative in `t` of `λ √(st/q) - s - t`. -/
noncomputable def innerAntideriv (q lam s t : ℝ) : ℝ :=
  (2 / 3 : ℝ) * (lam / Real.sqrt q) * Real.sqrt s * (t * Real.sqrt t) - s * t - t ^ 2 / 2

/-- The 1D inner integral `G_{q,λ}(s) = ∫_{tLo(s)}^{tHi(s)} (λ √(st/q) - s - t) dt`. -/
noncomputable def innerIntegral (q lam s : ℝ) : ℝ :=
  ∫ t in tLo q lam s..tHi q lam s, (lam * Real.sqrt (s * t / q) - s - t)

lemma alpha_pos (q lam : ℝ) : 0 < alpha q lam := Real.exp_pos _

lemma alpha_gt_one {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    1 < alpha q lam := by
  unfold alpha
  have hdiv : 1 < lam / (2 * Real.sqrt q) := (one_lt_div (by positivity)).mpr hlam
  rw [Real.arcosh, Real.exp_log]
  · have hnn : 0 ≤ Real.sqrt ((lam / (2 * Real.sqrt q)) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  · have hnn : 0 ≤ Real.sqrt ((lam / (2 * Real.sqrt q)) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith

lemma alpha_add_inv {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    alpha q lam + (alpha q lam)⁻¹ = lam / Real.sqrt q := by
  have hdiv : 1 ≤ lam / (2 * Real.sqrt q) := le_of_lt ((one_lt_div (by positivity)).mpr hlam)
  have hcosh : Real.cosh (Real.arcosh (lam / (2 * Real.sqrt q))) = lam / (2 * Real.sqrt q) :=
    Real.cosh_arcosh hdiv
  rw [Real.cosh_eq] at hcosh
  have hexp : Real.exp (-Real.arcosh (lam / (2 * Real.sqrt q))) = (alpha q lam)⁻¹ := by
    rw [Real.exp_neg]; rfl
  change (alpha q lam + Real.exp (-Real.arcosh (lam / (2 * Real.sqrt q)))) / 2 =
    lam / (2 * Real.sqrt q) at hcosh
  rw [hexp] at hcosh
  have h2 : alpha q lam + (alpha q lam)⁻¹ = 2 * (lam / (2 * Real.sqrt q)) := by linarith
  rw [h2]
  have hsqq : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  field_simp [hsqq]

lemma alpha_sub_inv {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    alpha q lam - (alpha q lam)⁻¹ = Real.sqrt (lam ^ 2 - 4 * q) / Real.sqrt q := by
  have ha1 : 1 < alpha q lam := alpha_gt_one hq hlam
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have hsum := alpha_add_inv hq hlam
  have hsq : (alpha q lam - (alpha q lam)⁻¹) ^ 2 = (lam ^ 2 - 4 * q) / q := by
    have h1 : (alpha q lam - (alpha q lam)⁻¹) ^ 2 = (alpha q lam + (alpha q lam)⁻¹) ^ 2 - 4 := by
      field_simp [ha0.ne']; ring
    rw [h1, hsum, div_pow, Real.sq_sqrt hq.le]
    field_simp [hq.ne']
  have hnn1 : 0 ≤ alpha q lam - (alpha q lam)⁻¹ := by
    have : (alpha q lam)⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha1
    linarith
  have hnn2 : 0 ≤ Real.sqrt (lam ^ 2 - 4 * q) / Real.sqrt q := by positivity
  have hlam2 : 4 * q ≤ lam ^ 2 := by
    have h1 : (2 * Real.sqrt q) ^ 2 ≤ lam ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg q]) hlam.le
    rw [mul_pow, Real.sq_sqrt hq.le] at h1
    linarith
  have hsq2 : (Real.sqrt (lam ^ 2 - 4 * q) / Real.sqrt q) ^ 2 = (lam ^ 2 - 4 * q) / q := by
    rw [div_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hq.le]
  nlinarith [sq_nonneg ((alpha q lam - (alpha q lam)⁻¹) - Real.sqrt (lam ^ 2 - 4 * q) / Real.sqrt q)]

lemma s_bounds_order {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    0 < s0 q lam ∧ s0 q lam < s1 q lam ∧ s0 q lam < s2 q lam ∧
    s1 q lam < s3 q lam ∧ s2 q lam < s3 q lam := by
  have ha1 : 1 < alpha q lam := alpha_gt_one hq hlam
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq2 : Real.sqrt q < Real.sqrt (2 * q) := Real.sqrt_lt_sqrt hq.le (by linarith)
  refine ⟨by unfold s0; positivity, ?_, ?_, ?_, ?_⟩
  · unfold s0 s1; exact div_lt_div_of_pos_right hsq2 ha0
  · unfold s0 s2
    rw [div_lt_iff₀ ha0]
    nlinarith [one_lt_pow₀ ha1 (by norm_num : 2 ≠ 0)]
  · unfold s1 s3
    rw [div_lt_iff₀ ha0]
    have hsq2p : 0 < Real.sqrt (2 * q) := Real.sqrt_pos.mpr (by linarith)
    nlinarith [one_lt_pow₀ ha1 (by norm_num : 2 ≠ 0)]
  · unfold s2 s3; exact mul_lt_mul_of_pos_right hsq2 ha0

lemma tLo_le_tHi {q lam s : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam)
    (hs0 : s0 q lam ≤ s) (hs3 : s ≤ s3 q lam) :
    tLo q lam s ≤ tHi q lam s := by
  have ha1 : 1 < alpha q lam := alpha_gt_one hq hlam
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have hs_pos : 0 < s := lt_of_lt_of_le (s_bounds_order hq hlam).1 hs0
  unfold tLo tHi
  refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
  · exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
  · rw [div_le_iff₀ hs_pos]
    unfold s0 at hs0
    have h1 : Real.sqrt q ≤ s * alpha q lam := (div_le_iff₀ ha0).mp hs0
    have h2 : q ≤ (s * alpha q lam) ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg q) h1
      rwa [Real.mul_self_sqrt hq.le, ← sq] at this
    linarith
  · rw [div_le_div_iff₀ (pow_pos ha0 2) hs_pos]
    unfold s3 at hs3
    have h2 : s ^ 2 ≤ (Real.sqrt (2 * q) * alpha q lam) ^ 2 :=
      sq_le_sq' (by linarith) hs3
    rw [mul_pow, Real.sq_sqrt (by linarith)] at h2
    linarith
  · have h1 : (alpha q lam)⁻¹ ^ 2 ≤ (alpha q lam) ^ 2 := by
      have : (alpha q lam)⁻¹ ≤ alpha q lam := by
        have := inv_lt_one_of_one_lt₀ ha1; linarith
      nlinarith [inv_nonneg.mpr ha0.le]
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left h1 hs_pos.le

lemma tLo_pos {q lam s : ℝ} (hq : 0 < q) (hs : 0 < s) : 0 < tLo q lam s :=
  lt_of_lt_of_le (div_pos hq hs) (le_max_left _ _)

/-- Exact characterization of the positive support of `F_{q,λ}(s, t)` for `s, t > 0`. -/
lemma weightF_eq_ite {q lam s t : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam)
    (hs : 0 < s) (ht : 0 < t) :
    weightF q lam s t =
      if tLo q lam s ≤ t ∧ t ≤ tHi q lam s then lam * Real.sqrt (s * t / q) - s - t else 0 := by
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have hsum := alpha_add_inv hq hlam
  have hpos_iff : 0 ≤ lam * Real.sqrt (s * t / q) - s - t ↔
      s / (alpha q lam) ^ 2 ≤ t ∧ t ≤ s * (alpha q lam) ^ 2 := by
    have hst : Real.sqrt (s * t / q) = Real.sqrt s * Real.sqrt t / Real.sqrt q := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hs.le]
    have hfact : lam * Real.sqrt (s * t / q) - s - t =
        (alpha q lam * Real.sqrt s - Real.sqrt t) * (Real.sqrt t - (alpha q lam)⁻¹ * Real.sqrt s) := by
      rw [hst]
      have h1 : lam / Real.sqrt q = alpha q lam + (alpha q lam)⁻¹ := hsum.symm
      have h2 : lam * (Real.sqrt s * Real.sqrt t / Real.sqrt q) =
          (alpha q lam + (alpha q lam)⁻¹) * (Real.sqrt s * Real.sqrt t) := by
        rw [← h1]; ring
      rw [h2]
      have h3 : (alpha q lam) * (alpha q lam)⁻¹ = 1 := mul_inv_cancel₀ ha0.ne'
      have hsq_s : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs.le
      have hsq_t : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
      calc
        (alpha q lam + (alpha q lam)⁻¹) * (Real.sqrt s * Real.sqrt t) - s - t
          = (alpha q lam + (alpha q lam)⁻¹) * (Real.sqrt s * Real.sqrt t) -
            1 * (Real.sqrt s * Real.sqrt s) - (Real.sqrt t * Real.sqrt t) := by
              rw [hsq_s, hsq_t, one_mul]
        _ = (alpha q lam + (alpha q lam)⁻¹) * (Real.sqrt s * Real.sqrt t) -
            (alpha q lam * (alpha q lam)⁻¹) * (Real.sqrt s * Real.sqrt s) -
            (Real.sqrt t * Real.sqrt t) := by rw [h3]
        _ = _ := by ring
    rw [hfact]
    have hsq_lo : s / (alpha q lam) ^ 2 ≤ t ↔ (alpha q lam)⁻¹ * Real.sqrt s ≤ Real.sqrt t := by
      have hl : (alpha q lam)⁻¹ * Real.sqrt s = Real.sqrt (s / (alpha q lam) ^ 2) := by
        rw [Real.sqrt_div hs.le, Real.sqrt_sq ha0.le, div_eq_inv_mul]
      rw [hl]
      exact ⟨fun h => Real.sqrt_le_sqrt h, fun h => by
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) h
        rwa [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt ht.le] at this⟩
    have hsq_hi : t ≤ s * (alpha q lam) ^ 2 ↔ Real.sqrt t ≤ alpha q lam * Real.sqrt s := by
      have hr : alpha q lam * Real.sqrt s = Real.sqrt (s * (alpha q lam) ^ 2) := by
        rw [Real.sqrt_mul hs.le, Real.sqrt_sq ha0.le, mul_comm]
      rw [hr]
      exact ⟨fun h => Real.sqrt_le_sqrt h, fun h => by
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) h
        rwa [Real.mul_self_sqrt ht.le, Real.mul_self_sqrt (by positivity)] at this⟩
    rw [hsq_lo, hsq_hi]
    have hlt_a : (alpha q lam)⁻¹ * Real.sqrt s < alpha q lam * Real.sqrt s := by
      have ha1 := alpha_gt_one hq hlam
      have : (alpha q lam)⁻¹ < alpha q lam := by
        have := inv_lt_one_of_one_lt₀ ha1; linarith
      exact mul_lt_mul_of_pos_right this (Real.sqrt_pos.mpr hs)
    constructor
    · intro hprod
      rcases mul_nonneg_iff.mp hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    · rintro ⟨h1, h2⟩
      exact mul_nonneg (by linarith) (by linarith)
  have hst_iff : (q ≤ s * t ∧ s * t ≤ 2 * q) ↔ (q / s ≤ t ∧ t ≤ 2 * q / s) := by
    rw [div_le_iff₀ hs, le_div_iff₀ hs, mul_comm t s]
  unfold weightF tLo tHi
  by_cases h1 : q ≤ s * t ∧ s * t ≤ 2 * q
  · rw [if_pos h1]
    have h1' := hst_iff.mp h1
    by_cases h2 : 0 ≤ lam * Real.sqrt (s * t / q) - s - t
    · have h2' := hpos_iff.mp h2
      rw [max_eq_right h2, if_pos ⟨max_le h1'.1 h2'.1, le_min h1'.2 h2'.2⟩]
    · push_neg at h2
      rw [max_eq_left h2.le, if_neg]
      rintro ⟨hlo, hhi⟩
      have h2' : 0 ≤ lam * Real.sqrt (s * t / q) - s - t :=
        hpos_iff.mpr ⟨le_trans (le_max_right _ _) hlo, le_trans hhi (min_le_right _ _)⟩
      linarith
  · rw [if_neg h1, if_neg]
    rintro ⟨hlo, hhi⟩
    exact h1 (hst_iff.mpr ⟨le_trans (le_max_left _ _) hlo, le_trans hhi (min_le_left _ _)⟩)

/-- Derivative of `innerAntideriv` in `t` for `t > 0`. -/
lemma hasDerivAt_innerAntideriv {q lam s t : ℝ} (hq : 0 < q) (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun x => innerAntideriv q lam s x) (lam * Real.sqrt (s * t / q) - s - t) t := by
  unfold innerAntideriv
  have hd_tsqrt : HasDerivAt (fun x => x * Real.sqrt x) ((3 / 2 : ℝ) * Real.sqrt t) t := by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h2 := Real.hasDerivAt_sqrt ht.ne'
    have h3 := h1.mul h2
    convert h3 using 1
    have hsqt : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp [hsqt]
    rw [Real.sq_sqrt ht.le]
    ring
  have hA := hd_tsqrt.const_mul ((2 / 3 : ℝ) * (lam / Real.sqrt q) * Real.sqrt s)
  have hB : HasDerivAt (fun x : ℝ => s * x) s t := by
    simpa using (hasDerivAt_id t).const_mul s
  have hC : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
    have := (hasDerivAt_pow 2 t).div_const 2
    convert this using 1; ring
  convert (hA.sub hB).sub hC using 1
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul hs.le]
  ring

/-- Evaluation of the 1D inner integral via the Fundamental Theorem of Calculus. -/
lemma innerIntegral_eq {q lam s : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam)
    (hs0 : s0 q lam ≤ s) (hs3 : s ≤ s3 q lam) :
    innerIntegral q lam s =
      innerAntideriv q lam s (tHi q lam s) - innerAntideriv q lam s (tLo q lam s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (s_bounds_order hq hlam).1 hs0
  have hle : tLo q lam s ≤ tHi q lam s := tLo_le_tHi hq hlam hs0 hs3
  have htlo_pos : 0 < tLo q lam s := tLo_pos hq hs_pos
  unfold innerIntegral
  refine integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
  · rw [Set.uIcc_of_le hle] at ht
    exact hasDerivAt_innerAntideriv hq hs_pos (lt_of_lt_of_le htlo_pos ht.1)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    refine ((continuousOn_const.mul (ContinuousOn.sqrt ?_)).sub continuousOn_const).sub continuousOn_id
    exact (continuousOn_const.mul continuousOn_id).div_const q

/-- Helper: integral of `c * s^2` on `[a, b]`. -/
lemma integral_const_mul_sq (c a b : ℝ) :
    ∫ s in a..b, c * s ^ 2 = c * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

/-- Helper: integral of `Φ(s, c * s)` on `[a, b]` for `0 < a ≤ b` and `c > 0`. -/
lemma integral_innerAntideriv_lin {q lam c a b : ℝ} (hq : 0 < q) (hc : 0 < c)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, innerAntideriv q lam s (s * c) =
      ((2 / 3 : ℝ) * (lam / Real.sqrt q) * (c * Real.sqrt c) - c - c ^ 2 / 2) *
        (b ^ 3 - a ^ 3) / 3 := by
  have hcongr : Set.EqOn (fun s => innerAntideriv q lam s (s * c))
      (fun s => ((2 / 3 : ℝ) * (lam / Real.sqrt q) * (c * Real.sqrt c) - c - c ^ 2 / 2) * s ^ 2)
      (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    dsimp only
    unfold innerAntideriv
    rw [Real.sqrt_mul hs_pos.le]
    have hsqs : Real.sqrt s * Real.sqrt s = s := Real.mul_self_sqrt hs_pos.le
    calc
      (2 / 3 : ℝ) * (lam / Real.sqrt q) * Real.sqrt s * (s * c * (Real.sqrt s * Real.sqrt c)) -
          s * (s * c) - (s * c) ^ 2 / 2
        = (2 / 3 : ℝ) * (lam / Real.sqrt q) * (c * Real.sqrt c) * (s * (Real.sqrt s * Real.sqrt s)) -
          c * s ^ 2 - (c ^ 2 / 2) * s ^ 2 := by ring
      _ = _ := by rw [hsqs]; ring
  rw [intervalIntegral.integral_congr hcongr, integral_const_mul_sq]

/-- Helper: integral of `Φ(s, C / s)` on `[a, b]` for `0 < a ≤ b` and `C > 0`. -/
lemma integral_innerAntideriv_hyp {q lam C a b : ℝ} (hq : 0 < q) (hC : 0 < C)
    (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, innerAntideriv q lam s (C / s) =
      (2 / 3 : ℝ) * (lam / Real.sqrt q) * (C * Real.sqrt C) * Real.log (b / a) -
        C * (b - a) - (C ^ 2 / 2) * (a⁻¹ - b⁻¹) := by
  have hcongr : Set.EqOn (fun s => innerAntideriv q lam s (C / s))
      (fun s => (2 / 3 : ℝ) * (lam / Real.sqrt q) * (C * Real.sqrt C) * s⁻¹ - C -
        (C ^ 2 / 2) * (s ^ 2)⁻¹)
      (Set.uIcc a b) := by
    intro s hs
    rw [Set.uIcc_of_le hab] at hs
    have hs_pos : 0 < s := lt_of_lt_of_le ha hs.1
    have hsqs : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs_pos).ne'
    dsimp only
    unfold innerAntideriv
    rw [Real.sqrt_div hC.le]
    field_simp [hs_pos.ne', hsqs]
  rw [intervalIntegral.integral_congr hcongr]
  have h0 : (0 : ℝ) ∉ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]; rintro ⟨h1, _⟩; linarith
  have hi1 : IntervalIntegrable (fun s : ℝ => (2 / 3 : ℝ) * (lam / Real.sqrt q) * (C * Real.sqrt C) * s⁻¹) volume a b :=
    (ContinuousOn.inv₀ continuousOn_id (fun x hx => ne_of_mem_of_not_mem hx h0) |>.const_mul _).intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ => C) volume a b := intervalIntegrable_const
  have hi3 : IntervalIntegrable (fun s : ℝ => (C ^ 2 / 2) * (s ^ 2)⁻¹) volume a b :=
    (ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (ne_of_mem_of_not_mem hx h0)) |>.const_mul _).intervalIntegrable
  rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
  have hsq_int : ∫ s in a..b, (s ^ 2)⁻¹ = a⁻¹ - b⁻¹ := by
    have h := integral_eq_sub_of_hasDerivAt (a := a) (b := b) (f := fun s => -s⁻¹)
      (f' := fun s => (s ^ 2)⁻¹)
      (fun x hx => by
        have hx0 : x ≠ 0 := ne_of_mem_of_not_mem hx h0
        have hd := (hasDerivAt_inv hx0).neg
        convert hd using 1
        ring)
      (ContinuousOn.inv₀ (continuousOn_id.pow 2) (fun x hx => pow_ne_zero 2 (ne_of_mem_of_not_mem hx h0))).intervalIntegrable
    rw [h]; ring
  rw [hsq_int, smul_eq_mul]
  ring

/-- Lemma 4.1 (Main integral evaluation):
    `∫_{s0}^{s3} G_{q,λ}(s) ds = (4q/3)(2√2 - 1)(λ arcosh(λ/(2√q)) - √(λ² - 4q))`. -/
theorem main_integral_eval {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    ∫ s in s0 q lam..s3 q lam, innerIntegral q lam s = mainIntegralFormula q lam := by
  have hord := s_bounds_order hq hlam
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have ha1 : 1 < alpha q lam := alpha_gt_one hq hlam
  have hsqq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  -- Rewrite `innerIntegral` as `Φ(s, tHi) - Φ(s, tLo)` on `[s0, s3]`.
  have hcongr : Set.EqOn (innerIntegral q lam)
      (fun s => innerAntideriv q lam s (tHi q lam s) - innerAntideriv q lam s (tLo q lam s))
      (Set.uIcc (s0 q lam) (s3 q lam)) := by
    intro s hs
    rw [Set.uIcc_of_le (le_trans hord.2.1.le hord.2.2.2.1.le)] at hs
    exact innerIntegral_eq hq hlam hs.1 hs.2
  rw [intervalIntegral.integral_congr hcongr]
  have hcont_hi : ContinuousOn (fun s => innerAntideriv q lam s (tHi q lam s))
      (Set.Icc (s0 q lam) (s3 q lam)) := by
    have hdiv_hi : ContinuousOn (fun x => 2 * q / x) (Set.Icc (s0 q lam) (s3 q lam)) :=
      continuousOn_const.div continuousOn_id (fun x hx => (lt_of_lt_of_le hord.1 hx.1).ne')
    have htHi_cont : ContinuousOn (tHi q lam) (Set.Icc (s0 q lam) (s3 q lam)) :=
      fun x hx => (hdiv_hi x hx).min ((continuousOn_id.mul continuousOn_const) x hx)
    unfold innerAntideriv
    refine (((continuousOn_const.mul (ContinuousOn.sqrt continuousOn_id)).mul
      (htHi_cont.mul (ContinuousOn.sqrt htHi_cont))).sub (continuousOn_id.mul htHi_cont)).sub
      ((htHi_cont.pow 2).div_const 2)
  have hcont_lo : ContinuousOn (fun s => innerAntideriv q lam s (tLo q lam s))
      (Set.Icc (s0 q lam) (s3 q lam)) := by
    have hdiv_lo : ContinuousOn (fun x => q / x) (Set.Icc (s0 q lam) (s3 q lam)) :=
      continuousOn_const.div continuousOn_id (fun x hx => (lt_of_lt_of_le hord.1 hx.1).ne')
    have htLo_cont : ContinuousOn (tLo q lam) (Set.Icc (s0 q lam) (s3 q lam)) :=
      fun x hx => (hdiv_lo x hx).max ((continuousOn_id.div_const _) x hx)
    unfold innerAntideriv
    refine (((continuousOn_const.mul (ContinuousOn.sqrt continuousOn_id)).mul
      (htLo_cont.mul (ContinuousOn.sqrt htLo_cont))).sub (continuousOn_id.mul htLo_cont)).sub
      ((htLo_cont.pow 2).div_const 2)
  have hle03 : s0 q lam ≤ s3 q lam := le_trans hord.2.1.le hord.2.2.2.1.le
  rw [intervalIntegral.integral_sub
    (by rw [← Set.uIcc_of_le hle03] at hcont_hi; exact hcont_hi.intervalIntegrable)
    (by rw [← Set.uIcc_of_le hle03] at hcont_lo; exact hcont_lo.intervalIntegrable)]
  -- Split `tHi` at `s1` and `tLo` at `s2`.
  have hsplit_hi : ∫ s in s0 q lam..s3 q lam, innerAntideriv q lam s (tHi q lam s) =
      (∫ s in s0 q lam..s1 q lam, innerAntideriv q lam s (s * (alpha q lam) ^ 2)) +
      (∫ s in s1 q lam..s3 q lam, innerAntideriv q lam s (2 * q / s)) := by
    have hi_a : IntervalIntegrable (fun s => innerAntideriv q lam s (tHi q lam s)) volume (s0 q lam) (s1 q lam) :=
      (hcont_hi.mono (Set.Icc_subset_Icc_right hord.2.2.2.1.le)).intervalIntegrable_of_Icc hord.2.1.le
    have hi_b : IntervalIntegrable (fun s => innerAntideriv q lam s (tHi q lam s)) volume (s1 q lam) (s3 q lam) :=
      (hcont_hi.mono (Set.Icc_subset_Icc_left hord.2.1.le)).intervalIntegrable_of_Icc hord.2.2.2.1.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_a hi_b]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hord.2.1.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hord.1 hs.1
      have hmin : tHi q lam s = s * (alpha q lam) ^ 2 := by
        unfold tHi
        rw [min_eq_right]
        rw [le_div_iff₀ hs_pos]
        have h1 : s ^ 2 ≤ (s1 q lam) ^ 2 := sq_le_sq' (by linarith) hs.2
        unfold s1 at h1
        rw [div_pow, Real.sq_sqrt (by linarith)] at h1
        have h2 := (le_div_iff₀ (pow_pos ha0 2)).mp h1
        linarith
      rw [hmin]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hord.2.2.2.1.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans hord.1 hord.2.1) hs.1
      have hmin : tHi q lam s = 2 * q / s := by
        unfold tHi
        rw [min_eq_left]
        rw [div_le_iff₀ hs_pos]
        have h1 : (s1 q lam) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs.1
        unfold s1 at h1
        rw [div_pow, Real.sq_sqrt (by linarith)] at h1
        have h2 := (div_le_iff₀ (pow_pos ha0 2)).mp h1
        linarith
      rw [hmin]
  have hsplit_lo : ∫ s in s0 q lam..s3 q lam, innerAntideriv q lam s (tLo q lam s) =
      (∫ s in s0 q lam..s2 q lam, innerAntideriv q lam s (q / s)) +
      (∫ s in s2 q lam..s3 q lam, innerAntideriv q lam s (s * ((alpha q lam) ^ 2)⁻¹)) := by
    have lo_a : IntervalIntegrable (fun s => innerAntideriv q lam s (tLo q lam s)) volume (s0 q lam) (s2 q lam) :=
      (hcont_lo.mono (Set.Icc_subset_Icc_right hord.2.2.2.2.le)).intervalIntegrable_of_Icc hord.2.2.1.le
    have lo_b : IntervalIntegrable (fun s => innerAntideriv q lam s (tLo q lam s)) volume (s2 q lam) (s3 q lam) :=
      (hcont_lo.mono (Set.Icc_subset_Icc_left hord.2.2.1.le)).intervalIntegrable_of_Icc hord.2.2.2.2.le
    rw [← intervalIntegral.integral_add_adjacent_intervals lo_a lo_b]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hord.2.2.1.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le hord.1 hs.1
      have hmax : tLo q lam s = q / s := by
        unfold tLo
        rw [max_eq_left]
        rw [div_le_div_iff₀ (pow_pos ha0 2) hs_pos]
        have h1 : s ^ 2 ≤ (s2 q lam) ^ 2 := sq_le_sq' (by linarith) hs.2
        unfold s2 at h1
        rw [mul_pow, Real.sq_sqrt hq.le] at h1
        linarith
      rw [hmax]
    · refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hord.2.2.2.2.le] at hs
      have hs_pos : 0 < s := lt_of_lt_of_le (lt_trans hord.1 hord.2.2.1) hs.1
      have hmax : tLo q lam s = s * ((alpha q lam) ^ 2)⁻¹ := by
        unfold tLo
        rw [max_eq_right, div_eq_mul_inv]
        rw [div_le_div_iff₀ hs_pos (pow_pos ha0 2)]
        have h1 : (s2 q lam) ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hs.1
        unfold s2 at h1
        rw [mul_pow, Real.sq_sqrt hq.le] at h1
        linarith
      rw [hmax]
  rw [hsplit_hi, hsplit_lo]
  rw [integral_innerAntideriv_lin hq (pow_pos ha0 2) hord.1 hord.2.1.le,
    integral_innerAntideriv_hyp hq (by linarith) (lt_trans hord.1 hord.2.1) hord.2.2.2.1.le,
    integral_innerAntideriv_hyp hq hq hord.1 hord.2.2.1.le,
    integral_innerAntideriv_lin hq (inv_pos.mpr (pow_pos ha0 2)) (lt_trans hord.1 hord.2.2.1) hord.2.2.2.2.le]
  -- Now simplify algebraically!
  have hlog1 : Real.log (s3 q lam / s1 q lam) = 2 * Real.arcosh (lam / (2 * Real.sqrt q)) := by
    have hdiv : s3 q lam / s1 q lam = (alpha q lam) ^ 2 := by
      unfold s3 s1
      have hsq2q : Real.sqrt (2 * q) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      field_simp [hsq2q, ha0.ne']
    rw [hdiv, Real.log_pow, alpha, Real.log_exp]
    ring
  have hlog2 : Real.log (s2 q lam / s0 q lam) = 2 * Real.arcosh (lam / (2 * Real.sqrt q)) := by
    have hdiv : s2 q lam / s0 q lam = (alpha q lam) ^ 2 := by
      unfold s2 s0
      field_simp [hsqq.ne', ha0.ne']
    rw [hdiv, Real.log_pow, alpha, Real.log_exp]
    ring
  rw [hlog1, hlog2]
  unfold s0 s1 s2 s3 mainIntegralFormula
  have hsq2q : Real.sqrt (2 * q) = Real.sqrt 2 * Real.sqrt q := Real.sqrt_mul (by norm_num) q
  rw [hsq2q]
  set a := alpha q lam
  set L := Real.arcosh (lam / (2 * Real.sqrt q))
  have hsq_a2 : Real.sqrt (a ^ 2) = a := Real.sqrt_sq ha0.le
  have hsq_a2i : Real.sqrt ((a ^ 2)⁻¹) = a⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq ha0.le]
  rw [hsq_a2, hsq_a2i]
  have hsum := alpha_add_inv hq hlam
  have hsub := alpha_sub_inv hq hlam
  change a + a⁻¹ = lam / Real.sqrt q at hsum
  change a - a⁻¹ = Real.sqrt (lam ^ 2 - 4 * q) / Real.sqrt q at hsub
  have hlam_eq : lam = Real.sqrt q * (a + a⁻¹) := by
    rw [hsum]; field_simp [hsqq.ne']
  have hrad_eq : Real.sqrt (lam ^ 2 - 4 * q) = Real.sqrt q * (a - a⁻¹) := by
    rw [hsub]; field_simp [hsqq.ne']
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqq_sq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  rw [hrad_eq, hlam_eq]
  field_simp [ha0.ne', hsqq.ne', hsq2.ne']
  have hsq2_3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
    calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
      _ = 2 * Real.sqrt 2 := by rw [hsq2_sq]
  have hsq2_4 : Real.sqrt 2 ^ 4 = 4 := by
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq2_sq]; norm_num
  have hsqq_3 : Real.sqrt q ^ 3 = q * Real.sqrt q := by
    calc Real.sqrt q ^ 3 = Real.sqrt q ^ 2 * Real.sqrt q := by ring
      _ = q * Real.sqrt q := by rw [hsqq_sq]
  have hsqq_4 : Real.sqrt q ^ 4 = q ^ 2 := by
    calc Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [hsqq_sq]
  rw [hsq2_3, hsq2_sq, hsqq_4, hsqq_sq]
  ring_nf
  rw [hsq2_sq]
  ring

end CriticalScaleSquareEnergy
