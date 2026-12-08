import CriticalScaleSquareEnergy.CRTDensity
import CriticalScaleSquareEnergy.Integral

open Finset Real Set MeasureTheory intervalIntegral

namespace CriticalScaleSquareEnergy

/-- Elementary 1D Riemann-sum bound for a bounded Lipschitz function on `[a, b]`
    evaluated on the uniform grid `x_m = x0 + m * h` (`m ∈ [⌈(a-x0)/h⌉, ⌊(b-x0)/h⌋]`). -/
theorem riemann_sum_lipschitz {a b h x0 M K : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hh : 0 < h) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hbd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hlip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ K * |x - y|) :
    let lo : ℤ := Int.ceil ((a - x0) / h)
    let hi : ℤ := Int.floor ((b - x0) / h)
    |h * (∑ m ∈ Finset.Icc lo hi, f (x0 + (m : ℝ) * h)) - ∫ x in a..b, f x| ≤
      K * (b - a) * h + 3 * M * h := by
  intro lo hi
  have hint_ab : IntervalIntegrable f volume a b :=
    (by rw [← Set.uIcc_of_le hab] at hcont; exact hcont.intervalIntegrable)
  have hint_sub : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable f volume u v := by
    intro u v hau huv hvb
    exact (hcont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv
  have hbound_sub : ∀ u v, a ≤ u → u ≤ v → v ≤ b →
      |∫ x in u..v, f x| ≤ M * (v - u) := by
    intro u v hau huv hvb
    calc |∫ x in u..v, f x|
        ≤ ∫ x in u..v, |f x| := intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ _ in u..v, M := by
          refine intervalIntegral.integral_mono_on huv
            ((hcont.mono (Set.Icc_subset_Icc hau hvb)).abs.intervalIntegrable_of_Icc huv)
            intervalIntegrable_const (fun x hx => hbd x ⟨le_trans hau hx.1, le_trans hx.2 hvb⟩)
      _ = M * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  by_cases hle : lo ≤ hi
  · set x : ℤ → ℝ := fun m => x0 + (m : ℝ) * h
    have hx_lo_ge : a ≤ x lo := by
      have h1 : (a - x0) / h ≤ (lo : ℝ) := Int.le_ceil _
      have h2 : a - x0 ≤ (lo : ℝ) * h := (div_le_iff₀ hh).mp h1
      dsimp [x]; linarith
    have hx_lo_lt : x lo < a + h := by
      have h1 : (lo : ℝ) < (a - x0) / h + 1 := Int.ceil_lt_add_one _
      have h2 : (lo : ℝ) * h < a - x0 + h := by
        have := mul_lt_mul_of_pos_right h1 hh
        rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
        exact this
      dsimp [x]; linarith
    have hx_hi_le : x hi ≤ b := by
      have h1 : (hi : ℝ) ≤ (b - x0) / h := Int.floor_le _
      have h2 : (hi : ℝ) * h ≤ b - x0 := (le_div_iff₀ hh).mp h1
      dsimp [x]; linarith
    have hx_hi_gt : b - h < x hi := by
      have h1 : (b - x0) / h - 1 < (hi : ℝ) := Int.sub_one_lt_floor _
      have h2 : b - x0 - h < (hi : ℝ) * h := by
        have := mul_lt_mul_of_pos_right h1 hh
        rw [sub_mul, div_mul_cancel₀ _ hh.ne', one_mul] at this
        exact this
      dsimp [x]; linarith
    have hx_mono : ∀ m₁ m₂ : ℤ, m₁ ≤ m₂ → x m₁ ≤ x m₂ := by
      intro m₁ m₂ hm
      have hmR : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm
      dsimp [x]; nlinarith
    have hx_succ : ∀ m : ℤ, x (m + 1) = x m + h := by
      intro m; dsimp [x]; push_cast; ring
    -- Split `∫_a^b f = ∫_a^{x lo} f + ∫_{x lo}^{x hi} f + ∫_{x hi}^b f`.
    have hsplit_int : ∫ t in a..b, f t =
        (∫ t in a..x lo, f t) + (∫ t in x lo..x hi, f t) + (∫ t in x hi..b, f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a (x lo) le_rfl hx_lo_ge (le_trans (hx_mono lo hi hle) hx_hi_le))
        (hint_sub (x lo) (x hi) hx_lo_ge (hx_mono lo hi hle) hx_hi_le)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_sub a (x hi) le_rfl (le_trans hx_lo_ge (hx_mono lo hi hle)) hx_hi_le)
        (hint_sub (x hi) b (le_trans hx_lo_ge (hx_mono lo hi hle)) hx_hi_le le_rfl)
      linarith
    -- Express `∫_{x lo}^{x hi} f = ∑_{m ∈ Ico lo hi} ∫_{x m}^{x (m+1)} f` by induction on `n = (hi - lo).toNat`.
    have hsum_int : ∀ n : ℕ, ∀ m₀ : ℤ,
        a ≤ x m₀ → x (m₀ + n) ≤ b →
        ∫ t in x m₀..x (m₀ + n), f t =
          ∑ m ∈ Finset.Ico m₀ (m₀ + n), ∫ t in x m..x (m + 1), f t := by
      intro n
      induction n with
      | zero =>
        intro m₀ _ _
        simp
      | succ n ih =>
        intro m₀ hm₀ htop
        have hmid_le : x (m₀ + n) ≤ x (m₀ + (n + 1 : ℕ)) :=
          hx_mono _ _ (by omega)
        have hm0_le : x m₀ ≤ x (m₀ + n) := hx_mono _ _ (by omega)
        have hstep := intervalIntegral.integral_add_adjacent_intervals
          (hint_sub (x m₀) (x (m₀ + n)) hm₀ hm0_le (le_trans hmid_le htop))
          (hint_sub (x (m₀ + n)) (x (m₀ + (n + 1 : ℕ))) (le_trans hm₀ hm0_le) hmid_le htop)
        rw [← hstep, ih m₀ hm₀ (le_trans hmid_le htop)]
        have hIco : Finset.Ico m₀ (m₀ + ((n + 1 : ℕ) : ℤ)) =
            insert (m₀ + (n : ℤ)) (Finset.Ico m₀ (m₀ + (n : ℤ))) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp), add_comm]
        congr 2
        push_cast; ring_nf
    have hhi_eq : lo + ((hi - lo).toNat : ℤ) = hi := by omega
    have hmid_int : ∫ t in x lo..x hi, f t =
        ∑ m ∈ Finset.Ico lo hi, ∫ t in x m..x (m + 1), f t := by
      have h := hsum_int (hi - lo).toNat lo hx_lo_ge (by rwa [hhi_eq])
      rwa [hhi_eq] at h
    -- Split `∑_{m ∈ Icc lo hi} f (x m) = (∑_{m ∈ Ico lo hi} f (x m)) + f (x hi)`.
    have hsum_split : ∑ m ∈ Finset.Icc lo hi, f (x m) =
        (∑ m ∈ Finset.Ico lo hi, f (x m)) + f (x hi) := by
      have hIcc : Finset.Icc lo hi = insert hi (Finset.Ico lo hi) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIcc, Finset.sum_insert (by simp), add_comm]
    -- Bound each subinterval `|h * f (x m) - ∫_{x m}^{x (m+1)} f| ≤ K * h^2`.
    have hcell : ∀ m ∈ Finset.Ico lo hi,
        |h * f (x m) - ∫ t in x m..x (m + 1), f t| ≤ K * h ^ 2 := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hxm_ge : a ≤ x m := le_trans hx_lo_ge (hx_mono lo m hm.1)
      have hxm1_le : x (m + 1) ≤ b := le_trans (hx_mono (m + 1) hi (by omega)) hx_hi_le
      have hxm_le : x m ≤ x (m + 1) := hx_mono m (m + 1) (by omega)
      have hconst : h * f (x m) = ∫ _ in x m..x (m + 1), f (x m) := by
        rw [intervalIntegral.integral_const, hx_succ, add_sub_cancel_left, smul_eq_mul]
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (hint_sub (x m) (x (m + 1)) hxm_ge hxm_le hxm1_le)]
      calc |∫ t in x m..x (m + 1), (f (x m) - f t)|
          ≤ ∫ t in x m..x (m + 1), |f (x m) - f t| :=
            intervalIntegral.abs_integral_le_integral_abs hxm_le
        _ ≤ ∫ _ in x m..x (m + 1), K * h := by
            refine intervalIntegral.integral_mono_on hxm_le
              ((continuousOn_const.sub (hcont.mono (Set.Icc_subset_Icc hxm_ge hxm1_le))).abs.intervalIntegrable_of_Icc hxm_le)
              intervalIntegrable_const ?_
            intro t ht
            have hdist : |x m - t| ≤ h := by
              rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hx_succ m]
            calc |f (x m) - f t|
                ≤ K * |x m - t| := hlip (x m) ⟨hxm_ge, le_trans hxm_le hxm1_le⟩
                  t ⟨le_trans hxm_ge ht.1, le_trans ht.2 hxm1_le⟩
              _ ≤ K * h := mul_le_mul_of_nonneg_left hdist hK
        _ = K * h ^ 2 := by
            rw [intervalIntegral.integral_const, hx_succ, add_sub_cancel_left, smul_eq_mul]; ring
    have hsum_cells : |h * (∑ m ∈ Finset.Ico lo hi, f (x m)) - ∫ t in x lo..x hi, f t| ≤
        K * (b - a) * h := by
      rw [hmid_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc |∑ m ∈ Finset.Ico lo hi, (h * f (x m) - ∫ t in x m..x (m + 1), f t)|
          ≤ ∑ m ∈ Finset.Ico lo hi, |h * f (x m) - ∫ t in x m..x (m + 1), f t| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.Ico lo hi, K * h ^ 2 := Finset.sum_le_sum hcell
        _ = ((Finset.Ico lo hi).card : ℝ) * (K * h ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ K * (b - a) * h := by
            have hcard : ((Finset.Ico lo hi).card : ℝ) * h = x hi - x lo := by
              rw [Int.card_Ico]
              have hcast : (((hi - lo).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
                have : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
                exact_mod_cast this
              rw [hcast]
              dsimp [x]; ring
            have hdiff : x hi - x lo ≤ b - a := by linarith
            calc ((Finset.Ico lo hi).card : ℝ) * (K * h ^ 2)
                = K * (((Finset.Ico lo hi).card : ℝ) * h) * h := by ring
              _ = K * (x hi - x lo) * h := by rw [hcard]
              _ ≤ K * (b - a) * h := by
                  have hKh : 0 ≤ K * h := mul_nonneg hK hh.le
                  nlinarith
    have hend1 : |∫ t in a..x lo, f t| ≤ M * h := by
      calc |∫ t in a..x lo, f t|
          ≤ M * (x lo - a) := hbound_sub a (x lo) le_rfl hx_lo_ge (le_trans (hx_mono lo hi hle) hx_hi_le)
        _ ≤ M * h := mul_le_mul_of_nonneg_left (by linarith) hM
    have hend2 : |∫ t in x hi..b, f t| ≤ M * h := by
      calc |∫ t in x hi..b, f t|
          ≤ M * (b - x hi) := hbound_sub (x hi) b (le_trans hx_lo_ge (hx_mono lo hi hle)) hx_hi_le le_rfl
        _ ≤ M * h := mul_le_mul_of_nonneg_left (by linarith) hM
    have hend3 : |h * f (x hi)| ≤ M * h := by
      rw [abs_mul, abs_of_pos hh]
      have := hbd (x hi) ⟨le_trans hx_lo_ge (hx_mono lo hi hle), hx_hi_le⟩
      nlinarith
    change |h * (∑ m ∈ Finset.Icc lo hi, f (x m)) - ∫ t in a..b, f t| ≤ _
    rw [hsum_split, mul_add, hsplit_int]
    have hrearr :
        h * ∑ m ∈ Finset.Ico lo hi, f (x m) + h * f (x hi) -
          ((∫ t in a..x lo, f t) + (∫ t in x lo..x hi, f t) + ∫ t in x hi..b, f t) =
        (h * ∑ m ∈ Finset.Ico lo hi, f (x m) - ∫ t in x lo..x hi, f t) +
          h * f (x hi) - (∫ t in a..x lo, f t) - (∫ t in x hi..b, f t) := by ring
    rw [hrearr]
    have htri : ∀ u₁ u₂ u₃ u₄ : ℝ, |u₁ + u₂ - u₃ - u₄| ≤ |u₁| + |u₂| + |u₃| + |u₄| := by
      intro u₁ u₂ u₃ u₄
      linarith [abs_sub (u₁ + u₂ - u₃) u₄, abs_sub (u₁ + u₂) u₃, abs_add_le u₁ u₂]
    linarith [htri (h * ∑ m ∈ Finset.Ico lo hi, f (x m) - ∫ t in x lo..x hi, f t)
      (h * f (x hi)) (∫ t in a..x lo, f t) (∫ t in x hi..b, f t)]
  · -- Empty grid `hi < lo`: then `b - a ≤ h`.
    have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty hle
    rw [hempty, Finset.sum_empty, mul_zero, zero_sub, abs_neg]
    have hba_le : b - a ≤ h := by
      have h1 : (a - x0) / h > (lo : ℝ) - 1 := by
        have := Int.ceil_lt_add_one ((a - x0) / h); linarith
      have h2 : (b - x0) / h < (hi : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (hi : ℝ) + 1 ≤ (lo : ℝ) := by
        have : hi + 1 ≤ lo := by omega
        exact_mod_cast this
      have h4 : (b - x0) / h - (a - x0) / h < 1 := by linarith
      have h5 : (b - a) / h < 1 := by
        have : (b - a) / h = (b - x0) / h - (a - x0) / h := by ring
        linarith
      exact ((div_lt_one hh).mp h5).le
    calc |∫ t in a..b, f t|
        ≤ M * (b - a) := hbound_sub a b le_rfl hab le_rfl
      _ ≤ M * h := mul_le_mul_of_nonneg_left hba_le hM
      _ ≤ K * (b - a) * h + 3 * M * h := by
          have h1 : 0 ≤ K * (b - a) * h := mul_nonneg (mul_nonneg hK (sub_nonneg.mpr hab)) hh.le
          have h2 : 0 ≤ M * h := mul_nonneg hM hh.le
          linarith

/-- Uniform boundedness and Lipschitz property of `t ↦ λ √(st/q) - s - t` on `[tLo(s), tHi(s)]`. -/
lemma inner_integrand_bounds {q lam s : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam)
    (hs0 : s0 q lam ≤ s) (hs3 : s ≤ s3 q lam) :
    let f := fun t => lam * Real.sqrt (s * t / q) - s - t
    let M := lam * Real.sqrt 2
    let K := lam * Real.sqrt (s3 q lam / q) / (2 * Real.sqrt (q / s3 q lam)) + 1
    (∀ t ∈ Set.Icc (tLo q lam s) (tHi q lam s), 0 ≤ f t ∧ f t ≤ M) ∧
    (∀ t₁ ∈ Set.Icc (tLo q lam s) (tHi q lam s), ∀ t₂ ∈ Set.Icc (tLo q lam s) (tHi q lam s),
      |f t₁ - f t₂| ≤ K * |t₁ - t₂|) := by
  intro f M K
  have hord := s_bounds_order hq hlam
  have hs_pos : 0 < s := lt_of_lt_of_le hord.1 hs0
  have hs3_pos : 0 < s3 q lam := lt_of_lt_of_le hs_pos hs3
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  constructor
  · intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (tLo_pos hq hs_pos) ht.1
    have hst_hi : s * t ≤ 2 * q := by
      have h1 : t ≤ 2 * q / s := le_trans ht.2 (min_le_left _ _)
      have h2 := (le_div_iff₀ hs_pos).mp h1
      linarith
    have hw := weightF_eq_ite hq hlam hs_pos ht_pos
    have hnn : 0 ≤ f t := by
      have hge : 0 ≤ weightF q lam s t := by
        unfold weightF; split_ifs; exact le_max_left _ _; exact le_rfl
      rw [hw, if_pos ⟨ht.1, ht.2⟩] at hge
      exact hge
    have hle : f t ≤ M := by
      have hsq : Real.sqrt (s * t / q) ≤ Real.sqrt 2 :=
        Real.sqrt_le_sqrt ((div_le_iff₀ hq).mpr (by linarith))
      dsimp [f, M]
      nlinarith
    exact ⟨hnn, hle⟩
  · intro t₁ ht₁ t₂ ht₂
    have ht1_ge : q / s3 q lam ≤ t₁ :=
      le_trans (div_le_div_of_nonneg_left hq.le hs_pos hs3) (le_trans (le_max_left _ _) ht₁.1)
    have ht2_ge : q / s3 q lam ≤ t₂ :=
      le_trans (div_le_div_of_nonneg_left hq.le hs_pos hs3) (le_trans (le_max_left _ _) ht₂.1)
    have hqs3_pos : 0 < q / s3 q lam := div_pos hq hs3_pos
    have ht1_pos : 0 < t₁ := lt_of_lt_of_le hqs3_pos ht1_ge
    have ht2_pos : 0 < t₂ := lt_of_lt_of_le hqs3_pos ht2_ge
    have hsqrt_diff : |Real.sqrt t₁ - Real.sqrt t₂| ≤ |t₁ - t₂| / (2 * Real.sqrt (q / s3 q lam)) := by
      have hsum_pos : 0 < Real.sqrt t₁ + Real.sqrt t₂ := by positivity
      have hmul : (Real.sqrt t₁ - Real.sqrt t₂) * (Real.sqrt t₁ + Real.sqrt t₂) = t₁ - t₂ := by
        nlinarith [Real.sq_sqrt ht1_pos.le, Real.sq_sqrt ht2_pos.le]
      have habs : |Real.sqrt t₁ - Real.sqrt t₂| * (Real.sqrt t₁ + Real.sqrt t₂) = |t₁ - t₂| := by
        rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
      have hden : 2 * Real.sqrt (q / s3 q lam) ≤ Real.sqrt t₁ + Real.sqrt t₂ := by
        linarith [Real.sqrt_le_sqrt ht1_ge, Real.sqrt_le_sqrt ht2_ge]
      rw [le_div_iff₀ (by positivity)]
      calc |Real.sqrt t₁ - Real.sqrt t₂| * (2 * Real.sqrt (q / s3 q lam))
          ≤ |Real.sqrt t₁ - Real.sqrt t₂| * (Real.sqrt t₁ + Real.sqrt t₂) :=
            mul_le_mul_of_nonneg_left hden (abs_nonneg _)
        _ = |t₁ - t₂| := habs
    have hdiff_eq : f t₁ - f t₂ =
        lam * Real.sqrt (s / q) * (Real.sqrt t₁ - Real.sqrt t₂) - (t₁ - t₂) := by
      dsimp [f]
      have h1 : Real.sqrt (s * t₁ / q) = Real.sqrt (s / q) * Real.sqrt t₁ := by
        rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
      have h2 : Real.sqrt (s * t₂ / q) = Real.sqrt (s / q) * Real.sqrt t₂ := by
        rw [mul_div_right_comm, Real.sqrt_mul (by positivity)]
      rw [h1, h2]; ring
    rw [hdiff_eq]
    have hsq_s : Real.sqrt (s / q) ≤ Real.sqrt (s3 q lam / q) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hs3 hq.le)
    calc |lam * Real.sqrt (s / q) * (Real.sqrt t₁ - Real.sqrt t₂) - (t₁ - t₂)|
        ≤ |lam * Real.sqrt (s / q) * (Real.sqrt t₁ - Real.sqrt t₂)| + |t₁ - t₂| := abs_sub _ _
      _ = lam * Real.sqrt (s / q) * |Real.sqrt t₁ - Real.sqrt t₂| + |t₁ - t₂| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ lam * Real.sqrt (s3 q lam / q) * (|t₁ - t₂| / (2 * Real.sqrt (q / s3 q lam))) + |t₁ - t₂| := by
          gcongr
      _ = K * |t₁ - t₂| := by dsimp [K]; ring

/-- Boundedness and Lipschitz property of `s ↦ innerIntegral q lam s` on `[s0, s3]`. -/
lemma innerIntegral_bounds {q lam : ℝ} (hq : 0 < q) (hlam : 2 * Real.sqrt q < lam) :
    ∃ M_s K_s : ℝ, 0 ≤ M_s ∧ 0 ≤ K_s ∧
      (∀ s ∈ Set.Icc (s0 q lam) (s3 q lam), |innerIntegral q lam s| ≤ M_s) ∧
      (∀ s₁ ∈ Set.Icc (s0 q lam) (s3 q lam), ∀ s₂ ∈ Set.Icc (s0 q lam) (s3 q lam),
        |innerIntegral q lam s₁ - innerIntegral q lam s₂| ≤ K_s * |s₁ - s₂|) := by
  have hord := s_bounds_order hq hlam
  have ha0 : 0 < alpha q lam := alpha_pos q lam
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  set M_f := lam * Real.sqrt 2
  set T_max := 2 * q / s0 q lam
  set M_f2 := lam * Real.sqrt (s3 q lam * T_max / q) + s3 q lam + T_max
  set L_bd := max (2 * q / (s0 q lam) ^ 2) ((alpha q lam) ^ 2)
  set K_in := lam * Real.sqrt (T_max / q) / (2 * Real.sqrt (s0 q lam)) + 1
  have hTmax_pos : 0 < T_max := div_pos (by linarith) hord.1
  have hMf_nn : 0 ≤ M_f := mul_nonneg hlam_pos.le (Real.sqrt_nonneg 2)
  have hs3_pos : 0 < s3 q lam := lt_trans hord.1 (lt_trans hord.2.1 hord.2.2.2.1)
  have hMf2_nn : 0 ≤ M_f2 := by
    dsimp [M_f2]
    have : 0 ≤ lam * Real.sqrt (s3 q lam * T_max / q) := mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)
    linarith
  have hLbd_nn : 0 ≤ L_bd := le_trans (sq_nonneg (alpha q lam)) (le_max_right _ _)
  have hKin_nn : 0 ≤ K_in := by
    dsimp [K_in]
    have : 0 ≤ lam * Real.sqrt (T_max / q) / (2 * Real.sqrt (s0 q lam)) :=
      div_nonneg (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    linarith
  refine ⟨M_f * T_max, 2 * M_f2 * L_bd + K_in * T_max, mul_nonneg hMf_nn hTmax_pos.le,
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMf2_nn) hLbd_nn) (mul_nonneg hKin_nn hTmax_pos.le), ?_, ?_⟩
  · intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hord.1 hs.1
    have hle := tLo_le_tHi hq hlam hs.1 hs.2
    have hbd := (inner_integrand_bounds hq hlam hs.1 hs.2).1
    have hcont : ContinuousOn (fun t => lam * Real.sqrt (s * t / q) - s - t)
        (Set.Icc (tLo q lam s) (tHi q lam s)) := by
      refine ((continuousOn_const.mul (ContinuousOn.sqrt ?_)).sub continuousOn_const).sub continuousOn_id
      exact (continuousOn_const.mul continuousOn_id).div_const q
    unfold innerIntegral
    calc |∫ t in tLo q lam s..tHi q lam s, (lam * Real.sqrt (s * t / q) - s - t)|
        ≤ ∫ t in tLo q lam s..tHi q lam s, |lam * Real.sqrt (s * t / q) - s - t| :=
          intervalIntegral.abs_integral_le_integral_abs hle
      _ ≤ ∫ _ in tLo q lam s..tHi q lam s, M_f := by
          refine intervalIntegral.integral_mono_on hle
            (hcont.abs.intervalIntegrable_of_Icc hle) intervalIntegrable_const ?_
          intro t ht; rw [abs_of_nonneg (hbd t ht).1]; exact (hbd t ht).2
      _ = M_f * (tHi q lam s - tLo q lam s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ M_f * T_max := by
          have htlo_pos := tLo_pos (lam := lam) hq hs_pos
          have hthi_le : tHi q lam s ≤ T_max :=
            le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hs.1)
          exact mul_le_mul_of_nonneg_left (by linarith) hMf_nn
  · -- Lipschitz in `s` via endpoint perturbation + integrand perturbation:
    intro s₁ hs₁ s₂ hs₂
    have hs1_pos : 0 < s₁ := lt_of_lt_of_le hord.1 hs₁.1
    have hs2_pos : 0 < s₂ := lt_of_lt_of_le hord.1 hs₂.1
    have hle1 := tLo_le_tHi hq hlam hs₁.1 hs₁.2
    have hle2 := tLo_le_tHi hq hlam hs₂.1 hs₂.2
    -- Endpoint Lipschitz bounds:
    have htLo_lip : |tLo q lam s₁ - tLo q lam s₂| ≤ L_bd * |s₁ - s₂| := by
      have h1 : |q / s₁ - q / s₂| ≤ (2 * q / (s0 q lam) ^ 2) * |s₁ - s₂| := by
        have heq : q / s₁ - q / s₂ = q * (s₂ - s₁) / (s₁ * s₂) := by
          field_simp [hs1_pos.ne', hs2_pos.ne']
        rw [heq, abs_div, abs_mul, abs_of_pos hq, abs_of_pos (mul_pos hs1_pos hs2_pos), abs_sub_comm]
        have hden : (s0 q lam) ^ 2 ≤ s₁ * s₂ := by nlinarith [hs₁.1, hs₂.1, hord.1]
        have hdiv : q / (s₁ * s₂) ≤ 2 * q / (s0 q lam) ^ 2 := by
          rw [div_le_div_iff₀ (mul_pos hs1_pos hs2_pos) (pow_pos hord.1 2)]
          nlinarith [hq, hden]
        calc q * |s₁ - s₂| / (s₁ * s₂) = (q / (s₁ * s₂)) * |s₁ - s₂| := by ring
          _ ≤ (2 * q / (s0 q lam) ^ 2) * |s₁ - s₂| :=
            mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      have h2 : |s₁ / (alpha q lam) ^ 2 - s₂ / (alpha q lam) ^ 2| ≤ (alpha q lam) ^ 2 * |s₁ - s₂| := by
        have heq : s₁ / (alpha q lam) ^ 2 - s₂ / (alpha q lam) ^ 2 = (s₁ - s₂) / (alpha q lam) ^ 2 := by ring
        rw [heq, abs_div, abs_of_pos (pow_pos ha0 2)]
        have ha1 := alpha_gt_one hq hlam
        have h1le : (1 : ℝ) ≤ (alpha q lam) ^ 2 := one_le_pow₀ ha1.le
        have hinv : ((alpha q lam) ^ 2)⁻¹ ≤ (alpha q lam) ^ 2 := by
          calc ((alpha q lam) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1le
            _ ≤ (alpha q lam) ^ 2 := h1le
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
      unfold tLo
      have hmax : |max (q / s₁) (s₁ / (alpha q lam) ^ 2) - max (q / s₂) (s₂ / (alpha q lam) ^ 2)| ≤
          max |q / s₁ - q / s₂| |s₁ / (alpha q lam) ^ 2 - s₂ / (alpha q lam) ^ 2| :=
        abs_max_sub_max_le_max _ _ _ _
      calc |max (q / s₁) (s₁ / (alpha q lam) ^ 2) - max (q / s₂) (s₂ / (alpha q lam) ^ 2)|
          ≤ max ((2 * q / (s0 q lam) ^ 2) * |s₁ - s₂|) ((alpha q lam) ^ 2 * |s₁ - s₂|) :=
            le_trans hmax (max_le_max h1 h2)
        _ = L_bd * |s₁ - s₂| := by rw [← max_mul_of_nonneg _ _ (abs_nonneg _)]
    have htHi_lip : |tHi q lam s₁ - tHi q lam s₂| ≤ L_bd * |s₁ - s₂| := by
      have h1 : |2 * q / s₁ - 2 * q / s₂| ≤ (2 * q / (s0 q lam) ^ 2) * |s₁ - s₂| := by
        have heq : 2 * q / s₁ - 2 * q / s₂ = 2 * q * (s₂ - s₁) / (s₁ * s₂) := by
          field_simp [hs1_pos.ne', hs2_pos.ne']
        rw [heq, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 2 * q),
          abs_of_pos (mul_pos hs1_pos hs2_pos), abs_sub_comm]
        have hden : (s0 q lam) ^ 2 ≤ s₁ * s₂ := by nlinarith [hs₁.1, hs₂.1, hord.1]
        have hdiv : 2 * q / (s₁ * s₂) ≤ 2 * q / (s0 q lam) ^ 2 :=
          div_le_div_of_nonneg_left (by linarith) (pow_pos hord.1 2) hden
        calc 2 * q * |s₁ - s₂| / (s₁ * s₂) = (2 * q / (s₁ * s₂)) * |s₁ - s₂| := by ring
          _ ≤ (2 * q / (s0 q lam) ^ 2) * |s₁ - s₂| :=
            mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
      have h2 : |s₁ * (alpha q lam) ^ 2 - s₂ * (alpha q lam) ^ 2| ≤ (alpha q lam) ^ 2 * |s₁ - s₂| := by
        rw [← sub_mul, abs_mul, abs_of_pos (pow_pos ha0 2), mul_comm]
      unfold tHi
      have hmin : |min (2 * q / s₁) (s₁ * (alpha q lam) ^ 2) - min (2 * q / s₂) (s₂ * (alpha q lam) ^ 2)| ≤
          max |2 * q / s₁ - 2 * q / s₂| |s₁ * (alpha q lam) ^ 2 - s₂ * (alpha q lam) ^ 2| :=
        abs_min_sub_min_le_max _ _ _ _
      calc |min (2 * q / s₁) (s₁ * (alpha q lam) ^ 2) - min (2 * q / s₂) (s₂ * (alpha q lam) ^ 2)|
          ≤ max ((2 * q / (s0 q lam) ^ 2) * |s₁ - s₂|) ((alpha q lam) ^ 2 * |s₁ - s₂|) :=
            le_trans hmin (max_le_max h1 h2)
        _ = L_bd * |s₁ - s₂| := by rw [← max_mul_of_nonneg _ _ (abs_nonneg _)]
    -- Compare `innerIntegral` using common bounds on `[a1, b1]` vs `[a2, b2]`:
    set f₁ : ℝ → ℝ := fun t => lam * Real.sqrt (s₁ * t / q) - s₁ - t
    set f₂ : ℝ → ℝ := fun t => lam * Real.sqrt (s₂ * t / q) - s₂ - t
    set a1 := tLo q lam s₁; set b1 := tHi q lam s₁
    set a2 := tLo q lam s₂; set b2 := tHi q lam s₂
    have hcont_f1 : ContinuousOn f₁ (Set.Icc (min a1 a2) (max b1 b2)) := by
      refine ((continuousOn_const.mul (ContinuousOn.sqrt ?_)).sub continuousOn_const).sub continuousOn_id
      exact (continuousOn_const.mul continuousOn_id).div_const q
    have hcont_f2 : ContinuousOn f₂ (Set.Icc (min a1 a2) (max b1 b2)) := by
      refine ((continuousOn_const.mul (ContinuousOn.sqrt ?_)).sub continuousOn_const).sub continuousOn_id
      exact (continuousOn_const.mul continuousOn_id).div_const q
    have h_int_f1 : ∀ u v, min a1 a2 ≤ u → u ≤ max b1 b2 → min a1 a2 ≤ v → v ≤ max b1 b2 →
        IntervalIntegrable f₁ volume u v := by
      intro u v hu1 hu2 hv1 hv2
      have hsub : Set.uIcc u v ⊆ Set.Icc (min a1 a2) (max b1 b2) := by
        intro x hx; rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      exact (hcont_f1.mono hsub).intervalIntegrable
    have h_int_f2 : ∀ u v, min a1 a2 ≤ u → u ≤ max b1 b2 → min a1 a2 ≤ v → v ≤ max b1 b2 →
        IntervalIntegrable f₂ volume u v := by
      intro u v hu1 hu2 hv1 hv2
      have hsub : Set.uIcc u v ⊆ Set.Icc (min a1 a2) (max b1 b2) := by
        intro x hx; rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      exact (hcont_f2.mono hsub).intervalIntegrable
    -- Rewrite `∫_{a1}^{b1} f1 - ∫_{a2}^{b2} f2 = (∫_{a1}^{b1} f1 - ∫_{a1}^{b1} f2) + (∫_{a1}^{a2} f2) + (∫_{b2}^{b1} f2)`:
    have hdecomp : (∫ t in a1..b1, f₁ t) - (∫ t in a2..b2, f₂ t) =
        (∫ t in a1..b1, (f₁ t - f₂ t)) + (∫ t in a1..a2, f₂ t) + (∫ t in b2..b1, f₂ t) := by
      have h12 : ∫ t in a1..b1, (f₁ t - f₂ t) = (∫ t in a1..b1, f₁ t) - (∫ t in a1..b1, f₂ t) :=
        intervalIntegral.integral_sub
          (h_int_f1 a1 b1 (min_le_left _ _) (le_trans hle1 (le_max_left _ _))
            (le_trans (min_le_left _ _) hle1) (le_max_left _ _))
          (h_int_f2 a1 b1 (min_le_left _ _) (le_trans hle1 (le_max_left _ _))
            (le_trans (min_le_left _ _) hle1) (le_max_left _ _))
      have hadj1 : (∫ t in a1..a2, f₂ t) + (∫ t in a2..b2, f₂ t) = ∫ t in a1..b2, f₂ t :=
        intervalIntegral.integral_add_adjacent_intervals
          (h_int_f2 a1 a2 (min_le_left _ _) (le_trans hle1 (le_max_left _ _))
            (min_le_right _ _) (le_trans hle2 (le_max_right _ _)))
          (h_int_f2 a2 b2 (min_le_right _ _) (le_trans hle2 (le_max_right _ _))
            (le_trans (min_le_right _ _) hle2) (le_max_right _ _))
      have hadj2 : (∫ t in a1..b2, f₂ t) + (∫ t in b2..b1, f₂ t) = ∫ t in a1..b1, f₂ t :=
        intervalIntegral.integral_add_adjacent_intervals
          (h_int_f2 a1 b2 (min_le_left _ _) (le_trans hle1 (le_max_left _ _))
            (le_trans (min_le_right _ _) hle2) (le_max_right _ _))
          (h_int_f2 b2 b1 (le_trans (min_le_right _ _) hle2) (le_max_right _ _)
            (le_trans (min_le_left _ _) hle1) (le_max_left _ _))
      linarith
    -- Bound `|f₂ t| ≤ M_f2` on `[0, T_max]`:
    have hf2_bd : ∀ t, 0 ≤ t → t ≤ T_max → |f₂ t| ≤ M_f2 := by
      intro t ht0 htmax
      have hsq_le : Real.sqrt (s₂ * t / q) ≤ Real.sqrt (s3 q lam * T_max / q) := by
        apply Real.sqrt_le_sqrt
        apply div_le_div_of_nonneg_right _ hq.le
        exact mul_le_mul hs₂.2 htmax ht0 hs3_pos.le
      dsimp [f₂, M_f2]
      have h1 : |lam * Real.sqrt (s₂ * t / q) - s₂ - t| ≤
          |lam * Real.sqrt (s₂ * t / q)| + |s₂| + |t| := by
        linarith [abs_sub (lam * Real.sqrt (s₂ * t / q) - s₂) t,
          abs_sub (lam * Real.sqrt (s₂ * t / q)) s₂]
      rw [abs_of_nonneg (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)),
        abs_of_pos hs2_pos, abs_of_nonneg ht0] at h1
      have hmul_le : lam * Real.sqrt (s₂ * t / q) ≤ lam * Real.sqrt (s3 q lam * T_max / q) :=
        mul_le_mul_of_nonneg_left hsq_le hlam_pos.le
      linarith [hs₂.2, htmax]
    have ha1_le : a1 ≤ T_max := le_trans hle1 (le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hs₁.1))
    have ha2_le : a2 ≤ T_max := le_trans hle2 (le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hs₂.1))
    have hb1_le : b1 ≤ T_max := le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hs₁.1)
    have hb2_le : b2 ≤ T_max := le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hs₂.1)
    have ha1_pos : 0 < a1 := tLo_pos hq hs1_pos
    have ha2_pos : 0 < a2 := tLo_pos hq hs2_pos
    have hb1_pos : 0 < b1 := lt_of_lt_of_le ha1_pos hle1
    have hb2_pos : 0 < b2 := lt_of_lt_of_le ha2_pos hle2
    have hend_a : |∫ t in a1..a2, f₂ t| ≤ M_f2 * |a1 - a2| := by
      have hbd_u : ∀ t ∈ Set.uIoc a1 a2, ‖f₂ t‖ ≤ M_f2 := by
        intro t ht
        rw [Real.norm_eq_abs]
        have hI := Set.uIoc_subset_uIcc ht
        rw [Set.mem_uIcc] at hI
        rcases hI with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hf2_bd t (by linarith) (by linarith)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd_u
      rw [Real.norm_eq_abs, abs_sub_comm] at h
      exact h
    have hend_b : |∫ t in b2..b1, f₂ t| ≤ M_f2 * |b1 - b2| := by
      have hbd_u : ∀ t ∈ Set.uIoc b2 b1, ‖f₂ t‖ ≤ M_f2 := by
        intro t ht
        rw [Real.norm_eq_abs]
        have hI := Set.uIoc_subset_uIcc ht
        rw [Set.mem_uIcc] at hI
        rcases hI with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hf2_bd t (by linarith) (by linarith)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd_u
      rw [Real.norm_eq_abs] at h
      exact h
    have hmid : |∫ t in a1..b1, (f₁ t - f₂ t)| ≤ K_in * T_max * |s₁ - s₂| := by
      have hsqrt_s : |Real.sqrt s₁ - Real.sqrt s₂| ≤ |s₁ - s₂| / (2 * Real.sqrt (s0 q lam)) := by
        have hsum_pos : 0 < Real.sqrt s₁ + Real.sqrt s₂ := by positivity
        have hmul : (Real.sqrt s₁ - Real.sqrt s₂) * (Real.sqrt s₁ + Real.sqrt s₂) = s₁ - s₂ := by
          nlinarith [Real.sq_sqrt hs1_pos.le, Real.sq_sqrt hs2_pos.le]
        have habs : |Real.sqrt s₁ - Real.sqrt s₂| * (Real.sqrt s₁ + Real.sqrt s₂) = |s₁ - s₂| := by
          rw [← abs_of_pos hsum_pos, ← abs_mul, hmul]
        have hden : 2 * Real.sqrt (s0 q lam) ≤ Real.sqrt s₁ + Real.sqrt s₂ := by
          linarith [Real.sqrt_le_sqrt hs₁.1, Real.sqrt_le_sqrt hs₂.1]
        rw [le_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hord.1))]
        calc |Real.sqrt s₁ - Real.sqrt s₂| * (2 * Real.sqrt (s0 q lam))
            ≤ |Real.sqrt s₁ - Real.sqrt s₂| * (Real.sqrt s₁ + Real.sqrt s₂) :=
              mul_le_mul_of_nonneg_left hden (abs_nonneg _)
          _ = |s₁ - s₂| := habs
      have hbd_diff : ∀ t ∈ Set.uIoc a1 b1, ‖f₁ t - f₂ t‖ ≤ K_in * |s₁ - s₂| := by
        intro t ht
        rw [Real.norm_eq_abs]
        have hI := Set.uIoc_subset_uIcc ht
        rw [Set.uIcc_of_le hle1] at hI
        have ht_pos : 0 < t := lt_of_lt_of_le ha1_pos hI.1
        have ht_le : t ≤ T_max := le_trans hI.2 hb1_le
        have hdiff : f₁ t - f₂ t = lam * Real.sqrt (t / q) * (Real.sqrt s₁ - Real.sqrt s₂) - (s₁ - s₂) := by
          dsimp [f₁, f₂]
          have h1 : Real.sqrt (s₁ * t / q) = Real.sqrt s₁ * Real.sqrt (t / q) := by
            rw [mul_div_assoc, Real.sqrt_mul hs1_pos.le]
          have h2 : Real.sqrt (s₂ * t / q) = Real.sqrt s₂ * Real.sqrt (t / q) := by
            rw [mul_div_assoc, Real.sqrt_mul hs2_pos.le]
          rw [h1, h2]; ring
        rw [hdiff]
        have hsqt : Real.sqrt (t / q) ≤ Real.sqrt (T_max / q) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht_le hq.le)
        calc |lam * Real.sqrt (t / q) * (Real.sqrt s₁ - Real.sqrt s₂) - (s₁ - s₂)|
            ≤ |lam * Real.sqrt (t / q) * (Real.sqrt s₁ - Real.sqrt s₂)| + |s₁ - s₂| := abs_sub _ _
          _ = lam * Real.sqrt (t / q) * |Real.sqrt s₁ - Real.sqrt s₂| + |s₁ - s₂| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
          _ ≤ lam * Real.sqrt (T_max / q) * (|s₁ - s₂| / (2 * Real.sqrt (s0 q lam))) + |s₁ - s₂| := by
              gcongr
          _ = K_in * |s₁ - s₂| := by dsimp [K_in]; ring
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd_diff
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ b1 - a1)] at h
      have hkin_nn : 0 ≤ K_in * |s₁ - s₂| := mul_nonneg hKin_nn (abs_nonneg _)
      calc |∫ t in a1..b1, (f₁ t - f₂ t)|
          ≤ K_in * |s₁ - s₂| * (b1 - a1) := h
        _ ≤ K_in * |s₁ - s₂| * T_max := mul_le_mul_of_nonneg_left (by linarith) hkin_nn
        _ = K_in * T_max * |s₁ - s₂| := by ring
    unfold innerIntegral
    change |(∫ t in a1..b1, f₁ t) - (∫ t in a2..b2, f₂ t)| ≤ _
    rw [hdecomp]
    have htri : |((∫ t in a1..b1, (f₁ t - f₂ t)) + (∫ t in a1..a2, f₂ t)) + (∫ t in b2..b1, f₂ t)| ≤
        |∫ t in a1..b1, (f₁ t - f₂ t)| + |∫ t in a1..a2, f₂ t| + |∫ t in b2..b1, f₂ t| := by
      linarith [abs_add_le ((∫ t in a1..b1, (f₁ t - f₂ t)) + (∫ t in a1..a2, f₂ t)) (∫ t in b2..b1, f₂ t),
        abs_add_le (∫ t in a1..b1, (f₁ t - f₂ t)) (∫ t in a1..a2, f₂ t)]
    calc |(∫ t in a1..b1, (f₁ t - f₂ t)) + (∫ t in a1..a2, f₂ t) + (∫ t in b2..b1, f₂ t)|
        ≤ K_in * T_max * |s₁ - s₂| + M_f2 * |a1 - a2| + M_f2 * |b1 - b2| := by linarith
      _ ≤ K_in * T_max * |s₁ - s₂| + M_f2 * (L_bd * |s₁ - s₂|) + M_f2 * (L_bd * |s₁ - s₂|) := by
          nlinarith [htLo_lip, htHi_lip, hMf2_nn]
      _ = (2 * M_f2 * L_bd + K_in * T_max) * |s₁ - s₂| := by ring

set_option maxHeartbeats 800000 in
/-- Lemma 3.1 (2D Lattice-point sum, Eq. 3.2):
    For fixed `q ≥ 1` and `λ > 2 √q`, there exists `C > 0` such that for all `X ≥ 1`
    and any box bound `U ≥ ⌈λ √(2X)⌉`,
    `|∑_{u,v ∈ [1, U], q ∣ uv} F_{q,λ}(u/√X, v/√X) - ρ(q) I(q,λ) X| ≤ C √X`. -/
theorem lattice_sum_bound {q : ℕ} (hq : 1 ≤ q) {lam : ℝ} (hlam : 2 * Real.sqrt (q : ℝ) < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X U : ℕ), 1 ≤ X → lam * Real.sqrt (2 * (X : ℝ)) ≤ (U : ℝ) →
      |∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => q ∣ p.1 * p.2)),
          weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) -
        crtDensity q * mainIntegralFormula (q : ℝ) lam * (X : ℝ)| ≤ C * Real.sqrt (X : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hord := s_bounds_order hqR hlam
  have hle03 : s0 (q : ℝ) lam ≤ s3 (q : ℝ) lam := le_trans hord.2.1.le hord.2.2.2.1.le
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  rcases innerIntegral_bounds hqR hlam with ⟨M_s, K_s, hMs_nn, hKs_nn, hMs_bd, hKs_lip⟩
  set M_t := lam * Real.sqrt 2
  set K_t := lam * Real.sqrt (s3 (q : ℝ) lam / (q : ℝ)) / (2 * Real.sqrt ((q : ℝ) / s3 (q : ℝ) lam)) + 1
  set T_max := 2 * (q : ℝ) / s0 (q : ℝ) lam
  set E_t := K_t * T_max + 3 * M_t
  set E_s := K_s * (s3 (q : ℝ) lam - s0 (q : ℝ) lam) + 3 * M_s
  -- Per residue class `(u0, v0) ∈ [0, q)²`:
  -- Grid step `h = q / √X`. Number of `u` grid points in `[s0, s3]` is at most `(s3 - s0)/h + 1`.
  -- So `h^2 * ∑_{m_u, m_v} F = h * ∑_{m_u} (innerIntegral + err_t) = (∫ G + err_s) + (s3 - s0 + h) * E_t * h`.
  -- Multiplying by `X / q^2` and summing over `q^2 * ρ(q)` residue classes gives error `≤ C * √X`!
  set C_res := E_s + (s3 (q : ℝ) lam - s0 (q : ℝ) lam + (q : ℝ)) * E_t
  refine ⟨(q : ℝ) * crtDensity q * C_res, ?_, ?_⟩
  · have hrho : 0 ≤ crtDensity q := by
      unfold crtDensity divisorWeight
      exact div_nonneg (Finset.sum_nonneg fun d _ => by positivity) hqR.le
    have hCres : 0 ≤ C_res := by
      have hMt : 0 ≤ M_t := mul_nonneg hlam_pos.le (Real.sqrt_nonneg 2)
      have hKt : 0 ≤ K_t := by
        dsimp [K_t]
        have : 0 ≤ lam * Real.sqrt (s3 (q : ℝ) lam / (q : ℝ)) / (2 * Real.sqrt ((q : ℝ) / s3 (q : ℝ) lam)) :=
          div_nonneg (mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        linarith
      have hTmax : 0 ≤ T_max := div_nonneg (by linarith) hord.1.le
      have hEt : 0 ≤ E_t := add_nonneg (mul_nonneg hKt hTmax) (mul_nonneg (by norm_num) hMt)
      have hEs : 0 ≤ E_s := add_nonneg (mul_nonneg hKs_nn (sub_nonneg.mpr hle03)) (mul_nonneg (by norm_num) hMs_nn)
      dsimp [C_res]; nlinarith
    exact mul_nonneg (mul_nonneg hqR.le hrho) hCres
  · intro X U hX hU
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hsqX : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    set h : ℝ := (q : ℝ) / Real.sqrt (X : ℝ)
    have hh_pos : 0 < h := div_pos hqR hsqX
    have hh_le_q : h ≤ (q : ℝ) := by
      dsimp [h]
      have h1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
      exact div_le_self hqR.le h1
    -- Split the sum by residue classes `(u0, v0) ∈ [0, q)²` with `q ∣ u0 * v0`.
    let R := (Finset.range q ×ˢ Finset.range q).filter (fun r => q ∣ r.1 * r.2)
    have hR_card : (R.card : ℝ) = (q : ℝ) ^ 2 * crtDensity q := card_zero_product_pairs hq
    -- Support of `weightF` in `[1, U]²`: any `(u, v)` with `weightF(u/√X, v/√X) ≠ 0`
    -- has `s0 ≤ u/√X ≤ s3` and `tLo(u/√X) ≤ v/√X ≤ tHi(u/√X)` and `1 ≤ u, v ≤ U`!
    have hsupp_in_box : ∀ u v : ℕ,
        s0 (q : ℝ) lam ≤ (u : ℝ) / Real.sqrt (X : ℝ) →
        (u : ℝ) / Real.sqrt (X : ℝ) ≤ s3 (q : ℝ) lam →
        tLo (q : ℝ) lam ((u : ℝ) / Real.sqrt (X : ℝ)) ≤ (v : ℝ) / Real.sqrt (X : ℝ) →
        (v : ℝ) / Real.sqrt (X : ℝ) ≤ tHi (q : ℝ) lam ((u : ℝ) / Real.sqrt (X : ℝ)) →
        1 ≤ u ∧ u ≤ U ∧ 1 ≤ v ∧ v ≤ U := by
      intro u v hu0 hu3 hv0 hv3
      have hu_pos : (0 : ℝ) < (u : ℝ) := by
        have : (0 : ℝ) < (u : ℝ) / Real.sqrt (X : ℝ) := lt_of_lt_of_le hord.1 hu0
        exact (div_pos_iff_of_pos_right hsqX).mp this
      have hv_pos : (0 : ℝ) < (v : ℝ) := by
        have : (0 : ℝ) < (v : ℝ) / Real.sqrt (X : ℝ) :=
          lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hu0)) hv0
        exact (div_pos_iff_of_pos_right hsqX).mp this
      have hst_hi : ((u : ℝ) / Real.sqrt (X : ℝ)) * ((v : ℝ) / Real.sqrt (X : ℝ)) ≤ 2 * (q : ℝ) := by
        have h1 : (v : ℝ) / Real.sqrt (X : ℝ) ≤ 2 * (q : ℝ) / ((u : ℝ) / Real.sqrt (X : ℝ)) :=
          le_trans hv3 (min_le_left _ _)
        have hu_div_pos : 0 < (u : ℝ) / Real.sqrt (X : ℝ) := div_pos hu_pos hsqX
        have h2 := (le_div_iff₀ hu_div_pos).mp h1
        linarith
      have hnn := (inner_integrand_bounds hqR hlam hu0 hu3).1 ((v : ℝ) / Real.sqrt (X : ℝ)) ⟨hv0, hv3⟩
      have hsum_le : (u : ℝ) / Real.sqrt (X : ℝ) + (v : ℝ) / Real.sqrt (X : ℝ) ≤ lam * Real.sqrt 2 := by
        have hsq : Real.sqrt (((u : ℝ) / Real.sqrt (X : ℝ)) * ((v : ℝ) / Real.sqrt (X : ℝ)) / (q : ℝ)) ≤ Real.sqrt 2 :=
          Real.sqrt_le_sqrt ((div_le_iff₀ hqR).mpr (by linarith))
        nlinarith [hnn.1]
      have huv_le : (u : ℝ) + (v : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) := by
        have h1 : ((u : ℝ) + (v : ℝ)) / Real.sqrt (X : ℝ) ≤ lam * Real.sqrt 2 := by
          rw [add_div]; exact hsum_le
        have h2 := (div_le_iff₀ hsqX).mp h1
        rw [mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h2
        exact h2
      have hu1 : 1 ≤ u := by
        by_contra h0; push Not at h0
        have : u = 0 := by omega
        subst this; simp at hu_pos
      have hv1 : 1 ≤ v := by
        by_contra h0; push Not at h0
        have : v = 0 := by omega
        subst this; simp at hv_pos
      have huU : u ≤ U := by
        have : (u : ℝ) ≤ (U : ℝ) := by linarith
        exact_mod_cast this
      have hvU : v ≤ U := by
        have : (v : ℝ) ≤ (U : ℝ) := by linarith
        exact_mod_cast this
      exact ⟨hu1, huU, hv1, hvU⟩
    -- For each residue class `r = (u0, v0) ∈ R`, define the 2D grid sum over `Icc lo_u hi_u` and `Icc lo_v hi_v`.
    let gridSum : ℕ × ℕ → ℝ := fun r =>
      let x0u := (r.1 : ℝ) / Real.sqrt (X : ℝ)
      let x0v := (r.2 : ℝ) / Real.sqrt (X : ℝ)
      let lo_u := Int.ceil ((s0 (q : ℝ) lam - x0u) / h)
      let hi_u := Int.floor ((s3 (q : ℝ) lam - x0u) / h)
      ∑ m_u ∈ Finset.Icc lo_u hi_u,
        let s := x0u + (m_u : ℝ) * h
        let lo_v := Int.ceil ((tLo (q : ℝ) lam s - x0v) / h)
        let hi_v := Int.floor ((tHi (q : ℝ) lam s - x0v) / h)
        ∑ m_v ∈ Finset.Icc lo_v hi_v,
          (lam * Real.sqrt (s * (x0v + (m_v : ℝ) * h) / (q : ℝ)) - s - (x0v + (m_v : ℝ) * h))
    -- Step A: Show the full lattice sum equals `∑ r ∈ R, gridSum r`.
    have hsplit_R :
        ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => q ∣ p.1 * p.2)),
          weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) =
        ∑ r ∈ R, gridSum r := by
      -- Partition `p = (u, v)` by `(u % q, v % q) ∈ R`.
      have hpart :
          ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => q ∣ p.1 * p.2)),
            weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) =
          ∑ r ∈ R, ∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => q ∣ p.1 * p.2)).filter
            (fun p => (p.1 % q, p.2 % q) = r),
            weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 % q, p.2 % q)) (t := R)]
        intro p hp
        simp only [Finset.mem_filter, R, Finset.mem_product, Finset.mem_range] at hp ⊢
        refine ⟨⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩, ?_⟩
        exact (Nat.dvd_iff_mod_eq_zero).mpr (by rw [← Nat.mul_mod]; exact Nat.mod_eq_zero_of_dvd hp.2)
      rw [hpart]
      refine Finset.sum_congr rfl fun r hr => ?_
      -- Biject the nonzero terms in residue class `r` with `(m_u, m_v)` in `gridSum r`!
      dsimp only [gridSum]
      set x0u := (r.1 : ℝ) / Real.sqrt (X : ℝ)
      set x0v := (r.2 : ℝ) / Real.sqrt (X : ℝ)
      set lo_u := Int.ceil ((s0 (q : ℝ) lam - x0u) / h)
      set hi_u := Int.floor ((s3 (q : ℝ) lam - x0u) / h)
      -- Rewrite the RHS double sum as a sum over `Sigma` (i.e. `Finset.sigma`).
      have hsig :
          ∑ m_u ∈ Finset.Icc lo_u hi_u,
            ∑ m_v ∈ Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h)),
              (lam * Real.sqrt ((x0u + (m_u : ℝ) * h) * (x0v + (m_v : ℝ) * h) / (q : ℝ)) -
                (x0u + (m_u : ℝ) * h) - (x0v + (m_v : ℝ) * h)) =
          ∑ idx ∈ (Finset.Icc lo_u hi_u).sigma (fun m_u =>
              Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))),
            (lam * Real.sqrt ((x0u + (idx.1 : ℝ) * h) * (x0v + (idx.2 : ℝ) * h) / (q : ℝ)) -
              (x0u + (idx.1 : ℝ) * h) - (x0v + (idx.2 : ℝ) * h)) :=
        Finset.sum_sigma' _ _ _
      rw [hsig]
      have hr_mem : r.1 < q ∧ r.2 < q ∧ q ∣ r.1 * r.2 := by
        simp only [R, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hr
        exact ⟨hr.1.1, hr.1.2, hr.2⟩
      -- Map `⟨m_u, m_v⟩ ↦ ((r.1 + q * m_u.toNat), (r.2 + q * m_v.toNat))`.
      symm
      refine Finset.sum_bij_ne_zero
        (fun idx _ _ => (r.1 + q * idx.1.toNat, r.2 + q * idx.2.toNat)) ?_ ?_ ?_ ?_
      · -- Maps into the filtered box with nonzero weight:
        intro ⟨m_u, m_v⟩ hidx _
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hidx
        rcases hidx with ⟨⟨hmu_lo, hmu_hi⟩, ⟨hmv_lo, hmv_hi⟩⟩
        have hsu_lo : s0 (q : ℝ) lam ≤ x0u + (m_u : ℝ) * h := by
          have h1 : (s0 (q : ℝ) lam - x0u) / h ≤ (m_u : ℝ) :=
            le_trans (Int.le_ceil _) (by exact_mod_cast hmu_lo)
          have h2 := (div_le_iff₀ hh_pos).mp h1; linarith
        have hsu_hi : x0u + (m_u : ℝ) * h ≤ s3 (q : ℝ) lam := by
          have h1 : (m_u : ℝ) ≤ (s3 (q : ℝ) lam - x0u) / h :=
            le_trans (by exact_mod_cast hmu_hi) (Int.floor_le _)
          have h2 := (le_div_iff₀ hh_pos).mp h1; linarith
        have hmu_nn : 0 ≤ m_u := by
          have hpos : 0 < x0u + (m_u : ℝ) * h := lt_of_lt_of_le hord.1 hsu_lo
          have hx0_lt : x0u < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.1) hsqX
          have hmR : (-1 : ℝ) < (m_u : ℝ) := by nlinarith
          have : (-1 : ℤ) < m_u := by exact_mod_cast hmR
          omega
        set s := x0u + (m_u : ℝ) * h
        have htv_lo : tLo (q : ℝ) lam s ≤ x0v + (m_v : ℝ) * h := by
          have h1 : (tLo (q : ℝ) lam s - x0v) / h ≤ (m_v : ℝ) :=
            le_trans (Int.le_ceil _) (by exact_mod_cast hmv_lo)
          have h2 := (div_le_iff₀ hh_pos).mp h1; linarith
        have htv_hi : x0v + (m_v : ℝ) * h ≤ tHi (q : ℝ) lam s := by
          have h1 : (m_v : ℝ) ≤ (tHi (q : ℝ) lam s - x0v) / h :=
            le_trans (by exact_mod_cast hmv_hi) (Int.floor_le _)
          have h2 := (le_div_iff₀ hh_pos).mp h1; linarith
        have hmv_nn : 0 ≤ m_v := by
          have hpos : 0 < x0v + (m_v : ℝ) * h :=
            lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hsu_lo)) htv_lo
          have hx0_lt : x0v < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.2.1) hsqX
          have hmR : (-1 : ℝ) < (m_v : ℝ) := by nlinarith
          have : (-1 : ℤ) < m_v := by exact_mod_cast hmR
          omega
        have hu_eq : ((r.1 + q * m_u.toNat : ℕ) : ℝ) / Real.sqrt (X : ℝ) = s := by
          push_cast
          have htoNat : ((m_u.toNat : ℕ) : ℝ) = (m_u : ℝ) := by
            have : (m_u.toNat : ℤ) = m_u := Int.toNat_of_nonneg hmu_nn
            exact_mod_cast this
          rw [htoNat]; dsimp [s, x0u, h]; ring
        have hv_eq : ((r.2 + q * m_v.toNat : ℕ) : ℝ) / Real.sqrt (X : ℝ) = x0v + (m_v : ℝ) * h := by
          push_cast
          have htoNat : ((m_v.toNat : ℕ) : ℝ) = (m_v : ℝ) := by
            have : (m_v.toNat : ℤ) = m_v := Int.toNat_of_nonneg hmv_nn
            exact_mod_cast this
          rw [htoNat]; dsimp [x0v, h]; ring
        have hbox := hsupp_in_box (r.1 + q * m_u.toNat) (r.2 + q * m_v.toNat)
          (by rwa [hu_eq]) (by rwa [hu_eq]) (by rw [hu_eq, hv_eq]; exact htv_lo)
          (by rw [hu_eq, hv_eq]; exact htv_hi)
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        refine ⟨⟨⟨⟨hbox.1, hbox.2.1⟩, ⟨hbox.2.2.1, hbox.2.2.2⟩⟩, ?_⟩, ?_⟩
        · have hmod : (r.1 + q * m_u.toNat) * (r.2 + q * m_v.toNat) ≡ r.1 * r.2 [MOD q] := by
            simp [Nat.ModEq, Nat.mul_mod, Nat.add_mod]
          exact (Nat.dvd_iff_mod_eq_zero).mpr (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd hr_mem.2.2)
        · ext <;> simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_mem.1, Nat.mod_eq_of_lt hr_mem.2.1]
      · -- Injectivity:
        intro ⟨m_u1, m_v1⟩ h1 _ ⟨m_u2, m_v2⟩ h2 _ heq
        simp only [Prod.mk.injEq] at heq
        simp only [Finset.mem_sigma, Finset.mem_Icc] at h1 h2
        have hmu_nn1 : 0 ≤ m_u1 := by
          have h1' : (s0 (q : ℝ) lam - x0u) / h ≤ (m_u1 : ℝ) :=
            le_trans (Int.le_ceil _) (by exact_mod_cast h1.1.1)
          have h2' := (div_le_iff₀ hh_pos).mp h1'
          have hx0_lt : x0u < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.1) hsqX
          have : (-1 : ℤ) < m_u1 := by exact_mod_cast (show (-1 : ℝ) < (m_u1 : ℝ) by nlinarith [hord.1])
          omega
        have hmu_nn2 : 0 ≤ m_u2 := by
          have h1' : (s0 (q : ℝ) lam - x0u) / h ≤ (m_u2 : ℝ) :=
            le_trans (Int.le_ceil _) (by exact_mod_cast h2.1.1)
          have h2' := (div_le_iff₀ hh_pos).mp h1'
          have hx0_lt : x0u < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.1) hsqX
          have : (-1 : ℤ) < m_u2 := by exact_mod_cast (show (-1 : ℝ) < (m_u2 : ℝ) by nlinarith [hord.1])
          omega
        have hmv_nn1 : 0 ≤ m_v1 := by
          have hs_lo : s0 (q : ℝ) lam ≤ x0u + (m_u1 : ℝ) * h := by
            have h1c : (lo_u : ℝ) ≤ (m_u1 : ℝ) := by exact_mod_cast h1.1.1
            have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h1c); linarith
          have ht_lo : tLo (q : ℝ) lam (x0u + (m_u1 : ℝ) * h) ≤ x0v + (m_v1 : ℝ) * h := by
            have h2c : (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u1 : ℝ) * h) - x0v) / h) : ℝ) ≤ (m_v1 : ℝ) := by
              exact_mod_cast h1.2.1
            have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h2c); linarith
          have hx0_lt : x0v < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.2.1) hsqX
          have hpos : 0 < x0v + (m_v1 : ℝ) * h := lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hs_lo)) ht_lo
          have : (-1 : ℤ) < m_v1 := by exact_mod_cast (show (-1 : ℝ) < (m_v1 : ℝ) by nlinarith)
          omega
        have hmv_nn2 : 0 ≤ m_v2 := by
          have hs_lo : s0 (q : ℝ) lam ≤ x0u + (m_u2 : ℝ) * h := by
            have h1c : (lo_u : ℝ) ≤ (m_u2 : ℝ) := by exact_mod_cast h2.1.1
            have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h1c); linarith
          have ht_lo : tLo (q : ℝ) lam (x0u + (m_u2 : ℝ) * h) ≤ x0v + (m_v2 : ℝ) * h := by
            have h2c : (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u2 : ℝ) * h) - x0v) / h) : ℝ) ≤ (m_v2 : ℝ) := by
              exact_mod_cast h2.2.1
            have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h2c); linarith
          have hx0_lt : x0v < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.2.1) hsqX
          have hpos : 0 < x0v + (m_v2 : ℝ) * h := lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hs_lo)) ht_lo
          have : (-1 : ℤ) < m_v2 := by exact_mod_cast (show (-1 : ℝ) < (m_v2 : ℝ) by nlinarith)
          omega
        have hu_eq : m_u1.toNat = m_u2.toNat := by
          have : q * m_u1.toNat = q * m_u2.toNat := by omega
          exact mul_left_cancel₀ (by omega) this
        have hv_eq : m_v1.toNat = m_v2.toNat := by
          have : q * m_v1.toNat = q * m_v2.toNat := by omega
          exact mul_left_cancel₀ (by omega) this
        have hmu : m_u1 = m_u2 := by omega
        have hmv : m_v1 = m_v2 := by omega
        subst hmu; subst hmv; rfl
      · -- Surjectivity onto nonzero terms in residue class `r`:
        intro ⟨u, v⟩ hp hne
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq] at hp
        rcases hp with ⟨⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, _⟩, ⟨humod, hvmod⟩⟩
        have hu_pos : (0 : ℝ) < (u : ℝ) / Real.sqrt (X : ℝ) := div_pos (by exact_mod_cast hu1) hsqX
        have hv_pos : (0 : ℝ) < (v : ℝ) / Real.sqrt (X : ℝ) := div_pos (by exact_mod_cast hv1) hsqX
        rw [weightF_eq_ite hqR hlam hu_pos hv_pos] at hne
        have hst : tLo (q : ℝ) lam ((u : ℝ) / Real.sqrt (X : ℝ)) ≤ (v : ℝ) / Real.sqrt (X : ℝ) ∧
            (v : ℝ) / Real.sqrt (X : ℝ) ≤ tHi (q : ℝ) lam ((u : ℝ) / Real.sqrt (X : ℝ)) := by
          by_contra hc; rw [if_neg hc] at hne; exact hne rfl
        set s := (u : ℝ) / Real.sqrt (X : ℝ)
        set t := (v : ℝ) / Real.sqrt (X : ℝ)
        have hs0 : s0 (q : ℝ) lam ≤ s := by
          have h1 : (q : ℝ) / s ≤ s * (alpha (q : ℝ) lam) ^ 2 :=
            le_trans (le_max_left _ _) (le_trans hst.1 (le_trans hst.2 (min_le_right _ _)))
          have h2 : (q : ℝ) ≤ (s * alpha (q : ℝ) lam) ^ 2 := by
            have := (div_le_iff₀ hu_pos).mp h1; linarith
          have h3 : Real.sqrt (q : ℝ) ≤ s * alpha (q : ℝ) lam := by
            rw [← Real.sqrt_sq (mul_nonneg hu_pos.le (alpha_pos _ _).le)]
            exact Real.sqrt_le_sqrt h2
          unfold s0; exact (div_le_iff₀ (alpha_pos _ _)).mpr h3
        have hs3 : s ≤ s3 (q : ℝ) lam := by
          have h1 : s / (alpha (q : ℝ) lam) ^ 2 ≤ 2 * (q : ℝ) / s :=
            le_trans (le_max_right _ _) (le_trans hst.1 (le_trans hst.2 (min_le_left _ _)))
          have ha0 := alpha_pos (q : ℝ) lam
          have h2 : s ^ 2 ≤ (Real.sqrt (2 * (q : ℝ)) * alpha (q : ℝ) lam) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            have := (div_le_div_iff₀ (pow_pos ha0 2) hu_pos).mp h1
            linarith
          have h3 : s ≤ Real.sqrt (2 * (q : ℝ)) * alpha (q : ℝ) lam := by
            rw [← Real.sqrt_sq hu_pos.le, ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) ha0.le)]
            exact Real.sqrt_le_sqrt h2
          exact h3
        refine ⟨⟨((u / q : ℕ) : ℤ), ((v / q : ℕ) : ℤ)⟩, ?_, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc]
          have hsu_eq : x0u + ((u / q : ℕ) : ℝ) * h = s := by
            dsimp [x0u, h, s]
            have : (u : ℝ) = ((u % q : ℕ) : ℝ) + (q : ℝ) * ((u / q : ℕ) : ℝ) := by
              have hdiv := (Nat.mod_add_div u q).symm
              exact_mod_cast hdiv
            rw [this]; ring
          have htv_eq : x0v + ((v / q : ℕ) : ℝ) * h = t := by
            dsimp [x0v, h, t]
            have : (v : ℝ) = ((v % q : ℕ) : ℝ) + (q : ℝ) * ((v / q : ℕ) : ℝ) := by
              have hdiv := (Nat.mod_add_div v q).symm
              exact_mod_cast hdiv
            rw [this]; ring
          refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
          · exact Int.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr (by simp only [Int.cast_natCast]; linarith))
          · exact Int.le_floor.mpr ((le_div_iff₀ hh_pos).mpr (by simp only [Int.cast_natCast]; linarith))
          · exact Int.ceil_le.mpr ((div_le_iff₀ hh_pos).mpr (by simp only [Int.cast_natCast]; rw [hsu_eq]; linarith [hst.1]))
          · exact Int.le_floor.mpr ((le_div_iff₀ hh_pos).mpr (by simp only [Int.cast_natCast]; rw [hsu_eq]; linarith [hst.2]))
        · have hsu_eq : x0u + ((u / q : ℕ) : ℝ) * h = s := by
            dsimp [x0u, h, s]
            have : (u : ℝ) = ((u % q : ℕ) : ℝ) + (q : ℝ) * ((u / q : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div u q).symm
            rw [this]; ring
          have htv_eq : x0v + ((v / q : ℕ) : ℝ) * h = t := by
            dsimp [x0v, h, t]
            have : (v : ℝ) = ((v % q : ℕ) : ℝ) + (q : ℝ) * ((v / q : ℕ) : ℝ) := by
              exact_mod_cast (Nat.mod_add_div v q).symm
            rw [this]; ring
          simp only [Int.cast_natCast]; rw [hsu_eq, htv_eq]
          rw [if_pos hst] at hne
          exact hne
        · simp only [Int.toNat_natCast, Prod.mk.injEq]
          exact ⟨Nat.mod_add_div u q, Nat.mod_add_div v q⟩
      · -- Value equality on each matched pair:
        intro ⟨m_u, m_v⟩ hidx _
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hidx
        rcases hidx with ⟨⟨hmu_lo, hmu_hi⟩, ⟨hmv_lo, hmv_hi⟩⟩
        have hsu_lo : s0 (q : ℝ) lam ≤ x0u + (m_u : ℝ) * h := by
          have h1 : (lo_u : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hmu_lo
          have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h1); linarith
        have hmu_nn : 0 ≤ m_u := by
          have hx0_lt : x0u < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.1) hsqX
          have : (-1 : ℤ) < m_u := by exact_mod_cast (show (-1 : ℝ) < (m_u : ℝ) by nlinarith [hord.1])
          omega
        set s := x0u + (m_u : ℝ) * h
        have htv_lo : tLo (q : ℝ) lam s ≤ x0v + (m_v : ℝ) * h := by
          have h1 : (⌈(tLo (q : ℝ) lam s - x0v) / h⌉ : ℝ) ≤ (m_v : ℝ) := by exact_mod_cast hmv_lo
          have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) h1); linarith
        have htv_hi : x0v + (m_v : ℝ) * h ≤ tHi (q : ℝ) lam s := by
          have h1 : (m_v : ℝ) ≤ (⌊(tHi (q : ℝ) lam s - x0v) / h⌋ : ℝ) := by exact_mod_cast hmv_hi
          have := (le_div_iff₀ hh_pos).mp (le_trans h1 (Int.floor_le _)); linarith
        have hmv_nn : 0 ≤ m_v := by
          have hx0_lt : x0v < h := div_lt_div_of_pos_right (by exact_mod_cast hr_mem.2.1) hsqX
          have hpos : 0 < x0v + (m_v : ℝ) * h := lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hsu_lo)) htv_lo
          have : (-1 : ℤ) < m_v := by exact_mod_cast (show (-1 : ℝ) < (m_v : ℝ) by nlinarith)
          omega
        have hu_eq : ((r.1 + q * m_u.toNat : ℕ) : ℝ) / Real.sqrt (X : ℝ) = s := by
          push_cast
          have htoNat : ((m_u.toNat : ℕ) : ℝ) = (m_u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmu_nn
          rw [htoNat]; dsimp [s, x0u, h]; ring
        have hv_eq : ((r.2 + q * m_v.toNat : ℕ) : ℝ) / Real.sqrt (X : ℝ) = x0v + (m_v : ℝ) * h := by
          push_cast
          have htoNat : ((m_v.toNat : ℕ) : ℝ) = (m_v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmv_nn
          rw [htoNat]; dsimp [x0v, h]; ring
        rw [hu_eq, hv_eq, weightF_eq_ite hqR hlam (lt_of_lt_of_le hord.1 hsu_lo)
          (lt_of_lt_of_le (tLo_pos hqR (lt_of_lt_of_le hord.1 hsu_lo)) htv_lo),
          if_pos ⟨htv_lo, htv_hi⟩]
    -- Step B: Bound `|h^2 * gridSum r - mainIntegralFormula q lam| ≤ C_res * h` for each `r ∈ R`.
    have hgrid_err : ∀ r ∈ R, |h ^ 2 * gridSum r - mainIntegralFormula (q : ℝ) lam| ≤ C_res * h := by
      intro r _
      dsimp only [gridSum]
      set x0u := (r.1 : ℝ) / Real.sqrt (X : ℝ)
      set x0v := (r.2 : ℝ) / Real.sqrt (X : ℝ)
      set lo_u := Int.ceil ((s0 (q : ℝ) lam - x0u) / h)
      set hi_u := Int.floor ((s3 (q : ℝ) lam - x0u) / h)
      -- Inner error for each `m_u ∈ Icc lo_u hi_u`:
      have hinner_err : ∀ m_u ∈ Finset.Icc lo_u hi_u,
          let s := x0u + (m_u : ℝ) * h
          let lo_v := Int.ceil ((tLo (q : ℝ) lam s - x0v) / h)
          let hi_v := Int.floor ((tHi (q : ℝ) lam s - x0v) / h)
          |h * (∑ m_v ∈ Finset.Icc lo_v hi_v,
              (lam * Real.sqrt (s * (x0v + (m_v : ℝ) * h) / (q : ℝ)) - s - (x0v + (m_v : ℝ) * h))) -
            innerIntegral (q : ℝ) lam s| ≤ E_t * h := by
        intro m_u hm_u s lo_v hi_v
        rw [Finset.mem_Icc] at hm_u
        have hsu_lo : s0 (q : ℝ) lam ≤ s := by
          have hm1 : (lo_u : ℝ) ≤ (m_u : ℝ) := by exact_mod_cast hm_u.1
          have := (div_le_iff₀ hh_pos).mp (le_trans (Int.le_ceil _) hm1); linarith
        have hsu_hi : s ≤ s3 (q : ℝ) lam := by
          have hm2 : (m_u : ℝ) ≤ (hi_u : ℝ) := by exact_mod_cast hm_u.2
          have := (le_div_iff₀ hh_pos).mp (le_trans hm2 (Int.floor_le _)); linarith
        have hle_t := tLo_le_tHi hqR hlam hsu_lo hsu_hi
        have hbd_t := inner_integrand_bounds hqR hlam hsu_lo hsu_hi
        have hcont_t : ContinuousOn (fun t => lam * Real.sqrt (s * t / (q : ℝ)) - s - t)
            (Set.Icc (tLo (q : ℝ) lam s) (tHi (q : ℝ) lam s)) := by
          refine ((continuousOn_const.mul (ContinuousOn.sqrt ?_)).sub continuousOn_const).sub continuousOn_id
          exact (continuousOn_const.mul continuousOn_id).div_const _
        have hr1 := riemann_sum_lipschitz (x0 := x0v) hle_t hh_pos (by positivity : 0 ≤ M_t) (by positivity : 0 ≤ K_t)
          hcont_t (fun t ht => by rw [abs_of_nonneg (hbd_t.1 t ht).1]; exact (hbd_t.1 t ht).2) hbd_t.2
        have hlen_t : tHi (q : ℝ) lam s - tLo (q : ℝ) lam s ≤ T_max := by
          have htlo_pos := tLo_pos (lam := lam) hqR (lt_of_lt_of_le hord.1 hsu_lo)
          have hthi_le : tHi (q : ℝ) lam s ≤ T_max :=
            le_trans (min_le_left _ _) (div_le_div_of_nonneg_left (by linarith) hord.1 hsu_lo)
          linarith
        have hKt_nn : 0 ≤ K_t := by positivity
        have hKt_mul : K_t * (tHi (q : ℝ) lam s - tLo (q : ℝ) lam s) ≤ K_t * T_max :=
          mul_le_mul_of_nonneg_left hlen_t hKt_nn
        unfold innerIntegral
        calc |h * (∑ m_v ∈ Finset.Icc lo_v hi_v,
                (lam * Real.sqrt (s * (x0v + (m_v : ℝ) * h) / (q : ℝ)) - s - (x0v + (m_v : ℝ) * h))) -
              ∫ t in tLo (q : ℝ) lam s..tHi (q : ℝ) lam s, (lam * Real.sqrt (s * t / (q : ℝ)) - s - t)|
            ≤ K_t * (tHi (q : ℝ) lam s - tLo (q : ℝ) lam s) * h + 3 * M_t * h := hr1
          _ ≤ K_t * T_max * h + 3 * M_t * h := by nlinarith [hKt_mul, hh_pos]
          _ = E_t * h := by dsimp [E_t]; ring
      -- Outer Riemann-sum error for `s ↦ innerIntegral (q : ℝ) lam s`:
      have hcont_s : ContinuousOn (innerIntegral (q : ℝ) lam) (Set.Icc (s0 (q : ℝ) lam) (s3 (q : ℝ) lam)) := by
        intro s hs
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε / (K_s + 1), div_pos hε (by linarith), ?_⟩
        intro s' hs' hdist
        rw [Real.dist_eq] at hdist ⊢
        calc |innerIntegral (q : ℝ) lam s' - innerIntegral (q : ℝ) lam s|
            ≤ K_s * |s' - s| := hKs_lip s' hs' s hs
          _ < K_s * (ε / (K_s + 1)) + 1 * (ε / (K_s + 1)) := by
              nlinarith [div_pos hε (show 0 < K_s + 1 by linarith)]
          _ = ε := by field_simp [(show K_s + 1 ≠ 0 by linarith)]
      have houter := riemann_sum_lipschitz (x0 := x0u) hle03 hh_pos hMs_nn hKs_nn hcont_s hMs_bd hKs_lip
      rw [main_integral_eval hqR hlam] at houter
      -- Bound `(Finset.Icc lo_u hi_u).card * h ≤ (s3 - s0) + h`:
      have hcard_u : ((Finset.Icc lo_u hi_u).card : ℝ) * h ≤ (s3 (q : ℝ) lam - s0 (q : ℝ) lam) + h := by
        by_cases hle : lo_u ≤ hi_u
        · have hcard : ((Finset.Icc lo_u hi_u).card : ℝ) = (hi_u : ℝ) - (lo_u : ℝ) + 1 := by
            rw [Int.card_Icc]
            have : ((hi_u + 1 - lo_u).toNat : ℤ) = hi_u + 1 - lo_u := Int.toNat_of_nonneg (by omega)
            have hR : (((hi_u + 1 - lo_u).toNat : ℕ) : ℝ) = (hi_u : ℝ) + 1 - (lo_u : ℝ) := by exact_mod_cast this
            linarith
          rw [hcard]
          have h1 : (s0 (q : ℝ) lam - x0u) / h ≤ (lo_u : ℝ) := Int.le_ceil _
          have h2 : (hi_u : ℝ) ≤ (s3 (q : ℝ) lam - x0u) / h := Int.floor_le _
          have h3 : (hi_u : ℝ) - (lo_u : ℝ) ≤ (s3 (q : ℝ) lam - s0 (q : ℝ) lam) / h := by
            have : (s3 (q : ℝ) lam - s0 (q : ℝ) lam) / h =
                (s3 (q : ℝ) lam - x0u) / h - (s0 (q : ℝ) lam - x0u) / h := by ring
            linarith
          have h4 := mul_le_mul_of_nonneg_right h3 hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at h4
          linarith
        · rw [Finset.Icc_eq_empty hle, Finset.card_empty, Nat.cast_zero, zero_mul]
          linarith
      -- Combine inner and outer errors via triangle inequality:
      have hcomb :
          h ^ 2 * (∑ m_u ∈ Finset.Icc lo_u hi_u,
              ∑ m_v ∈ Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                  (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h)),
                (lam * Real.sqrt ((x0u + (m_u : ℝ) * h) * (x0v + (m_v : ℝ) * h) / (q : ℝ)) -
                  (x0u + (m_u : ℝ) * h) - (x0v + (m_v : ℝ) * h))) -
            mainIntegralFormula (q : ℝ) lam =
          (h * ∑ m_u ∈ Finset.Icc lo_u hi_u,
              (h * (∑ m_v ∈ Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                  (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h)),
                (lam * Real.sqrt ((x0u + (m_u : ℝ) * h) * (x0v + (m_v : ℝ) * h) / (q : ℝ)) -
                  (x0u + (m_u : ℝ) * h) - (x0v + (m_v : ℝ) * h))) -
                innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h))) +
          (h * (∑ m_u ∈ Finset.Icc lo_u hi_u, innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h)) -
            mainIntegralFormula (q : ℝ) lam) := by
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum, ← mul_assoc, sq]
        ring
      rw [hcomb]
      have hterm1 :
          |h * ∑ m_u ∈ Finset.Icc lo_u hi_u,
              (h * (∑ m_v ∈ Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                  (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h)),
                (lam * Real.sqrt ((x0u + (m_u : ℝ) * h) * (x0v + (m_v : ℝ) * h) / (q : ℝ)) -
                  (x0u + (m_u : ℝ) * h) - (x0v + (m_v : ℝ) * h))) -
                innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h))| ≤
          (s3 (q : ℝ) lam - s0 (q : ℝ) lam + (q : ℝ)) * E_t * h := by
        rw [abs_mul, abs_of_pos hh_pos]
        calc h * |∑ m_u ∈ Finset.Icc lo_u hi_u, _|
            ≤ h * ∑ m_u ∈ Finset.Icc lo_u hi_u, |_| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh_pos.le
          _ ≤ h * ∑ _ ∈ Finset.Icc lo_u hi_u, (E_t * h) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_err) hh_pos.le
          _ = (((Finset.Icc lo_u hi_u).card : ℝ) * h) * (E_t * h) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (s3 (q : ℝ) lam - s0 (q : ℝ) lam + (q : ℝ)) * (E_t * h) := by
              have hEt_nn : 0 ≤ E_t * h := mul_nonneg
                (by dsimp [E_t, K_t, T_max, M_t]; have := hord.1; positivity) hh_pos.le
              exact mul_le_mul_of_nonneg_right (le_trans hcard_u (by linarith)) hEt_nn
          _ = (s3 (q : ℝ) lam - s0 (q : ℝ) lam + (q : ℝ)) * E_t * h := by ring
      have hterm2 : |h * (∑ m_u ∈ Finset.Icc lo_u hi_u, innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h)) -
            mainIntegralFormula (q : ℝ) lam| ≤ E_s * h := by
        dsimp [E_s]; linarith [houter]
      have htri := abs_add_le
        (h * ∑ m_u ∈ Finset.Icc lo_u hi_u,
            (h * (∑ m_v ∈ Finset.Icc (Int.ceil ((tLo (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h))
                (Int.floor ((tHi (q : ℝ) lam (x0u + (m_u : ℝ) * h) - x0v) / h)),
              (lam * Real.sqrt ((x0u + (m_u : ℝ) * h) * (x0v + (m_v : ℝ) * h) / (q : ℝ)) -
                (x0u + (m_u : ℝ) * h) - (x0v + (m_v : ℝ) * h))) -
              innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h)))
        (h * (∑ m_u ∈ Finset.Icc lo_u hi_u, innerIntegral (q : ℝ) lam (x0u + (m_u : ℝ) * h)) -
          mainIntegralFormula (q : ℝ) lam)
      dsimp [C_res]; linarith
    -- Step C: Sum over all `r ∈ R` and divide by `h^2 = q^2 / X`!
    rw [hsplit_R]
    have hh2 : h ^ 2 = (q : ℝ) ^ 2 / (X : ℝ) := by
      dsimp [h]; rw [div_pow, Real.sq_sqrt hX_pos.le]
    have hmain_eq : crtDensity q * mainIntegralFormula (q : ℝ) lam * (X : ℝ) =
        (∑ _ ∈ R, mainIntegralFormula (q : ℝ) lam) / h ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hR_card, hh2]
      field_simp [hqR.ne', hX_pos.ne']
    rw [hmain_eq]
    have hdiv_eq : (∑ r ∈ R, gridSum r) - (∑ _ ∈ R, mainIntegralFormula (q : ℝ) lam) / h ^ 2 =
        (∑ r ∈ R, (h ^ 2 * gridSum r - mainIntegralFormula (q : ℝ) lam)) / h ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      field_simp [(pow_pos hh_pos 2).ne']
    rw [hdiv_eq, abs_div, abs_of_pos (pow_pos hh_pos 2)]
    calc |∑ r ∈ R, (h ^ 2 * gridSum r - mainIntegralFormula (q : ℝ) lam)| / h ^ 2
        ≤ (∑ r ∈ R, |h ^ 2 * gridSum r - mainIntegralFormula (q : ℝ) lam|) / h ^ 2 :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_pos hh_pos 2).le
      _ ≤ (∑ _ ∈ R, C_res * h) / h ^ 2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hgrid_err) (pow_pos hh_pos 2).le
      _ = (R.card : ℝ) * (C_res * h) / h ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (q : ℝ) * crtDensity q * C_res * Real.sqrt (X : ℝ) := by
          rw [hR_card]; dsimp [h]; field_simp [hqR.ne', hsqX.ne']

end CriticalScaleSquareEnergy

