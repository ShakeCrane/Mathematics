import CriticalScaleSquareEnergy.LatticeSum
import CriticalScaleSquareEnergy.Parametrization

open Finset Real

namespace CriticalScaleSquareEnergy

/-- Number of windows `n ∈ [X, 2X)` containing the collision parameterized by `(k, u, v)`. -/
noncomputable def windowCount (k : ℕ) (lam : ℝ) (X u v : ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter (fun n =>
    n + k ≤ u * v / (2 * k) ∧
    u * v / (2 * k) + u + v + k ≤ n + windowHeight lam n)).card

/-- For any `(u, v)` and `X ≥ 1`, `windowCount k lam X u v ≤ lam * √(2X) + 1`. -/
lemma windowCount_le {k : ℕ} {lam : ℝ} (hlam : 0 < lam) {X u v : ℕ} (hX : 1 ≤ X) :
    (windowCount k lam X u v : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) + 1 := by
  unfold windowCount
  set S := (Finset.Ico X (2 * X)).filter (fun n =>
    n + k ≤ u * v / (2 * k) ∧
    u * v / (2 * k) + u + v + k ≤ n + windowHeight lam n)
  by_cases hne : S.Nonempty
  · set a := u * v / (2 * k) - k
    set Hmax := Nat.floor (lam * Real.sqrt (2 * (X : ℝ)))
    have hsub : S ⊆ Finset.Icc (a - Hmax) a := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨_, hn2X⟩, hlo, hhi⟩
      have hH_le : windowHeight lam n ≤ Hmax := by
        unfold windowHeight
        apply Nat.floor_mono
        apply mul_le_mul_of_nonneg_left _ hlam.le
        exact Real.sqrt_le_sqrt (by exact_mod_cast (le_of_lt hn2X))
      simp only [Finset.mem_Icc]
      omega
    have hcard : S.card ≤ Hmax + 1 := by
      calc S.card ≤ (Finset.Icc (a - Hmax) a).card := Finset.card_le_card hsub
        _ = a + 1 - (a - Hmax) := Nat.card_Icc _ _
        _ ≤ Hmax + 1 := by omega
    have hHmax_le : (Hmax : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) :=
      Nat.floor_le (by positivity)
    have hcardR : (S.card : ℝ) ≤ (Hmax : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

set_option maxHeartbeats 800000 in
/-- Uniform `O_{q,λ}(1)` approximation to `windowCount` on the middle region. -/
lemma windowCount_middle_approx {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 2 * Real.sqrt ((2 * k : ℕ) : ℝ) < lam)
    {X u v : ℕ} (hX : 1 ≤ X) (hdvd : (2 * k) ∣ u * v)
    (hX_big : (lam ^ 2 + 2) ^ 2 ≤ (X : ℝ))
    (hr_lo : 1 + (lam * Real.sqrt 2 + (k : ℝ) + 2) / Real.sqrt (X : ℝ) ≤
      (u * v : ℝ) / (((2 * k : ℕ) : ℝ) * (X : ℝ)))
    (hr_hi : (u * v : ℝ) / (((2 * k : ℕ) : ℝ) * (X : ℝ)) ≤
      2 - (lam * Real.sqrt 2 + (k : ℝ) + 2) / Real.sqrt (X : ℝ)) :
    |(windowCount k lam X u v : ℝ) -
      Real.sqrt (X : ℝ) * weightF ((2 * k : ℕ) : ℝ) lam
        ((u : ℝ) / Real.sqrt (X : ℝ)) ((v : ℝ) / Real.sqrt (X : ℝ))| ≤
      lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3 := by
  have hq : 1 ≤ 2 * k := by omega
  have hqR : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hq
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsqX : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  set q := 2 * k
  set r : ℝ := (u * v : ℝ) / ((q : ℝ) * (X : ℝ))
  set C0 : ℝ := lam * Real.sqrt 2 + (k : ℝ) + 2
  have h1_le_r : 1 ≤ r := by
    have : 0 ≤ C0 / Real.sqrt (X : ℝ) := by positivity
    linarith
  have hr_le_2 : r ≤ 2 := by
    have : 0 ≤ C0 / Real.sqrt (X : ℝ) := by positivity
    linarith
  have hdiv_eq : ((u * v / q : ℕ) : ℝ) = r * (X : ℝ) := by
    have h1 : (q : ℝ) * ((u * v / q : ℕ) : ℝ) = (u * v : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    dsimp [r]
    field_simp [hqR.ne', hX_pos.ne']
    linarith
  have hC0_mul : C0 / Real.sqrt (X : ℝ) * (X : ℝ) = C0 * Real.sqrt (X : ℝ) := by
    field_simp [hsqX.ne']; rw [Real.sq_sqrt hX_pos.le]
  have hXk_le : X + k ≤ u * v / q := by
    have h1 : (X : ℝ) + C0 * Real.sqrt (X : ℝ) ≤ r * (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hr_lo hX_pos.le
      rw [add_mul, one_mul, hC0_mul] at hm; exact hm
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have h2 : (X : ℝ) + (k : ℝ) ≤ ((u * v / q : ℕ) : ℝ) := by
      rw [hdiv_eq]
      dsimp [C0] at h1
      nlinarith [mul_nonneg hlam_pos.le (Real.sqrt_nonneg 2), hsq1]
    exact_mod_cast h2
  set a := u * v / q - k
  have ha_eq : (a : ℝ) = r * (X : ℝ) - (k : ℝ) := by
    have h1 : (a : ℝ) + (k : ℝ) = ((u * v / q : ℕ) : ℝ) := by
      exact_mod_cast (show a + k = u * v / q by omega)
    linarith
  have ha_ge : (X : ℝ) + lam * Real.sqrt (2 * (X : ℝ)) + 2 ≤ (a : ℝ) := by
    have h1 : (X : ℝ) + C0 * Real.sqrt (X : ℝ) ≤ r * (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hr_lo hX_pos.le
      rw [add_mul, one_mul, hC0_mul] at hm; exact hm
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have hsq2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
      Real.sqrt_mul (by norm_num) (X : ℝ)
    rw [ha_eq, hsq2X]
    dsimp [C0] at h1
    nlinarith [mul_nonneg hlam_pos.le (Real.sqrt_nonneg 2), hsq1]
  have ha_lt_2X : a < 2 * X := by
    have h1 : r * (X : ℝ) ≤ 2 * (X : ℝ) - C0 * Real.sqrt (X : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hr_hi hX_pos.le
      rw [sub_mul, hC0_mul] at hm; exact hm
    have h2 : (a : ℝ) < (2 * X : ℕ) := by
      push_cast; rw [ha_eq]; dsimp [C0] at h1
      nlinarith [mul_nonneg hlam_pos.le (Real.sqrt_nonneg 2), hsqX]
    exact_mod_cast h2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by
    have hnn : 0 ≤ lam * Real.sqrt (2 * (X : ℝ)) := mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)
    linarith [ha_ge, hX_pos]
  have ha_ge_X : (X : ℝ) ≤ (a : ℝ) := by
    have hnn : 0 ≤ lam * Real.sqrt (2 * (X : ℝ)) := mul_nonneg hlam_pos.le (Real.sqrt_nonneg _)
    linarith [ha_ge]
  set L : ℕ := u + v + q
  -- Characterize `windowCount` via `m = a - n`:
  -- Any admissible `n` has `a - n ≤ ⌊lam * √a - L⌋`, and every `m` with `0 ≤ m ≤ lam * √a - L - lam^2 - 1`
  -- gives an admissible `n = a - m ∈ [X, 2X)`.
  set S := (Finset.Ico X (2 * X)).filter (fun n =>
    n + k ≤ u * v / q ∧ u * v / q + u + v + k ≤ n + windowHeight lam n)
  set target : ℝ := lam * Real.sqrt (a : ℝ) - (L : ℝ)
  have hcard_hi : (S.card : ℝ) ≤ max 0 target + 1 := by
    by_cases ht : target < 0
    · -- No admissible `n` exists!
      have hempty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hn
        have hn_le_a : n ≤ a := by omega
        have hH_le : (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (a : ℝ) := by
          calc (windowHeight lam n : ℝ)
              ≤ lam * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
            _ ≤ lam * Real.sqrt (a : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn_le_a)) hlam_pos.le
        have hstep : (L : ℝ) ≤ (windowHeight lam n : ℝ) := by
          have : L ≤ windowHeight lam n := by omega
          exact_mod_cast this
        dsimp [target] at ht
        linarith
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      linarith [le_max_left (0 : ℝ) target]
    · push Not at ht
      have hsub : S ⊆ Finset.Icc (a - Nat.floor target) a := by
        intro n hn
        simp only [S, Finset.mem_filter, Finset.mem_Ico] at hn
        have hn_le_a : n ≤ a := by omega
        have hH_le : (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (a : ℝ) := by
          calc (windowHeight lam n : ℝ)
              ≤ lam * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
            _ ≤ lam * Real.sqrt (a : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn_le_a)) hlam_pos.le
        have hm_le : ((a - n : ℕ) : ℝ) ≤ target := by
          have h1 : a - n + L ≤ windowHeight lam n := by omega
          have h2 : ((a - n : ℕ) : ℝ) + (L : ℝ) ≤ (windowHeight lam n : ℝ) := by exact_mod_cast h1
          dsimp [target]; linarith
        have hm_fl : a - n ≤ Nat.floor target := Nat.le_floor hm_le
        simp only [Finset.mem_Icc]; omega
      have hle : S.card ≤ Nat.floor target + 1 := by
        calc S.card ≤ (Finset.Icc (a - Nat.floor target) a).card := Finset.card_le_card hsub
          _ = a + 1 - (a - Nat.floor target) := Nat.card_Icc _ _
          _ ≤ Nat.floor target + 1 := by omega
      have hfl : (Nat.floor target : ℝ) ≤ target := Nat.floor_le ht
      have hleR : (S.card : ℝ) ≤ (Nat.floor target : ℝ) + 1 := by exact_mod_cast hle
      rw [max_eq_right ht]; linarith
  have hcard_lo : max 0 target - (lam ^ 2 + 2) ≤ (S.card : ℝ) := by
    by_cases ht : target ≤ lam ^ 2 + 2
    · have h1 : max 0 target ≤ lam ^ 2 + 2 := max_le (by positivity) ht
      have hnn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at ht
      have ht_pos : 0 < target := lt_trans (by positivity) ht
      set M_lo := Nat.floor (target - lam ^ 2 - 1)
      have hsub : Finset.Icc (a - M_lo) a ⊆ S := by
        intro n hn
        simp only [Finset.mem_Icc] at hn
        set m := a - n
        have hm_le : (m : ℝ) ≤ target - lam ^ 2 - 1 :=
          le_trans (by exact_mod_cast (show m ≤ M_lo by omega)) (Nat.floor_le (by linarith))
        have hm_le_sq : (m : ℝ) ≤ lam * Real.sqrt (a : ℝ) := by
          dsimp [target] at hm_le
          have hLnn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
          nlinarith [sq_nonneg lam]
        have hn_ge_X : X ≤ n := by
          have ha_le_2X : (a : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast ha_lt_2X.le
          have h1 : (m : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) :=
            le_trans hm_le_sq (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_le_2X) hlam_pos.le)
          have h2 : (X : ℝ) ≤ (a : ℝ) - (m : ℝ) := by linarith
          have h3 : (a : ℝ) - (m : ℝ) = (n : ℝ) := by
            have : n + m = a := by omega
            have : (n : ℝ) + (m : ℝ) = (a : ℝ) := by exact_mod_cast this
            linarith
          exact_mod_cast (show (X : ℝ) ≤ (n : ℝ) by linarith)
        have hsqrt_diff : lam * Real.sqrt (a : ℝ) - lam * Real.sqrt (n : ℝ) ≤ lam ^ 2 := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hsum_pos : 0 < Real.sqrt (a : ℝ) + Real.sqrt (n : ℝ) := by positivity
          have hmul : (Real.sqrt (a : ℝ) - Real.sqrt (n : ℝ)) * (Real.sqrt (a : ℝ) + Real.sqrt (n : ℝ)) = (m : ℝ) := by
            have hnm : (a : ℝ) - (n : ℝ) = (m : ℝ) := by
              have : n + m = a := by omega
              have : (n : ℝ) + (m : ℝ) = (a : ℝ) := by exact_mod_cast this
              linarith
            nlinarith [Real.sq_sqrt ha_pos.le, Real.sq_sqrt hn_nn]
          have hdiv : Real.sqrt (a : ℝ) - Real.sqrt (n : ℝ) ≤ (m : ℝ) / Real.sqrt (a : ℝ) := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr ha_pos)]
            have hle_sum : Real.sqrt (a : ℝ) ≤ Real.sqrt (a : ℝ) + Real.sqrt (n : ℝ) := by
              linarith [Real.sqrt_nonneg (n : ℝ)]
            have hdiff_nn : 0 ≤ Real.sqrt (a : ℝ) - Real.sqrt (n : ℝ) :=
              sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast hn.2))
            calc (Real.sqrt (a : ℝ) - Real.sqrt (n : ℝ)) * Real.sqrt (a : ℝ)
                ≤ (Real.sqrt (a : ℝ) - Real.sqrt (n : ℝ)) * (Real.sqrt (a : ℝ) + Real.sqrt (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hle_sum hdiff_nn
              _ = (m : ℝ) := hmul
          have hbound : lam * ((m : ℝ) / Real.sqrt (a : ℝ)) ≤ lam ^ 2 := by
            rw [mul_div_assoc', div_le_iff₀ (Real.sqrt_pos.mpr ha_pos)]
            nlinarith [hm_le_sq]
          nlinarith
        have hfl_gt : lam * Real.sqrt (n : ℝ) - 1 < (windowHeight lam n : ℝ) := by
          unfold windowHeight; exact Nat.sub_one_lt_floor _
        have hH_ge : (m : ℝ) + (L : ℝ) ≤ (windowHeight lam n : ℝ) := by
          dsimp [target] at hm_le; linarith
        have hH_geN : m + L ≤ windowHeight lam n := by exact_mod_cast hH_ge
        simp only [S, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hn_ge_X, lt_of_le_of_lt hn.2 ha_lt_2X⟩, by omega, by omega⟩
      have hM_le_a : M_lo ≤ a := by
        have ha_le_2X : (a : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast ha_lt_2X.le
        have h1 : (M_lo : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) := by
          calc (M_lo : ℝ) ≤ target - lam ^ 2 - 1 := Nat.floor_le (by linarith)
            _ ≤ lam * Real.sqrt (a : ℝ) := by
                dsimp [target]; nlinarith [sq_nonneg lam, (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
            _ ≤ lam * Real.sqrt (2 * (X : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha_le_2X) hlam_pos.le
        exact_mod_cast (show (M_lo : ℝ) ≤ (a : ℝ) by linarith)
      have hcard_ge : M_lo + 1 ≤ S.card := by
        calc M_lo + 1 = a + 1 - (a - M_lo) := by omega
          _ = (Finset.Icc (a - M_lo) a).card := (Nat.card_Icc _ _).symm
          _ ≤ S.card := Finset.card_le_card hsub
      have hfl_gt : target - lam ^ 2 - 2 < (M_lo : ℝ) := by
        have := Nat.sub_one_lt_floor (target - lam ^ 2 - 1); linarith
      have hcardR : (M_lo : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hcard_ge
      rw [max_eq_right ht_pos.le]; linarith
  -- Compare `max 0 target` with `√X * weightF q lam (u/√X) (v/√X)`:
  have hw_eq : Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((u : ℝ) / Real.sqrt (X : ℝ)) ((v : ℝ) / Real.sqrt (X : ℝ)) =
      max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ))) := by
    have hst : ((u : ℝ) / Real.sqrt (X : ℝ)) * ((v : ℝ) / Real.sqrt (X : ℝ)) = (q : ℝ) * r := by
      dsimp [r]; field_simp [hqR.ne', hX_pos.ne', hsqX.ne']
      rw [Real.sq_sqrt hX_pos.le]; ring
    have hcond : (q : ℝ) ≤ ((u : ℝ) / Real.sqrt (X : ℝ)) * ((v : ℝ) / Real.sqrt (X : ℝ)) ∧
        ((u : ℝ) / Real.sqrt (X : ℝ)) * ((v : ℝ) / Real.sqrt (X : ℝ)) ≤ 2 * (q : ℝ) := by
      rw [hst]; constructor <;> nlinarith
    unfold weightF
    rw [if_pos hcond, hst, mul_div_cancel_left₀ _ hqR.ne', mul_max_of_nonneg _ _ hsqX.le, mul_zero]
    congr 1
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt r = Real.sqrt (r * (X : ℝ)) := by
      rw [← Real.sqrt_mul hX_pos.le, mul_comm]
    calc Real.sqrt (X : ℝ) * (lam * Real.sqrt r - (u : ℝ) / Real.sqrt (X : ℝ) - (v : ℝ) / Real.sqrt (X : ℝ))
        = lam * (Real.sqrt (X : ℝ) * Real.sqrt r) -
          Real.sqrt (X : ℝ) * ((u : ℝ) / Real.sqrt (X : ℝ)) -
          Real.sqrt (X : ℝ) * ((v : ℝ) / Real.sqrt (X : ℝ)) := by ring
      _ = lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)) := by
          rw [hsq, mul_div_cancel₀ _ hsqX.ne', mul_div_cancel₀ _ hsqX.ne']; ring
  have hdiff_target : |target - (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))| ≤
      lam * (k : ℝ) + (q : ℝ) := by
    have hL : (L : ℝ) = (u : ℝ) + (v : ℝ) + (q : ℝ) := by dsimp [L]; push_cast; ring
    have heq : target - (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ))) =
        -(lam * (Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ)) + (q : ℝ)) := by
      dsimp [target]; rw [hL]; ring
    rw [heq, abs_neg]
    have hsq_diff : Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ) ≤ (k : ℝ) := by
      have hmul : (Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ)) *
          (Real.sqrt (r * (X : ℝ)) + Real.sqrt (a : ℝ)) = (k : ℝ) := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ r * (X : ℝ)), Real.sq_sqrt ha_pos.le, ha_eq]
      have h1 : (1 : ℝ) ≤ Real.sqrt (r * (X : ℝ)) + Real.sqrt (a : ℝ) := by
        have : (1 : ℝ) ≤ Real.sqrt (a : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [show (1 : ℝ) ≤ (X : ℝ) by exact_mod_cast hX])
        linarith [Real.sqrt_nonneg (r * (X : ℝ))]
      have hnn : 0 ≤ Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    have hnn_all : 0 ≤ lam * (Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ)) + (q : ℝ) := by
      have : 0 ≤ Real.sqrt (r * (X : ℝ)) - Real.sqrt (a : ℝ) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      positivity
    rw [abs_of_nonneg hnn_all]
    nlinarith
  have hmax_lip : |max 0 target - max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))| ≤
      |target - (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))| := by
    have := abs_max_sub_max_le_max (0 : ℝ) target 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))
    simpa [abs_nonneg] using this
  rw [hw_eq]
  change |(S.card : ℝ) - max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))| ≤ _
  have h1 : |(S.card : ℝ) - max 0 target| ≤ lam ^ 2 + 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg lam]
  have htri := abs_add_le ((S.card : ℝ) - max 0 target)
    (max 0 target - max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ))))
  have hadd : ((S.card : ℝ) - max 0 target) +
      (max 0 target - max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ)))) =
      (S.card : ℝ) - max 0 (lam * Real.sqrt (r * (X : ℝ)) - ((u : ℝ) + (v : ℝ))) := by ring
  rw [hadd] at htri
  have hq_cast : ((2 * k : ℕ) : ℝ) = (2 * k : ℝ) := by push_cast; ring
  dsimp [q] at hdiff_target
  linarith

/-- Endpoint strip pair count: for `X ≥ 1` and `C0 > 0`, the number of `(u, v) ∈ [1, U]²`
    satisfying `|u*v - c*q*X| ≤ C0*q*√X` (with `c ∈ {1, 2}`) is `O_{q,λ}(√X)`. -/
lemma endpoint_strip_card {q : ℕ} (hq : 1 ≤ q) {lam C0 c : ℝ} (hlam : 0 < lam)
    (hC0 : 0 < C0) (hc : 1 ≤ c) {X U : ℕ} (hX : 1 ≤ X)
    (hU_le : (U : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) + 1)
    (hX_big : (2 * C0) ^ 2 ≤ (X : ℝ)) :
    (((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p =>
      |(p.1 * p.2 : ℝ) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))).card : ℝ) ≤
      (lam * Real.sqrt 2 + 1) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1) * Real.sqrt (X : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hsqX : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
  have hU_bd : (U : ℝ) ≤ (lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ) := by
    have hsq2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
      Real.sqrt_mul (by norm_num) (X : ℝ)
    rw [hsq2X] at hU_le; nlinarith
  have h2C0 : 2 * C0 ≤ Real.sqrt (X : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C0)]
    exact Real.sqrt_le_sqrt hX_big
  -- Fiber over `u ∈ Icc 1 U`:
  set S := (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p =>
    |(p.1 * p.2 : ℝ) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))
  have hcard_eq : (S.card : ℝ) = ∑ u ∈ Finset.Icc 1 U,
      (((Finset.Icc 1 U).filter (fun v : ℕ =>
        |((u : ℝ) * (v : ℝ)) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))).card : ℝ) := by
    have hnat : S.card = ∑ u ∈ Finset.Icc 1 U,
        ((Finset.Icc 1 U).filter (fun v : ℕ =>
          |((u : ℝ) * (v : ℝ)) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))).card := by
      simp only [S, Finset.card_filter, Finset.sum_product]
    exact_mod_cast hnat
  rw [hcard_eq]
  -- Bound each fiber by `4 * C0 * (lam * √2 + 1) + 1`:
  have hfiber : ∀ u ∈ Finset.Icc 1 U,
      (((Finset.Icc 1 U).filter (fun v : ℕ =>
        |((u : ℝ) * (v : ℝ)) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))).card : ℝ) ≤
      4 * C0 * (lam * Real.sqrt 2 + 1) + 1 := by
    intro u hu
    set F := (Finset.Icc 1 U).filter (fun v : ℕ =>
      |((u : ℝ) * (v : ℝ)) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))
    by_cases hne : F.Nonempty
    · rcases hne with ⟨v0, hv0_mem⟩
      have hv0 := hv0_mem
      simp only [F, Finset.mem_filter, Finset.mem_Icc] at hv0
      -- Lower bound on `u`: `u * v0 ≥ c*q*X - C0*q*√X ≥ q*X/2`, and `v0 ≤ U`, so `u ≥ q*X/(2*U)`.
      have huv0 : (q : ℝ) * (X : ℝ) / 2 ≤ (u : ℝ) * (v0 : ℝ) := by
        have h1 := (abs_le.mp hv0.2).1
        have hsqX2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        have h2a : 2 * C0 * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by nlinarith [h2C0, hsqX2, hsqX]
        have h2 : C0 * (q : ℝ) * Real.sqrt (X : ℝ) ≤ (q : ℝ) * (X : ℝ) / 2 := by nlinarith [h2a, hqR]
        have h3 : (q : ℝ) * (X : ℝ) ≤ c * (q : ℝ) * (X : ℝ) := by nlinarith [hc, mul_pos hqR hX_pos]
        linarith
      have hu_pos : (0 : ℝ) < (u : ℝ) := by
        have : 1 ≤ u := (Finset.mem_Icc.mp hu).1; exact_mod_cast this
      have hv0_le : (v0 : ℝ) ≤ (lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ) :=
        le_trans (by exact_mod_cast hv0.1.2) hU_bd
      have hu_ge : (q : ℝ) * Real.sqrt (X : ℝ) / (2 * (lam * Real.sqrt 2 + 1)) ≤ (u : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hsqX2 : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hX_pos.le
        nlinarith
      -- Any two elements `v1, v2 ∈ F` satisfy `|v1 - v2| ≤ 2 * C0 * q * √X / u ≤ 4 * C0 * (lam * √2 + 1)`.
      set vmin := F.min' ⟨v0, hv0_mem⟩
      set vmax := F.max' ⟨v0, hv0_mem⟩
      have hmin_mem : vmin ∈ F := Finset.min'_mem F _
      have hmax_mem : vmax ∈ F := Finset.max'_mem F _
      have hmin_le : vmin ≤ vmax := Finset.min'_le F vmax hmax_mem
      have hdiff_uv : (u : ℝ) * ((vmax : ℝ) - (vmin : ℝ)) ≤ 2 * C0 * (q : ℝ) * Real.sqrt (X : ℝ) := by
        have h1 := abs_le.mp (Finset.mem_filter.mp hmin_mem).2
        have h2 := abs_le.mp (Finset.mem_filter.mp hmax_mem).2
        linarith
      have hdiff_v : (vmax : ℝ) - (vmin : ℝ) ≤ 4 * C0 * (lam * Real.sqrt 2 + 1) := by
        have h1 : (q : ℝ) * Real.sqrt (X : ℝ) / (2 * (lam * Real.sqrt 2 + 1)) * ((vmax : ℝ) - (vmin : ℝ)) ≤
            2 * C0 * (q : ℝ) * Real.sqrt (X : ℝ) := by
          have hnn : 0 ≤ (vmax : ℝ) - (vmin : ℝ) := by
            have : (vmin : ℝ) ≤ (vmax : ℝ) := by exact_mod_cast hmin_le
            linarith
          calc _ ≤ (u : ℝ) * ((vmax : ℝ) - (vmin : ℝ)) := mul_le_mul_of_nonneg_right hu_ge hnn
            _ ≤ _ := hdiff_uv
        have hden : 0 < (q : ℝ) * Real.sqrt (X : ℝ) := mul_pos hqR hsqX
        have hden2 : 0 < 2 * (lam * Real.sqrt 2 + 1) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden2] at h1
        nlinarith
      have hsub : F ⊆ Finset.Icc vmin vmax := fun v hv =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le F v hv, Finset.le_max' F v hv⟩
      have hcard_le : F.card ≤ vmax - vmin + 1 := by
        calc F.card ≤ (Finset.Icc vmin vmax).card := Finset.card_le_card hsub
          _ = vmax + 1 - vmin := Nat.card_Icc _ _
          _ = vmax - vmin + 1 := by omega
      have hcast : ((vmax - vmin : ℕ) : ℝ) = (vmax : ℝ) - (vmin : ℝ) := Nat.cast_sub hmin_le
      have hcardR : (F.card : ℝ) ≤ ((vmax - vmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
      positivity
  calc ∑ u ∈ Finset.Icc 1 U,
        (((Finset.Icc 1 U).filter (fun v : ℕ =>
          |((u : ℝ) * (v : ℝ)) - c * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))).card : ℝ)
      ≤ ∑ _ ∈ Finset.Icc 1 U, (4 * C0 * (lam * Real.sqrt 2 + 1) + 1) := Finset.sum_le_sum hfiber
    _ = ((Finset.Icc 1 U).card : ℝ) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (U : ℝ) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1) := by simp
    _ ≤ (lam * Real.sqrt 2 + 1) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1) * Real.sqrt (X : ℝ) := by
        have hnn : 0 ≤ 4 * C0 * (lam * Real.sqrt 2 + 1) + 1 := by positivity
        nlinarith

set_option maxHeartbeats 800000 in
/-- Lemma 3.2 (Window-count asymptotic, Eq. 3.3):
    For fixed `k ≥ 1` and `λ > 2 √(2k)`,
    `∑_{u,v, 2k∣uv} N_X(u, v) = ρ(2k) I(2k, λ) X^(3/2) + O_{k,λ}(X)`. -/
theorem window_count_asymptotic {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 2 * Real.sqrt ((2 * k : ℕ) : ℝ) < lam) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      let U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
      |∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
          (windowCount k lam X p.1 p.2 : ℝ) -
        crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam * (X : ℝ) ^ ((3 : ℝ) / 2)| ≤
        C * (X : ℝ) := by
  have hq : 1 ≤ 2 * k := by omega
  have hqR : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hq
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam
  rcases lattice_sum_bound hq hlam with ⟨C_lat, hClat_nn, hlat⟩
  set C0 : ℝ := lam * Real.sqrt 2 + (k : ℝ) + 2
  have hC0_pos : 0 < C0 := by positivity
  set X0 : ℕ := max 1 (Nat.ceil (max ((2 * C0) ^ 2) ((lam ^ 2 + 2) ^ 2)))
  set C_mid : ℝ := (lam * Real.sqrt 2 + 1) ^ 2 * (lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3)
  set C_strip : ℝ := 2 * ((lam * Real.sqrt 2 + 1) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1)) *
    (2 * lam * Real.sqrt 2 + 1)
  set C_big : ℝ := C_mid + C_strip + C_lat
  -- Handle finitely many small `1 ≤ X < X0` by taking max over `Finset.Ico 1 X0`:
  let errFn : ℕ → ℝ := fun X =>
    let U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
    |∑ p ∈ ((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => (2 * k) ∣ p.1 * p.2)),
        (windowCount k lam X p.1 p.2 : ℝ) -
      crtDensity (2 * k) * mainIntegralFormula ((2 * k : ℕ) : ℝ) lam * (X : ℝ) ^ ((3 : ℝ) / 2)|
  set C_small : ℝ := ∑ X ∈ Finset.Ico 1 X0, errFn X
  refine ⟨C_big + C_small, by positivity, ?_⟩
  intro X hX
  by_cases hsmall : X < X0
  · have hmem : X ∈ Finset.Ico 1 X0 := Finset.mem_Ico.mpr ⟨hX, hsmall⟩
    have hle : errFn X ≤ C_small :=
      Finset.single_le_sum (f := errFn) (fun _ _ => abs_nonneg _) hmem
    have h1X : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hCbig_nn : 0 ≤ C_big := by positivity
    have hCsmall_nn : 0 ≤ C_small := Finset.sum_nonneg fun _ _ => abs_nonneg _
    change errFn X ≤ (C_big + C_small) * (X : ℝ)
    nlinarith
  · push Not at hsmall
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    have hsqX : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hX_pos
    have hsq1 : (1 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hX)
    have hX_big1 : (2 * C0) ^ 2 ≤ (X : ℝ) := by
      have h1 : Nat.ceil (max ((2 * C0) ^ 2) ((lam ^ 2 + 2) ^ 2)) ≤ X := le_trans (le_max_right _ _) hsmall
      exact le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast h1))
    have hX_big2 : (lam ^ 2 + 2) ^ 2 ≤ (X : ℝ) := by
      have h1 : Nat.ceil (max ((2 * C0) ^ 2) ((lam ^ 2 + 2) ^ 2)) ≤ X := le_trans (le_max_right _ _) hsmall
      exact le_trans (le_max_right _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast h1))
    set q := 2 * k
    set U := Nat.ceil (lam * Real.sqrt (2 * (X : ℝ)))
    have hU_ge : lam * Real.sqrt (2 * (X : ℝ)) ≤ (U : ℝ) := Nat.le_ceil _
    have hU_le : (U : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hU_bd : (U : ℝ) ≤ (lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ) := by
      have hsq2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
        Real.sqrt_mul (by norm_num) (X : ℝ)
      rw [hsq2X] at hU_le; nlinarith
    set Box := (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p => q ∣ p.1 * p.2)
    have hX32 : (X : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (X : ℝ) * (X : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hX_pos.ne']
      norm_num
    rw [hX32]
    -- Split `∑ Box N - √X * ∑ Box F` into Middle + Strip1 + Strip2 + Outer:
    have hlatX := hlat X U hX hU_ge
    have hstep_lat :
        |Real.sqrt (X : ℝ) * (∑ p ∈ Box,
            weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) -
          crtDensity q * mainIntegralFormula (q : ℝ) lam * (Real.sqrt (X : ℝ) * (X : ℝ))| ≤
        C_lat * (X : ℝ) := by
      have hrearr :
          Real.sqrt (X : ℝ) * (∑ p ∈ Box,
              weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) -
            crtDensity q * mainIntegralFormula (q : ℝ) lam * (Real.sqrt (X : ℝ) * (X : ℝ)) =
          Real.sqrt (X : ℝ) * ((∑ p ∈ Box,
              weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) -
            crtDensity q * mainIntegralFormula (q : ℝ) lam * (X : ℝ)) := by ring
      rw [hrearr, abs_mul, abs_of_pos hsqX]
      calc Real.sqrt (X : ℝ) * |_| ≤ Real.sqrt (X : ℝ) * (C_lat * Real.sqrt (X : ℝ)) :=
            mul_le_mul_of_nonneg_left hlatX hsqX.le
        _ = C_lat * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = C_lat * (X : ℝ) := by rw [Real.mul_self_sqrt hX_pos.le]
    -- Bound `|∑ p ∈ Box, (windowCount - √X * weightF)| ≤ (C_mid + C_strip) * X`:
    have hdiff_sum :
        |∑ p ∈ Box, ((windowCount k lam X p.1 p.2 : ℝ) -
          Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)))| ≤
        (C_mid + C_strip) * (X : ℝ) := by
      -- Partition `Box` into `Mid` (where `1 + C0/√X ≤ r ≤ 2 - C0/√X`) and `Rest`.
      let isMid : ℕ × ℕ → Prop := fun p =>
        1 + C0 / Real.sqrt (X : ℝ) ≤ (p.1 * p.2 : ℝ) / ((q : ℝ) * (X : ℝ)) ∧
        (p.1 * p.2 : ℝ) / ((q : ℝ) * (X : ℝ)) ≤ 2 - C0 / Real.sqrt (X : ℝ)
      letI : DecidablePred isMid := Classical.decPred _
      have hsplit_box :
          ∑ p ∈ Box, |(windowCount k lam X p.1 p.2 : ℝ) -
            Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| =
          (∑ p ∈ Box.filter isMid, |(windowCount k lam X p.1 p.2 : ℝ) -
            Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))|) +
          (∑ p ∈ Box.filter (fun p => ¬ isMid p), |(windowCount k lam X p.1 p.2 : ℝ) -
            Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))|) :=
        (Finset.sum_filter_add_sum_filter_not Box isMid _).symm
      -- Middle sum bound:
      have hmid_bd :
          ∑ p ∈ Box.filter isMid, |(windowCount k lam X p.1 p.2 : ℝ) -
            Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| ≤
          C_mid * (X : ℝ) := by
        calc ∑ p ∈ Box.filter isMid, |_|
            ≤ ∑ _ ∈ Box.filter isMid, (lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [Finset.mem_filter] at hp
              exact windowCount_middle_approx hk hlam hX (Finset.mem_filter.mp hp.1).2 hX_big2 hp.2.1 hp.2.2
          _ = ((Box.filter isMid).card : ℝ) * (lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (U : ℝ) ^ 2 * (lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3) := by
              have hcard : (Box.filter isMid).card ≤ U ^ 2 := by
                calc (Box.filter isMid).card ≤ Box.card := Finset.card_filter_le _ _
                  _ ≤ (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).card := Finset.card_filter_le _ _
                  _ = U ^ 2 := by rw [Finset.card_product, Nat.card_Icc]; simp [sq]
              have hcardR : ((Box.filter isMid).card : ℝ) ≤ (U : ℝ) ^ 2 := by exact_mod_cast hcard
              have hnn : 0 ≤ lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3 := by positivity
              exact mul_le_mul_of_nonneg_right hcardR hnn
          _ ≤ C_mid * (X : ℝ) := by
              have hU2 : (U : ℝ) ^ 2 ≤ (lam * Real.sqrt 2 + 1) ^ 2 * (X : ℝ) := by
                have := mul_self_le_mul_self (Nat.cast_nonneg U) hU_bd
                rw [← sq, ← sq, mul_pow, Real.sq_sqrt hX_pos.le] at this
                exact this
              have hnn : 0 ≤ lam ^ 2 + lam * (k : ℝ) + (2 * k : ℝ) + 3 := by positivity
              dsimp [C_mid]; nlinarith
      -- Rest sum bound: any nonzero term in `Box.filter (¬ isMid)` lies in Strip1 ∪ Strip2!
      set Strip1 := (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p =>
        |(p.1 * p.2 : ℝ) - 1 * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))
      set Strip2 := (Finset.Icc 1 U ×ˢ Finset.Icc 1 U).filter (fun p =>
        |(p.1 * p.2 : ℝ) - 2 * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ))
      have hrest_bd :
          ∑ p ∈ Box.filter (fun p => ¬ isMid p), |(windowCount k lam X p.1 p.2 : ℝ) -
            Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| ≤
          C_strip * (X : ℝ) := by
        -- Show every nonzero term lies in `Strip1 ∪ Strip2`, and bound each term by `(2*lam*√2 + 1) * √X`.
        have hzero_outside : ∀ p ∈ Box.filter (fun p => ¬ isMid p), p ∉ Strip1 ∪ Strip2 →
            |(windowCount k lam X p.1 p.2 : ℝ) -
              Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| = 0 := by
          intro p hp hnot
          rw [Finset.mem_filter] at hp
          have hp_box := (Finset.mem_filter.mp hp.1).1
          have hp_dvd := (Finset.mem_filter.mp hp.1).2
          have hnot1 : ¬ (|(p.1 * p.2 : ℝ) - 1 * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ)) := by
            intro h; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp_box, h⟩))
          have hnot2 : ¬ (|(p.1 * p.2 : ℝ) - 2 * (q : ℝ) * (X : ℝ)| ≤ C0 * (q : ℝ) * Real.sqrt (X : ℝ)) := by
            intro h; exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp_box, h⟩))
          push Not at hnot1 hnot2
          set r := (p.1 * p.2 : ℝ) / ((q : ℝ) * (X : ℝ))
          have hr_eq : (p.1 * p.2 : ℝ) = r * ((q : ℝ) * (X : ℝ)) := by
            dsimp [r]; field_simp [hqR.ne', hX_pos.ne']
          have hC0_scale : C0 * (q : ℝ) * Real.sqrt (X : ℝ) = (C0 / Real.sqrt (X : ℝ)) * ((q : ℝ) * (X : ℝ)) := by
            field_simp [hsqX.ne']; rw [Real.sq_sqrt hX_pos.le]
          -- From `¬ isMid p`, `hnot1`, `hnot2`, deduce `r < 1 ∨ r > 2 + C0/√X`:
          have houter : r < 1 ∨ 2 + C0 / Real.sqrt (X : ℝ) < r := by
            by_contra hc
            push Not at hc
            have hmid_cond : isMid p := by
              constructor
              · by_contra hlt; push Not at hlt
                have h1 : |r - 1| ≤ C0 / Real.sqrt (X : ℝ) := by rw [abs_le]; constructor <;> linarith
                have hmul : |(r - 1) * ((q : ℝ) * (X : ℝ))| ≤ (C0 / Real.sqrt (X : ℝ)) * ((q : ℝ) * (X : ℝ)) := by
                  rw [abs_mul, abs_of_pos (mul_pos hqR hX_pos)]
                  exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hqR.le hX_pos.le)
                have hsub_eq : (r - 1) * ((q : ℝ) * (X : ℝ)) = (p.1 * p.2 : ℝ) - 1 * (q : ℝ) * (X : ℝ) := by
                  rw [hr_eq]; ring
                rw [hsub_eq, ← hC0_scale] at hmul; linarith
              · by_contra hgt; push Not at hgt
                have h1 : |r - 2| ≤ C0 / Real.sqrt (X : ℝ) := by rw [abs_le]; constructor <;> linarith
                have hmul : |(r - 2) * ((q : ℝ) * (X : ℝ))| ≤ (C0 / Real.sqrt (X : ℝ)) * ((q : ℝ) * (X : ℝ)) := by
                  rw [abs_mul, abs_of_pos (mul_pos hqR hX_pos)]
                  exact mul_le_mul_of_nonneg_right h1 (mul_nonneg hqR.le hX_pos.le)
                have hsub_eq : (r - 2) * ((q : ℝ) * (X : ℝ)) = (p.1 * p.2 : ℝ) - 2 * (q : ℝ) * (X : ℝ) := by
                  rw [hr_eq]; ring
                rw [hsub_eq, ← hC0_scale] at hmul; linarith
            exact hp.2 hmid_cond
          -- Show BOTH `weightF = 0` AND `windowCount = 0`:
          have hw0 : weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) = 0 := by
            unfold weightF
            have hst : ((p.1 : ℝ) / Real.sqrt (X : ℝ)) * ((p.2 : ℝ) / Real.sqrt (X : ℝ)) = (q : ℝ) * r := by
              dsimp [r]; field_simp [hqR.ne', hX_pos.ne', hsqX.ne']; rw [Real.sq_sqrt hX_pos.le]; ring
            rw [hst, if_neg]
            rintro ⟨h1, h2⟩
            rcases houter with hlt | hgt
            · nlinarith
            · have : 0 < C0 / Real.sqrt (X : ℝ) := div_pos hC0_pos hsqX
              nlinarith
          have hwc0 : windowCount k lam X p.1 p.2 = 0 := by
            unfold windowCount
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro n hn
            simp only [Finset.mem_filter, Finset.mem_Ico] at hn
            rcases hn with ⟨⟨hnX, hn2X⟩, hlo, hhi⟩
            have hdiv : ((p.1 * p.2 / (2 * k) : ℕ) : ℝ) = r * (X : ℝ) := by
              have h1 : (q : ℝ) * ((p.1 * p.2 / (2 * k) : ℕ) : ℝ) = (p.1 * p.2 : ℝ) := by
                exact_mod_cast Nat.mul_div_cancel' hp_dvd
              rw [hr_eq] at h1; nlinarith
            rcases houter with hlt | hgt
            · have : (X : ℝ) + (k : ℝ) ≤ r * (X : ℝ) := by
                rw [← hdiv]; exact_mod_cast (show X + k ≤ p.1 * p.2 / (2 * k) by omega)
              nlinarith
            · have hH_le : (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (2 * (X : ℝ)) := by
                calc (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
                  _ ≤ lam * Real.sqrt (2 * (X : ℝ)) :=
                      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hn2X.le)) hlam_pos.le
              have h1 : r * (X : ℝ) ≤ (2 * X : ℝ) + lam * Real.sqrt (2 * (X : ℝ)) := by
                have hN : p.1 * p.2 / (2 * k) ≤ n + windowHeight lam n := by omega
                have hR : ((p.1 * p.2 / (2 * k) : ℕ) : ℝ) ≤ (n : ℝ) + (windowHeight lam n : ℝ) := by exact_mod_cast hN
                have hn2XR : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X.le
                linarith
              have hsq2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
                Real.sqrt_mul (by norm_num) (X : ℝ)
              have h2 : (2 + C0 / Real.sqrt (X : ℝ)) * (X : ℝ) < r * (X : ℝ) :=
                mul_lt_mul_of_pos_right hgt hX_pos
              have h3 : (C0 / Real.sqrt (X : ℝ)) * (X : ℝ) = C0 * Real.sqrt (X : ℝ) := by
                field_simp [hsqX.ne']; rw [Real.sq_sqrt hX_pos.le]
              rw [add_mul, h3] at h2
              rw [hsq2X] at h1
              dsimp [C0] at h2
              nlinarith
          rw [hw0, hwc0, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
        have hsum_le_union :
            ∑ p ∈ Box.filter (fun p => ¬ isMid p), |(windowCount k lam X p.1 p.2 : ℝ) -
              Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| ≤
            ∑ p ∈ Strip1 ∪ Strip2, |(windowCount k lam X p.1 p.2 : ℝ) -
              Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| := by
          calc ∑ p ∈ Box.filter (fun p => ¬ isMid p), _
              = ∑ p ∈ (Box.filter (fun p => ¬ isMid p)).filter (fun p => p ∈ Strip1 ∪ Strip2), _ := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_
                exact hzero_outside p hp (fun hmem => hnot (Finset.mem_filter.mpr ⟨hp, hmem⟩))
            _ ≤ ∑ p ∈ Strip1 ∪ Strip2, _ := by
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => (Finset.mem_filter.mp hp).2)
                  (fun _ _ _ => abs_nonneg _)
        have hterm_strip : ∀ p ∈ Strip1 ∪ Strip2,
            |(windowCount k lam X p.1 p.2 : ℝ) -
              Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))| ≤
            (2 * lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ) := by
          intro p _
          have hwc := windowCount_le (k := k) hlam_pos hX (u := p.1) (v := p.2)
          have hw_bd : 0 ≤ weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) ∧
              weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)) ≤ lam * Real.sqrt 2 := by
            unfold weightF
            split_ifs with hcond
            · refine ⟨le_max_left _ _, max_le (by positivity) ?_⟩
              have hsq : Real.sqrt (((p.1 : ℝ) / Real.sqrt (X : ℝ)) * ((p.2 : ℝ) / Real.sqrt (X : ℝ)) / (q : ℝ)) ≤ Real.sqrt 2 :=
                Real.sqrt_le_sqrt ((div_le_iff₀ hqR).mpr (by linarith [hcond.2]))
              have hnn1 : 0 ≤ (p.1 : ℝ) / Real.sqrt (X : ℝ) := by positivity
              have hnn2 : 0 ≤ (p.2 : ℝ) / Real.sqrt (X : ℝ) := by positivity
              nlinarith
            · exact ⟨le_rfl, by positivity⟩
          have hsq2X : Real.sqrt (2 * (X : ℝ)) = Real.sqrt 2 * Real.sqrt (X : ℝ) :=
            Real.sqrt_mul (by norm_num) (X : ℝ)
          rw [hsq2X] at hwc
          have hwc_nn : (0 : ℝ) ≤ (windowCount k lam X p.1 p.2 : ℝ) := Nat.cast_nonneg _
          rw [abs_le]; constructor <;> nlinarith
        have hstrip1 := endpoint_strip_card hq hlam_pos hC0_pos (c := 1) le_rfl hX hU_le hX_big1
        have hstrip2 := endpoint_strip_card hq hlam_pos hC0_pos (c := 2) (by norm_num) hX hU_le hX_big1
        have hunion_card : ((Strip1 ∪ Strip2).card : ℝ) ≤
            2 * ((lam * Real.sqrt 2 + 1) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1)) * Real.sqrt (X : ℝ) := by
          have h1 : (Strip1 ∪ Strip2).card ≤ Strip1.card + Strip2.card := Finset.card_union_le _ _
          have h2 : ((Strip1 ∪ Strip2).card : ℝ) ≤ (Strip1.card : ℝ) + (Strip2.card : ℝ) := by exact_mod_cast h1
          linarith
        calc ∑ p ∈ Box.filter (fun p => ¬ isMid p), _
            ≤ ∑ p ∈ Strip1 ∪ Strip2, _ := hsum_le_union
          _ ≤ ∑ _ ∈ Strip1 ∪ Strip2, ((2 * lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ)) :=
              Finset.sum_le_sum hterm_strip
          _ = ((Strip1 ∪ Strip2).card : ℝ) * ((2 * lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((lam * Real.sqrt 2 + 1) * (4 * C0 * (lam * Real.sqrt 2 + 1) + 1)) * Real.sqrt (X : ℝ)) *
                ((2 * lam * Real.sqrt 2 + 1) * Real.sqrt (X : ℝ)) :=
              mul_le_mul_of_nonneg_right hunion_card (by positivity)
          _ = C_strip * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by dsimp [C_strip]; ring
          _ = C_strip * (X : ℝ) := by rw [Real.mul_self_sqrt hX_pos.le]
      calc |∑ p ∈ Box, ((windowCount k lam X p.1 p.2 : ℝ) -
              Real.sqrt (X : ℝ) * weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)))|
          ≤ ∑ p ∈ Box, |_| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := hsplit_box
        _ ≤ C_mid * (X : ℝ) + C_strip * (X : ℝ) := add_le_add hmid_bd hrest_bd
        _ = (C_mid + C_strip) * (X : ℝ) := by ring
    -- Combine `hdiff_sum` and `hstep_lat` via triangle inequality!
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiff_sum
    have htri := abs_add_le
      ((∑ p ∈ Box, (windowCount k lam X p.1 p.2 : ℝ)) -
        Real.sqrt (X : ℝ) * ∑ p ∈ Box, weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ)))
      (Real.sqrt (X : ℝ) * (∑ p ∈ Box, weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) -
        crtDensity q * mainIntegralFormula (q : ℝ) lam * (Real.sqrt (X : ℝ) * (X : ℝ)))
    have hadd_eq :
        ((∑ p ∈ Box, (windowCount k lam X p.1 p.2 : ℝ)) -
          Real.sqrt (X : ℝ) * ∑ p ∈ Box, weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) +
        (Real.sqrt (X : ℝ) * (∑ p ∈ Box, weightF (q : ℝ) lam ((p.1 : ℝ) / Real.sqrt (X : ℝ)) ((p.2 : ℝ) / Real.sqrt (X : ℝ))) -
          crtDensity q * mainIntegralFormula (q : ℝ) lam * (Real.sqrt (X : ℝ) * (X : ℝ))) =
        (∑ p ∈ Box, (windowCount k lam X p.1 p.2 : ℝ)) -
          crtDensity q * mainIntegralFormula (q : ℝ) lam * (Real.sqrt (X : ℝ) * (X : ℝ)) := by ring
    rw [hadd_eq] at htri
    have hCsmall_nn : 0 ≤ C_small := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [C_big]; nlinarith

end CriticalScaleSquareEnergy
