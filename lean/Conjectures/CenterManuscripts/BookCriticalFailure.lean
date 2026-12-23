import Mathlib

theorem Conjectures.CenterManuscripts.BookCriticalFailure : (by
  classical
  exact ¬ (fun t : ℝ => ∃ x : Fin 5 → ℝ, Function.Injective x ∧ ∀ i j, i ≠ j → (i.val < 2 ∨ j.val < 2) → 1 ≤ |x i-x j| ∧ |x i-x j| ≤ t) 2 ∧ ∀ t : ℝ, 2 < t → (fun t : ℝ => ∃ x : Fin 5 → ℝ, Function.Injective x ∧ ∀ i j, i ≠ j → (i.val < 2 ∨ j.val < 2) → 1 ≤ |x i-x j| ∧ |x i-x j| ≤ t) t) := by
  have bcn : ∀ a b : ℝ, 1 ≤ |a - b| → |a - b| ≤ 2 → ∃ u v : ℝ, ∀ z : ℝ, 1 ≤ |a - z| → |a - z| ≤ 2 → 1 ≤ |b - z| → |b - z| ≤ 2 → z = u ∨ z = v := by
    intro a b h1 h2
    rcases le_total a b with hab | hba
    · by_cases hgap : b = a + 2
      · refine ⟨a + 1, a + 1, ?_⟩
        intro z haz1 haz2 hbz1 hbz2
        rw [abs_le] at haz2 hbz2
        rcases le_abs.mp haz1 with hza | hza <;> rcases le_abs.mp hbz1 with hzb | hzb <;> (left; linarith)
      · refine ⟨a - 1, a + 2, ?_⟩
        intro z haz1 haz2 hbz1 hbz2
        rw [abs_of_nonpos (by linarith)] at h1 h2
        have hlt : b < a + 2 := lt_of_le_of_ne (by linarith) hgap
        rw [abs_le] at haz2 hbz2
        rcases le_abs.mp haz1 with hza | hza <;> rcases le_abs.mp hbz1 with hzb | hzb
        · left; linarith
        · exfalso; linarith
        · exfalso; linarith
        · right; linarith
    · by_cases hgap : a = b + 2
      · refine ⟨b + 1, b + 1, ?_⟩
        intro z haz1 haz2 hbz1 hbz2
        rw [abs_le] at haz2 hbz2
        rcases le_abs.mp haz1 with hza | hza <;> rcases le_abs.mp hbz1 with hzb | hzb <;> (left; linarith)
      · refine ⟨b - 1, b + 2, ?_⟩
        intro z haz1 haz2 hbz1 hbz2
        rw [abs_of_nonneg (by linarith)] at h1 h2
        have hlt : a < b + 2 := lt_of_le_of_ne (by linarith) hgap
        rw [abs_le] at haz2 hbz2
        rcases le_abs.mp hbz1 with hzb | hzb <;> rcases le_abs.mp haz1 with hza | hza
        · left; linarith
        · exfalso; linarith
        · exfalso; linarith
        · right; linarith
  constructor
  · rintro ⟨x, hinj, hadj⟩
    have ⟨h1, h2⟩ := hadj 0 1 (by decide) (by decide)
    obtain ⟨u, v, huv⟩ := bcn (x 0) (x 1) h1 h2
    have c2 := huv (x 2) (hadj 0 2 (by decide) (by decide)).1 (hadj 0 2 (by decide) (by decide)).2 (hadj 1 2 (by decide) (by decide)).1 (hadj 1 2 (by decide) (by decide)).2
    have c3 := huv (x 3) (hadj 0 3 (by decide) (by decide)).1 (hadj 0 3 (by decide) (by decide)).2 (hadj 1 3 (by decide) (by decide)).1 (hadj 1 3 (by decide) (by decide)).2
    have c4 := huv (x 4) (hadj 0 4 (by decide) (by decide)).1 (hadj 0 4 (by decide) (by decide)).2 (hadj 1 4 (by decide) (by decide)).1 (hadj 1 4 (by decide) (by decide)).2
    rcases c2 with h2 | h2 <;> rcases c3 with h3 | h3 <;> rcases c4 with h4 | h4
    · exact absurd (hinj (h2.trans h3.symm)) (by decide)
    · exact absurd (hinj (h2.trans h3.symm)) (by decide)
    · exact absurd (hinj (h2.trans h4.symm)) (by decide)
    · exact absurd (hinj (h3.trans h4.symm)) (by decide)
    · exact absurd (hinj (h3.trans h4.symm)) (by decide)
    · exact absurd (hinj (h2.trans h4.symm)) (by decide)
    · exact absurd (hinj (h2.trans h3.symm)) (by decide)
    · exact absurd (hinj (h2.trans h3.symm)) (by decide)
  · intro t ht
    let ε : ℝ := min ((t - 2) / 2) (1 / 2)
    have hεpos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hεt : ε ≤ (t - 2) / 2 := min_le_left _ _
    have hε1 : ε ≤ 1 / 2 := min_le_right _ _
    let x : Fin 5 → ℝ := ![0, 1, -1, -1 - ε, 2]
    refine ⟨x, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢ <;> linarith
    · intro i j hne hcond
      fin_cases i <;> fin_cases j <;>
        simp [x] at hne hcond ⊢ <;>
        constructor <;>
        (first
          | linarith
          | (rw [abs_of_nonneg (by linarith)]; linarith)
          | (rw [abs_of_nonpos (by linarith)]; linarith)
          | (rw [abs_le]; constructor <;> linarith))
