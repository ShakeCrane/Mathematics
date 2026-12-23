import Mathlib

theorem Conjectures.CenterManuscripts.BookCommonNeighbours : (by
  classical
  exact ∀ a b : ℝ, 1 ≤ |a-b| → |a-b| ≤ 2 → ∃ u v : ℝ, ∀ z : ℝ, 1 ≤ |a-z| → |a-z| ≤ 2 → 1 ≤ |b-z| → |b-z| ≤ 2 → z=u ∨ z=v) := by
  intro a b h1 h2
  rcases le_total a b with hab | hba
  · by_cases hgap : b = a + 2
    · refine ⟨a + 1, a + 1, ?_⟩
      intro z haz1 haz2 hbz1 hbz2
      rw [abs_le] at haz2 hbz2
      rcases le_abs.mp haz1 with hza | hza <;> rcases le_abs.mp hbz1 with hzb | hzb
      · left; linarith
      · left; linarith
      · left; linarith
      · left; linarith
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
      rcases le_abs.mp haz1 with hza | hza <;> rcases le_abs.mp hbz1 with hzb | hzb
      · left; linarith
      · left; linarith
      · left; linarith
      · left; linarith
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
