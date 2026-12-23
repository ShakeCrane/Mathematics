import Mathlib

theorem Conjectures.CenterManuscripts.TreeResidualTestBound : (by
  classical
  exact ∀ (I : Type) (s : Finset I) (p q f : I → ℝ) (M : ℝ), (∀ i ∈ s, |f i| ≤ M) → |(∑ i ∈ s, p i * f i) - ∑ i ∈ s, q i * f i| ≤ M * ∑ i ∈ s, |p i - q i|) := by
  intro I s p q f M hM
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  calc |∑ i ∈ s, (p i * f i - q i * f i)|
      ≤ ∑ i ∈ s, |p i * f i - q i * f i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ s, |p i - q i| * |f i| := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← sub_mul, abs_mul]
    _ ≤ ∑ i ∈ s, M * |p i - q i| := by
        apply Finset.sum_le_sum
        intro i hi
        have := mul_le_mul_of_nonneg_left (hM i hi) (abs_nonneg (p i - q i))
        linarith
