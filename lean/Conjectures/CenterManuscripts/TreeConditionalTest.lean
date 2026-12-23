import Mathlib

theorem Conjectures.CenterManuscripts.TreeConditionalTest : (by
  classical
  exact ∀ (p E O : ℕ → ℝ) (L : ℝ), Filter.Tendsto p Filter.atTop (nhds (1/2)) → Filter.Tendsto (fun n => p n * E n + (1-p n) * O n) Filter.atTop (nhds L) → Filter.Tendsto (fun n => E n - O n) Filter.atTop (nhds 0) → Filter.Tendsto E Filter.atTop (nhds L) ∧ Filter.Tendsto O Filter.atTop (nhds L)) := by
  intro p E O L hp hmix hdiff
  have hO : Filter.Tendsto O Filter.atTop (nhds L) := by
    have h1 : Filter.Tendsto (fun n => (p n * E n + (1 - p n) * O n) - p n * (E n - O n)) Filter.atTop (nhds (L - (1 / 2) * 0)) :=
      hmix.sub (hp.mul hdiff)
    have h2 : (fun n => (p n * E n + (1 - p n) * O n) - p n * (E n - O n)) = O := by
      ext n; ring
    rw [h2, mul_zero, sub_zero] at h1
    exact h1
  have hE : Filter.Tendsto E Filter.atTop (nhds L) := by
    have h1 : Filter.Tendsto (fun n => O n + (E n - O n)) Filter.atTop (nhds (L + 0)) :=
      hO.add hdiff
    have h2 : (fun n => O n + (E n - O n)) = E := by
      ext n; ring
    rw [h2, add_zero] at h1
    exact h1
  exact ⟨hE, hO⟩
