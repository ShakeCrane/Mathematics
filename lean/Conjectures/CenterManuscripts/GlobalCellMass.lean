import Mathlib

theorem Conjectures.CenterManuscripts.GlobalCellMass : (by
  classical
  exact ∀ a b c d A B C D W V : ℝ, 0<V → 0<a-b-c-d → a≤A → B≤b → C≤c → D≤d → A-B-C-D ≤ W/V → 0<W) := by
  intro a b c d A B C D W V hV hpos ha hB hC hD hW
  have h1 : 0 < W / V := by linarith
  have h2 : 0 < W / V * V := mul_pos h1 hV
  rwa [div_mul_cancel₀ W (ne_of_gt hV)] at h2
