import Mathlib
open Finset
namespace DirectedDyadic

/-- The predecessor's moment gap implies the needed inverse spectral bound. -/
theorem inverse_spectral_bound (m : ℂ) (h : 2 * Complex.normSq m * (1 - m.re) ≤ 1 - Complex.normSq m)
    (hr : m.re ≤ 1) :
    Complex.normSq m ≤ 1 / (1 + 2 * (1 - m.re)) := by
  have hp : 0 < 1 + 2 * (1 - m.re) := by linarith
  apply (le_div_iff₀ hp).mpr
  linarith only [h, show Complex.normSq m * (1 + 2 * (1 - m.re)) =
    Complex.normSq m + 2 * Complex.normSq m * (1 - m.re) by ring]

/-- Exact defect identity underlying the far-frequency covariance calculation. -/
theorem defect_identity {n : ℕ} (z w : Fin n → ℂ) :
    (∑ j, (1 - z j * w j)) =
      (∑ j, (1 - z j)) + (∑ j, (1 - w j)) -
      ∑ j, (1 - z j) * (1 - w j) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Perturbation of powers of contractions: useful without any reality assumption. -/
theorem power_perturbation (z w : ℂ) (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hwk : ‖w ^ k‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    rw [pow_succ, pow_succ, show z ^ k * z - w ^ k * w =
      (z ^ k - w ^ k) * z + w ^ k * (z - w) by ring]
    calc
      _ ≤ ‖(z ^ k - w ^ k) * z‖ + ‖w ^ k * (z - w)‖ := norm_add_le _ _
      _ = ‖z ^ k - w ^ k‖ * ‖z‖ + ‖w ^ k‖ * ‖z - w‖ := by simp only [norm_mul]
      _ ≤ (k : ℝ) * ‖z - w‖ + ‖z - w‖ := by
        have h1 := mul_le_mul_of_nonneg_left hz (norm_nonneg (z ^ k - w ^ k))
        have h2 := mul_le_mul_of_nonneg_right hwk (norm_nonneg (z - w))
        linarith
      _ = ((k + 1 : ℕ) : ℝ) * ‖z - w‖ := by push_cast; ring

#print axioms inverse_spectral_bound
#print axioms defect_identity
#print axioms power_perturbation
end DirectedDyadic
