import Mathlib

theorem Conjectures.CenterManuscripts.CriticalNumeratorBound : (by
  classical
  exact ∀ p q a b n : ℕ, 0 < q → 0 < b → 0 < a → p.Coprime q → (p:ℝ)/q=(a:ℝ)/b → a+2≤n → p+2≤n) := by
  intro p q a b n hq hb ha hcop heq hle
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hb)
  have hmulR : (p * b : ℝ) = (a * q : ℝ) := by
    field_simp [hq', hb'] at heq
    linarith
  have hmul : p * b = a * q := by exact_mod_cast hmulR
  have hdvd : p ∣ a * q := ⟨b, hmul.symm⟩
  have hpa : p ∣ a := hcop.dvd_of_dvd_mul_right hdvd
  have hple : p ≤ a := Nat.le_of_dvd ha hpa
  omega
