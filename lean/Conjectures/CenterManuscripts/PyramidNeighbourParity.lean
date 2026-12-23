import Mathlib

theorem Conjectures.CenterManuscripts.PyramidNeighbourParity : (by
  classical
  exact ∀ x y : ℕ, 0<x → 0<y → x≠y → (x+y).Prime → (Even x ↔ Odd y)) := by
  intro x y hx hy hne hp
  have hge3 : 3 ≤ x + y := by omega
  have hodd : Odd (x + y) := hp.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at hodd
  rw [Nat.even_iff, Nat.odd_iff]
  omega
