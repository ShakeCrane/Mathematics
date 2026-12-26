import Mathlib

namespace RedBMasterDichotomyAndVqNine

/-- Master `t₄₇ = 0` vs `t₄₇ ≥ 1` dichotomy for any failure of `11ω ≤ 4Ω + 8`
in the pure `{2, 4}` regime with `T₁`-flow conservation and `s₂_5 ≤ 4 * t₄₇`. -/
theorem master_dichotomy_of_target_failure {vq t41 t47 s21 s22 s2ge3 s2_5 : ℕ}
    (hvq : 1 ≤ vq)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 ≤ 4 * (t41 + t47) + vq)
    (hs5 : s2_5 ≤ 4 * t47)
    (h0_omega : t47 = 0 → 136 ≤ 1 + t41 + (s21 + s22 + s2ge3))
    (hfail : 4 * (vq + 4 * (t41 + t47) + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + (t41 + t47) + (s21 + s22 + s2ge3))) :
    (t47 = 0 ∧ s2_5 = 0 ∧
      136 ≤ 1 + t41 + (s21 + s22 + s2ge3) ∧
      (vq = 1 → 27 ≤ t41) ∧
      46 ≤ 2 * s21 + s22 ∧
      46 ≤ s21 + s22 + s2ge3 ∧
      vq < 7 * t41 + 3) ∨
    (1 ≤ t47 ∧ s2_5 ≤ 4 * t47 ∧
      t41 + t47 + 3 * vq ≤ 2 * s21 + s22 + 2 ∧
      1 ≤ s21 + s22 ∧
      vq < 7 * (t41 + t47) + 3) := by
  by_cases h0 : t47 = 0
  · left
    have hω := h0_omega h0
    refine ⟨h0, by omega, hω, fun hv1 => by omega, by omega, by omega, by omega⟩
  · right
    refine ⟨by omega, hs5, by omega, by omega, by omega⟩

/-- For `v_q ≡ 9 (mod 20)` (in particular `v_q = 9`) in `t₄₇ = ∅` (`5 ∉ S₂`),
combining `q % 24 = 1`, `q % 5 ≠ 1`, `q % 5 ≠ 4`, and `q.Prime` collapses
`q % 120` to just two residue classes: **`{73, 97}`**. -/
theorem euler_mod_120_of_vq_nine {q : ℕ}
    (hq : q.Prime) (hq24 : q % 24 = 1)
    (hne1 : q % 5 ≠ 1) (hne4 : q % 5 ≠ 4) :
    q % 120 = 73 ∨ q % 120 = 97 := by
  have hne0 : q % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hq5 : q = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd).symm
    omega
  have h5 : q % 5 = 2 ∨ q % 5 = 3 := by omega
  rcases h5 with h2 | h3 <;> omega

/-- For `v_q ≡ 5 (mod 8)` in `t₄₇ = ∅` (`q % 8 = 5`, `q % 3 = 1`, `q % 5 ≠ 4`),
`q % 120` is restricted to `{13, 37, 61}`. -/
theorem euler_mod_120_of_vq_five_mod_eight {q : ℕ}
    (hq : q.Prime) (hq8 : q % 8 = 5) (hq3 : q % 3 = 1) (hne4 : q % 5 ≠ 4) :
    q % 120 = 13 ∨ q % 120 = 37 ∨ q % 120 = 61 := by
  have hne0 : q % 5 ≠ 0 := by
    intro h0
    have hd : 5 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have hq5 : q = 5 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hq).mp hd).symm
    omega
  have h5 : q % 5 = 1 ∨ q % 5 = 2 ∨ q % 5 = 3 := by omega
  rcases h5 with h1 | h2 | h3 <;> omega

/-- Tight `t₄₇ ≥ 1` lower bound on `t₄₁ + t₄₇` when `s₂₁` and `s₂₂` are bounded
relative to `v_q`: if `2 * s₂₁ + s₂₂ ≤ 3 * v_q + t₄₇`, then `t₄₁ ≥ 3` suffices
to close `11ω ≤ 4Ω + 8`. -/
theorem target_of_t47_linear_cap {vq t41 t47 s21 s22 s2ge3 : ℕ}
    (hflow : s21 + 2 * s22 + 3 * s2ge3 ≤ 4 * (t41 + t47) + vq)
    (hcap : 2 * s21 + s22 + 3 ≤ t41 + t47 + 3 * vq) :
    11 * (1 + (t41 + t47) + (s21 + s22 + s2ge3)) ≤
    4 * (vq + 4 * (t41 + t47) + 2 * (s21 + s22 + s2ge3)) + 8 := by
  omega

end RedBMasterDichotomyAndVqNine
