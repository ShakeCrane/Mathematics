-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib

@[expose] public section
namespace RedBMasterDichotomyAndVqNine

/-- Stronger projections in the zero branch, with the size premise explicit. -/
theorem zero_branch_bounds {vq t41 s21 s22 s2ge3 : ℕ}
    (hvq : 1 ≤ vq)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 ≤ 4 * t41 + vq)
    (hsize : 136 ≤ 1 + t41 + (s21 + s22 + s2ge3))
    (hfail : 4 * (vq + 4 * t41 + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + t41 + (s21 + s22 + s2ge3))) :
    53 ≤ 2 * s21 + s22 ∧ 85 ≤ s21 + s22 + s2ge3 := by
  have hs : 85 ≤ s21 + s22 + s2ge3 := by omega
  refine ⟨?_, hs⟩
  by_cases h : t41 ≤ 50
  · omega
  by_cases h' : t41 = 51
  · have : 86 ≤ s21 + s22 + s2ge3 := by omega
    omega
  omega

/-- The split and the auxiliary count are abstract. The bound 136 is an input. -/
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

/-- A CRT calculation. No exponent or nondivisibility condition alone is used. -/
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

/-- A second CRT calculation with explicit residue assumptions. -/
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
