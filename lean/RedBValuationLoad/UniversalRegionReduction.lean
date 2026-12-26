-- SPDX-License-Identifier: Apache-2.0
module
/-!
# Conditional region bounds for natural-number counts
The capacity and counting inequalities are inputs. A bound on t₄ alone
does not supply either of them.
-/

@[expose] public section
namespace RedBUniversalRegionReductionV2

/-- Retaining the unused capacity e and the number d of unused places in
the count bound gives a version without any positive slack assumption. -/
theorem region_with_slack {t4 vq tge6 sum_v s21 s22 s2ge3 e d : Nat}
    (hsum : 6 * tge6 ≤ sum_v)
    (hcount : s21 + s22 + d ≤ 1 + t4 + tge6)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 + e ≤ vq + 4 * t4 + sum_v)
    (hfail : 4 * (vq + 4 * t4 + sum_v + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + t4 + tge6 + (s21 + s22 + s2ge3))) :
    3 * vq + 3 * sum_v + e + s22 + 2 * d < 13 * tge6 + t4 + 5 ∧
    3 * vq + 5 * tge6 + e + s22 + 2 * d < t4 + 5 := by
  constructor <;> omega

/-- Universal upper bound on `t_{≥6}` and `sum_v` under the two extra slack hypotheses. -/
theorem universal_tge6_sum_bound {t4 vq tge6 sum_v s21 s22 s2ge3 e : Nat}
    (_he : 1 ≤ e) (hsum : 6 * tge6 ≤ sum_v)
    (hinj2 : s21 + s22 + 2 ≤ 1 + t4 + tge6)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 + e ≤ vq + 4 * t4 + sum_v)
    (hfail : 4 * (vq + 4 * t4 + sum_v + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + t4 + tge6 + (s21 + s22 + s2ge3))) :
    3 * vq + 3 * sum_v + e < 13 * tge6 + t4 + 1 ∧
    5 * tge6 + 3 * vq + e < t4 + 1 := by
  obtain ⟨h₁, h₂⟩ := region_with_slack hsum hinj2 hflow hfail
  exact ⟨by omega, by omega⟩

/-- Universal `vq` and `t_{≥6}` bounds up to `t₄ ≤ 50`. -/
theorem universal_vq_bound_le50 {t4 vq tge6 sum_v s21 s22 s2ge3 e : Nat}
    (he : 1 ≤ e) (hvq : vq % 4 = 1) (hsum : 6 * tge6 ≤ sum_v)
    (hinj2 : s21 + s22 + 2 ≤ 1 + t4 + tge6)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 + e ≤ vq + 4 * t4 + sum_v)
    (hfail : 4 * (vq + 4 * t4 + sum_v + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + t4 + tge6 + (s21 + s22 + s2ge3))) :
    3 * vq + 5 * tge6 < t4 ∧
    (t4 ≤ 39 → vq = 1 ∨ vq = 5 ∨ vq = 9) ∧
    (t4 ≤ 50 → (vq = 1 ∨ vq = 5 ∨ vq = 9 ∨ vq = 13) ∧ tge6 ≤ 9) := by
  have ⟨_, hb⟩ := universal_tge6_sum_bound he hsum hinj2 hflow hfail
  refine ⟨by omega, ?_, ?_⟩
  · intro ht; omega
  · intro ht; exact ⟨by omega, by omega⟩

/-- Corollary for `t₄ = 39`: `vq ∈ {1, 5, 9}` and `t_{≥6} ≤ 7`. -/
theorem t4_eq_39_universal_bounds {vq tge6 sum_v s21 s22 s2ge3 e : Nat}
    (he : 1 ≤ e) (hvq : vq % 4 = 1) (hsum : 6 * tge6 ≤ sum_v)
    (hinj2 : s21 + s22 + 2 ≤ 1 + 39 + tge6)
    (hflow : s21 + 2 * s22 + 3 * s2ge3 + e ≤ vq + 4 * 39 + sum_v)
    (hfail : 4 * (vq + 4 * 39 + sum_v + 2 * (s21 + s22 + s2ge3)) + 8 <
             11 * (1 + 39 + tge6 + (s21 + s22 + s2ge3))) :
    (vq = 1 ∨ vq = 5 ∨ vq = 9) ∧ tge6 ≤ 7 ∧
    (vq = 9 → tge6 ≤ 2) ∧
    (vq = 5 → tge6 ≤ 4) ∧
    3 * vq + 3 * sum_v + 1 < 13 * tge6 + 40 := by
  have ⟨hcomb, _⟩ := universal_tge6_sum_bound he hsum hinj2 hflow hfail
  have ⟨hlin, hvq39, _⟩ := universal_vq_bound_le50 he hvq hsum hinj2 hflow hfail
  exact ⟨hvq39 (by omega), by omega, by omega, by omega, by omega⟩

end RedBUniversalRegionReductionV2
