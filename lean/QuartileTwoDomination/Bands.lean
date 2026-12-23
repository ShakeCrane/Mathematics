module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Reciprocal

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.Bands

section A2SharpFiniteBands

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem a2_q4_to_q17_mult_caps (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 2)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    (quartileDeg G = 4 → maxDegMult G ≤ 3) ∧
    (quartileDeg G = 5 → maxDegMult G ≤ 4) ∧
    (quartileDeg G = 6 → maxDegMult G ≤ 6) ∧
    (quartileDeg G = 7 → maxDegMult G ≤ 15) ∧
    (quartileDeg G = 8 → maxDegMult G ≤ 17) ∧
    (quartileDeg G = 9 → maxDegMult G ≤ 17) ∧
    (quartileDeg G = 10 → maxDegMult G ≤ 17) ∧
    (quartileDeg G = 11 → maxDegMult G ≤ 17) ∧
    (quartileDeg G = 12 → maxDegMult G ≤ 8) ∧
    (quartileDeg G = 13 → maxDegMult G ≤ 5) ∧
    (quartileDeg G = 14 → maxDegMult G ≤ 4) ∧
    (quartileDeg G = 15 → maxDegMult G ≤ 3) ∧
    (quartileDeg G = 16 → maxDegMult G ≤ 2) ∧
    (quartileDeg G = 17 → maxDegMult G ≤ 2) := by
  have hp2 := Reciprocal.universal_p1k_gamma2_bound G 2 (by norm_num)
  have hp3 := Reciprocal.universal_p1k_gamma2_bound G 3 (by norm_num)
  have hp4 := Reciprocal.universal_p1k_gamma2_bound G 4 (by norm_num)
  have hp5 := Reciprocal.universal_p1k_gamma2_bound G 5 (by norm_num)
  rw [ha] at hp2 hp3 hp4 hp5 hfail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hq
     have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
     rw [ha, hq] at hub; rw [hq] at hfail; nlinarith)

theorem a2_q4_to_q17_sharp_lower_bounds (ha : lowDegCount G = 2)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    (quartileDeg G = 4 → 106 * maxDegMult G ≤ 9 * Fintype.card V + 36) ∧
    (quartileDeg G = 5 → 133 * maxDegMult G ≤ 9 * Fintype.card V + 36) ∧
    (quartileDeg G = 6 → 160 * maxDegMult G ≤ 9 * Fintype.card V + 36) ∧
    (quartileDeg G = 7 → 333 * maxDegMult G ≤ 16 * Fintype.card V + 96) ∧
    (quartileDeg G = 8 → 397 * maxDegMult G ≤ 16 * Fintype.card V + 96) ∧
    (quartileDeg G = 9 → 461 * maxDegMult G ≤ 16 * Fintype.card V + 96) ∧
    (quartileDeg G = 10 → 525 * maxDegMult G ≤ 16 * Fintype.card V + 96) ∧
    (quartileDeg G = 11 → 921 * maxDegMult G ≤ 25 * Fintype.card V + 200) ∧
    (quartileDeg G = 12 → 1046 * maxDegMult G ≤ 25 * Fintype.card V + 200) ∧
    (quartileDeg G = 13 → 1171 * maxDegMult G ≤ 25 * Fintype.card V + 200) ∧
    (quartileDeg G = 14 → 1296 * maxDegMult G ≤ 25 * Fintype.card V + 200) ∧
    (quartileDeg G = 15 → 2047 * maxDegMult G ≤ 36 * Fintype.card V + 360) ∧
    (quartileDeg G = 16 → 2263 * maxDegMult G ≤ 36 * Fintype.card V + 360) ∧
    (quartileDeg G = 17 → 2479 * maxDegMult G ≤ 36 * Fintype.card V + 360) := by
  have hp3 := Reciprocal.universal_p1k_gamma2_bound G 3 (by norm_num)
  have hp4 := Reciprocal.universal_p1k_gamma2_bound G 4 (by norm_num)
  have hp5 := Reciprocal.universal_p1k_gamma2_bound G 5 (by norm_num)
  have hp6 := Reciprocal.universal_p1k_gamma2_bound G 6 (by norm_num)
  rw [ha] at hp3 hp4 hp5 hp6 hfail
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hq; rw [hq] at hfail; nlinarith)

theorem q16_a2_exact_two_orders (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 16)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G = 2 ∧ (Fintype.card V = 116 ∨ Fintype.card V = 120) := by
  have hm2 := two_le_maxDegMult G hconn hn
  have hcap := (a2_q4_to_q17_mult_caps G hn h4 ha hfail).2.2.2.2.2.2.2.2.2.2.2.2.1 hq
  have hm_eq : maxDegMult G = 2 := by omega
  have hlb := (a2_q4_to_q17_sharp_lower_bounds G ha hfail).2.2.2.2.2.2.2.2.2.2.2.2.1 hq
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha, hq, hm_eq] at hub
  rw [hm_eq] at hlb
  obtain ⟨t, ht⟩ := h4
  refine ⟨hm_eq, by omega⟩

theorem q17_a2_exact_unique_order (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 17)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G = 2 ∧ Fintype.card V = 128 := by
  have hm2 := two_le_maxDegMult G hconn hn
  have hcap := (a2_q4_to_q17_mult_caps G hn h4 ha hfail).2.2.2.2.2.2.2.2.2.2.2.2.2 hq
  have hm_eq : maxDegMult G = 2 := by omega
  have hlb := (a2_q4_to_q17_sharp_lower_bounds G ha hfail).2.2.2.2.2.2.2.2.2.2.2.2.2 hq
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha, hq, hm_eq] at hub
  rw [hm_eq] at hlb
  refine ⟨hm_eq, by omega⟩

/-- Unified `a = 2` summary: every failing connected graph on `n > 2` with `a = 2, q ≥ 4`
    has `q ≤ 17`, `m ≤ 17`, and `n ≤ 4 * m * (q - 2) + 8`. -/
theorem a2_failure_finite_summary (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq4 : 4 ≤ quartileDeg G)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    quartileDeg G ≤ 17 ∧ maxDegMult G ≤ 17 ∧
    Fintype.card V ≤ 4 * maxDegMult G * (quartileDeg G - 2) + 8 := by
  have hq17 : quartileDeg G ≤ 17 := by
    by_contra hgt
    push Not at hgt
    exact hfail (Reciprocal.q_ge_18_a1_a2_closed G hconn hn h4 hgt (Or.inr ha))
  have hm17 := Reciprocal.a2_universal_mult_le_seventeen G hn h4 ha hq4 hfail
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha] at hub
  exact ⟨hq17, hm17, by omega⟩

end A2SharpFiniteBands

end WrittenOnTheWall.QuartileTwoDomination.Bands
