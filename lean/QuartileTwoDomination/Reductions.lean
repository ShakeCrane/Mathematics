module
public import QuartileTwoDomination.TwoLeaves

@[expose] public section

open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core
namespace WrittenOnTheWall.QuartileTwoDomination.Reductions
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With any low-degree vertex the threshold drops from 19 to 18. -/
theorem large_quartile (hc : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (hq : 18 ≤ quartileDeg G) (ha : 1 ≤ lowDegCount G) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hc hn
  have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by norm_num)
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  zify [show 2 ≤ quartileDeg G by omega] at hp hub ⊢
  nlinarith [mul_nonneg (sub_nonneg.mpr (show (2 : ℤ) ≤ maxDegMult G by exact_mod_cast hm))
    (sub_nonneg.mpr (show (1 : ℤ) ≤ lowDegCount G by exact_mod_cast ha))]

theorem order_cap (hc : G.Connected) (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 2)
    (hf : ¬ gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G)) :
    4 ≤ quartileDeg G ∧ quartileDeg G ≤ 17 ∧ maxDegMult G ≤ 17 ∧ Fintype.card V ≤ 620 := by
  have hq : 4 ≤ quartileDeg G := by
    by_contra! h
    by_cases ht : quartileDeg G ≤ 2
    · exact hf (theorem_q_le_two G hc hn h4 ht)
    · exact hf (theorem_q_eq_three_of_ne_boundary G hc hn h4 (by omega) (by omega))
  obtain ⟨hu,hm,hb⟩ := Bands.a2_failure_finite_summary G hc hn h4 ha hq hf
  refine ⟨hq,hu,hm,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,h12,h13,h14,h15,h16,h17⟩ :=
    Bands.a2_q4_to_q17_mult_caps G hn h4 ha hf
  by_cases h : quartileDeg G ≤ 11
  · exact hb.trans (by
      have hw := Nat.mul_le_mul (show 4 * maxDegMult G ≤ 4*17 by omega)
        (show quartileDeg G - 2 ≤ 9 by omega)
      omega)
  · have hm' : maxDegMult G ≤ 8 := by omega
    exact hb.trans (by
      have hw := Nat.mul_le_mul (show 4 * maxDegMult G ≤ 4*8 by omega)
        (show quartileDeg G - 2 ≤ 15 by omega)
      omega)

end WrittenOnTheWall.QuartileTwoDomination.Reductions
