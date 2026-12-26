module
public import QuartileTwoDomination.Q3Closed

@[expose] public section
open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core
namespace WrittenOnTheWall.QuartileTwoDomination.Ceiling

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ceilDeg : ℕ := (sortedDegs G).getD ((Fintype.card V + 3) / 4 - 1) 0

omit [DecidableEq V] in
lemma exactRank (h : 4 ∣ Fintype.card V) : ceilDeg G = quartileDeg G := by
  unfold ceilDeg quartileDeg
  rw [show (Fintype.card V + 3) / 4 = Fintype.card V / 4 by omega]

omit [DecidableEq V] in
lemma rank_count (hn : 2 < Fintype.card V) :
    ((Fintype.card V + 3) / 4) ≤ (Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G)).card := by
  set i := ((Fintype.card V + 3) / 4)
  have hi_pos : 0 < i := by
    omega
  have hlen : (sortedDegs G).length = Fintype.card V := by
    simp [sortedDegs, Multiset.length_sort]
  have hi_le : i ≤ (sortedDegs G).length := by
    rw [hlen]; omega
  have hsort : List.Pairwise (· ≤ ·) (sortedDegs G) :=
    Multiset.pairwise_sort _ (· ≤ ·)

  have hcount_list : i ≤ (sortedDegs G).countP (fun x => decide (x ≤ ceilDeg G)) := by
    have htake_len : ((sortedDegs G).take i).length = i := by
      rw [List.length_take, Nat.min_eq_left hi_le]
    have htake_all : ∀ x ∈ (sortedDegs G).take i, x ≤ ceilDeg G := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [htake_len] at hj
      have hj_lt : j < (sortedDegs G).length := lt_of_lt_of_le hj hi_le
      have hi1_lt : i - 1 < (sortedDegs G).length := by omega
      have hget_take : ((sortedDegs G).take i)[j] = (sortedDegs G)[j] :=
        List.getElem_take
      rw [hget_take]
      have hq_eq : ceilDeg G = (sortedDegs G)[i - 1] := by
        simp only [ceilDeg, i, sortedDegs]; exact List.getD_eq_getElem _ _ hi1_lt
      rw [hq_eq]
      by_cases hjeq : j = i - 1
      · subst hjeq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort j (i - 1) hj_lt hi1_lt (by omega)
    have h1 : i = ((sortedDegs G).take i).countP (fun x => decide (x ≤ ceilDeg G)) := by
      rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (htake_all x hx)), htake_len]
    rw [h1]
    have hsub := List.take_append_drop i (sortedDegs G)
    conv_rhs => rw [← hsub, List.countP_append]
    exact Nat.le_add_right _ _

  have hperm : (sortedDegs G : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) :=
    Multiset.sort_eq _ (· ≤ ·)
  have hcard_eq : (sortedDegs G).countP (fun x => decide (x ≤ ceilDeg G)) =
      (Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G)).card := by
    rw [← Multiset.coe_countP, hperm, Multiset.countP_map]
    simp [Finset.card_def]
  omega

omit [DecidableEq V] in
/-- For `q ≤ 2`, `n ≤ 4 * a`. -/
lemma count_small (hn : 2 < Fintype.card V)
    (hq : ceilDeg G ≤ 2) :
    Fintype.card V ≤ 4 * lowDegCount G := by
  have h1 := rank_count G hn
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G) ⊆
      Finset.univ.filter (fun v : V => G.degree v ≤ 2) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have h2 := Finset.card_le_card hsub
  change ((Fintype.card V + 3) / 4) ≤ _ at h1
  change _ ≤ lowDegCount G at h2
  have hdiv : Fintype.card V ≤ 4 * ((Fintype.card V + 3) / 4) := by omega
  omega

/-- For `q ≥ 3`, `n ≤ 4 * a + 4 * m * (q - 2)`. -/
lemma count_large (hn : 2 < Fintype.card V)
    (_hq : 3 ≤ ceilDeg G) :
    Fintype.card V ≤ 4 * lowDegCount G + 4 * maxDegMult G * (ceilDeg G - 2) := by
  have h1 := rank_count G hn
  have hsplit : (Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G)).card ≤
      lowDegCount G + ∑ k ∈ Finset.Icc 3 (ceilDeg G),
        (Finset.univ.filter (fun v : V => G.degree v = k)).card := by
    have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G) ⊆
        (Finset.univ.filter (fun v : V => G.degree v ≤ 2)) ∪
        (Finset.Icc 3 (ceilDeg G)).biUnion (fun k => Finset.univ.filter (fun v : V => G.degree v = k)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hle2 : G.degree v ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G.degree v,
          Finset.mem_Icc.mpr ⟨by omega, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩)
    calc (Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G)).card
        ≤ ((Finset.univ.filter (fun v : V => G.degree v ≤ 2)) ∪
            (Finset.Icc 3 (ceilDeg G)).biUnion
              (fun k => Finset.univ.filter (fun v : V => G.degree v = k))).card :=
          Finset.card_le_card hsub
      _ ≤ lowDegCount G + ((Finset.Icc 3 (ceilDeg G)).biUnion
            (fun k => Finset.univ.filter (fun v : V => G.degree v = k))).card :=
          Finset.card_union_le _ _
      _ ≤ lowDegCount G + ∑ k ∈ Finset.Icc 3 (ceilDeg G),
            (Finset.univ.filter (fun v : V => G.degree v = k)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_le : ∑ k ∈ Finset.Icc 3 (ceilDeg G),
      (Finset.univ.filter (fun v : V => G.degree v = k)).card ≤
      maxDegMult G * (ceilDeg G - 2) := by
    calc ∑ k ∈ Finset.Icc 3 (ceilDeg G),
          (Finset.univ.filter (fun v : V => G.degree v = k)).card
        ≤ ∑ _k ∈ Finset.Icc 3 (ceilDeg G), maxDegMult G :=
          Finset.sum_le_sum (fun k _ => card_filter_deg_eq_le G k)
      _ = (Finset.Icc 3 (ceilDeg G)).card * maxDegMult G := by simp
      _ = maxDegMult G * (ceilDeg G - 2) := by
          rw [Nat.card_Icc, mul_comm]; congr 1
  have hdiv : Fintype.card V ≤ 4 * ((Fintype.card V + 3) / 4) := by omega
  have htot : (Finset.univ.filter (fun v : V => G.degree v ≤ ceilDeg G)).card ≤ lowDegCount G + maxDegMult G * (ceilDeg G - 2) := by omega
  have hq' : ((Fintype.card V + 3) / 4) ≤ lowDegCount G + maxDegMult G * (ceilDeg G - 2) := le_trans h1 htot
  have := Nat.mul_le_mul_left 4 hq'
  linarith

theorem small (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (hq : ceilDeg G ≤ 2) :
    gamma2 G + 1 ≤ maxDegMult G * (ceilDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hconn hn
  have hmc := two_mul_gamma2_le_card_add_lowDeg G
  have hn4a := count_small G hn hq
  have ha2m := lowDegCount_le_two_mul_maxDegMult G hconn hn
  have hqpos : 1 ≤ ceilDeg G := by
    set i := ((Fintype.card V + 3) / 4)
    have hi1 : i - 1 < (sortedDegs G).length := by
      simp [sortedDegs, Multiset.length_sort]; omega
    have hmem : ceilDeg G ∈ sortedDegs G := by
      change (sortedDegs G).getD (i - 1) 0 ∈ sortedDegs G
      rw [List.getD_eq_getElem _ _ hi1]
      exact List.getElem_mem hi1
    have hmem' : ceilDeg G ∈ (sortedDegs G : Multiset ℕ) := hmem
    rw [show (sortedDegs G : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) from Multiset.sort_eq _ _] at hmem'
    obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem'
    rw [← hv]
    exact degree_pos_of_connected G hconn hn v

  by_cases hq1 : ceilDeg G = 1
  · have hcount1 : ((Fintype.card V + 3) / 4) ≤ maxDegMult G := by
      have hle := rank_count G hn
      rw [hq1] at hle
      have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ 1) ⊆
          Finset.univ.filter (fun v : V => G.degree v = 1) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have := degree_pos_of_connected G hconn hn v
        omega
      exact le_trans hle (le_trans (Finset.card_le_card hsub) (card_filter_deg_eq_le G 1))
    have hn4m : Fintype.card V ≤ 4 * maxDegMult G := by omega
    have ha_pos : 1 ≤ lowDegCount G := by omega

    nlinarith
  · have hq2 : ceilDeg G = 2 := by omega
    rw [hq2]
    nlinarith

theorem three_except (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (hq : ceilDeg G = 3)
    (hnb : ¬ (maxDegMult G = 2 ∧ lowDegCount G = 4 ∧ Fintype.card V = 24)) :
    gamma2 G + 1 ≤ maxDegMult G * (ceilDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hconn hn
  have hmc := two_mul_gamma2_le_card_add_lowDeg G
  have hn_le := count_large G hn (by omega)
  have ha2m := lowDegCount_le_two_mul_maxDegMult G hconn hn
  rw [hq] at hn_le ⊢

  by_cases hm2 : maxDegMult G = 2
  · by_cases ha4 : lowDegCount G = 4
    · have hn24 : Fintype.card V ≠ 24 := fun h => hnb ⟨hm2, ha4, h⟩
      rw [hm2, ha4] at hn_le ⊢; omega
    · rw [hm2] at hn_le ha2m ⊢; omega
  · have hm3 : 3 ≤ maxDegMult G := by omega
    nlinarith

theorem low (hc : G.Connected) (hn : 2 < Fintype.card V) (hq : ceilDeg G ≤ 3) :
    gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G) := by
  by_cases h : ceilDeg G ≤ 2
  · exact small G hc hn h
  have h3 : ceilDeg G = 3 := by omega
  by_cases b : maxDegMult G = 2 ∧ lowDegCount G = 4 ∧ Fintype.card V = 24
  · have hb := Q3Closed.q3_boundary_gamma2_le_13 G b.2.2 b.1 b.2.1
    rw [b.1, b.2.1, h3]
    omega
  exact three_except G hc hn h3 b

end WrittenOnTheWall.QuartileTwoDomination.Ceiling
