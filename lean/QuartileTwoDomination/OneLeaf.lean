module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.ForcedVertex
public import QuartileTwoDomination.Rational

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.OneLeaf

section LeafForcedPRS

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact `p = r/s` inclusion probability for ANY neighbor `w` of forced vertex `u`:
    `P(w ∈ bernRepairLeaf G u S) = r / s + ((s - r) / s) ^ (G.degree w)`. -/
theorem vertex_weightRS_leaf_neighbor_div_eq (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    {u w : V} (hadj : G.Adj u w) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ ForcedVertex.bernRepairLeaf G u S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V =
      (r : ℚ) / (s : ℚ) + (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ G.degree w := by
  have hne : u ≠ w := G.ne_of_adj hadj
  have hu_mem : u ∈ G.neighborFinset w := by
    rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
  let A : Finset V := G.neighborFinset w \ {u}
  have hA_card : A.card = G.degree w - 1 := by
    simp only [A, card_sdiff_of_subset (singleton_subset_iff.mpr hu_mem),
      SimpleGraph.card_neighborFinset_eq_degree, card_singleton]
  have hdw_pos : 1 ≤ G.degree w := by
    have := card_pos.mpr ⟨u, hu_mem⟩
    rwa [SimpleGraph.card_neighborFinset_eq_degree] at this
  have hw_not_A : w ∉ A := by
    intro h
    exact G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (mem_sdiff.mp h).1)
  have hset_eq : (univ : Finset V).powerset.filter (fun S => w ∈ ForcedVertex.bernRepairLeaf G u S) =
      (univ : Finset V).powerset.filter (fun S => w ∈ S) ∪
        (univ : Finset V).powerset.filter (fun S => Disjoint S (insert w A)) := by
    ext S
    simp only [mem_union, mem_filter, mem_powerset, subset_univ, true_and,
      ForcedVertex.bernRepairLeaf, mem_insert, mem_univ]
    constructor
    · intro h
      rcases h with rfl | hS | hcard
      · exact (hne rfl).elim
      · exact Or.inl hS
      · by_cases hwS : w ∈ S
        · exact Or.inl hwS
        · right
          rw [Finset.disjoint_left]
          intro x hx hxA
          rcases mem_insert.mp hxA with rfl | hx_diff
          · exact hwS hx
          · have hx_nb : x ∈ G.neighborFinset w := (mem_sdiff.mp hx_diff).1
            have hx_ne : x ≠ u := by simpa using (mem_sdiff.mp hx_diff).2
            have hsub : ({u, x} : Finset V) ⊆ G.neighborFinset w ∩ insert u S := by
              intro y hy
              rcases mem_insert.mp hy with hyu | hy'
              · rw [hyu]; exact mem_inter.mpr ⟨hu_mem, mem_insert_self u S⟩
              · have hyx : y = x := by simpa using hy'
                rw [hyx]
                exact mem_inter.mpr ⟨hx_nb, mem_insert_of_mem hx⟩
            have hc2 : 2 ≤ (G.neighborFinset w ∩ insert u S).card := by
              calc 2 = ({u, x} : Finset V).card := (card_pair hx_ne.symm).symm
                _ ≤ (G.neighborFinset w ∩ insert u S).card := card_le_card hsub
            omega
    · intro h
      rcases h with hwS | hdisj
      · exact Or.inr (Or.inl hwS)
      · right; right
        have hsub : G.neighborFinset w ∩ insert u S ⊆ {u} := by
          intro x hx
          have hx_nb := (mem_inter.mp hx).1
          rcases mem_insert.mp (mem_inter.mp hx).2 with hxu | hxS
          · rw [hxu]; exact mem_singleton_self u
          · by_cases hxu : x = u
            · exact mem_singleton.mpr hxu
            · exfalso
              have hxA : x ∈ insert w A :=
                mem_insert_of_mem (mem_sdiff.mpr ⟨hx_nb, by simpa using hxu⟩)
              exact Finset.disjoint_left.mp hdisj hxS hxA
        have hle1 : (G.neighborFinset w ∩ insert u S).card ≤ 1 := by
          calc (G.neighborFinset w ∩ insert u S).card ≤ ({u} : Finset V).card := card_le_card hsub
            _ = 1 := card_singleton u
        omega
  have hdisj_sets : Disjoint
      ((univ : Finset V).powerset.filter (fun S => w ∈ S))
      ((univ : Finset V).powerset.filter (fun S => Disjoint S (insert w A))) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    have hwS : w ∈ S := (mem_filter.mp h1).2
    have hdisj : Disjoint S (insert w A) := (mem_filter.mp h2).2
    exact Finset.disjoint_left.mp hdisj hwS (mem_insert_self w A)
  rw [hset_eq, sum_union hdisj_sets,
    Rational.sum_wRS_mem r s (by omega) w,
    Rational.sum_wRS_disjoint r s (by omega) (insert w A)]
  have hcard_ins : (insert w A).card = G.degree w := by
    rw [card_insert_of_notMem hw_not_A, hA_card]; omega
  rw [hcard_ins]
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  have hdw_le_n : G.degree w ≤ Fintype.card V := by
    have := G.degree_lt_card_verts w; omega
  push_cast
  have hsub_cast : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := Nat.cast_sub (le_of_lt hlt)
  rw [hsub_cast, add_div]
  congr 1
  · have hpow : (s : ℚ) ^ Fintype.card V = (s : ℚ) ^ (Fintype.card V - 1) * (s : ℚ) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp [hs0]
  · have hpow : (s : ℚ) ^ Fintype.card V = (s : ℚ) ^ (Fintype.card V - G.degree w) * (s : ℚ) ^ G.degree w := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, div_pow]
    field_simp [hs0]

/-- For every `S`, `bernRepairLeaf G u S ⊆ bernRepair G S` whenever `v ≠ u`. -/
private lemma mem_bernRepair_of_mem_bernRepairLeaf_ne {u v : V} (hne : v ≠ u) {S : Finset V}
    (hv : v ∈ ForcedVertex.bernRepairLeaf G u S) : v ∈ bernRepair G S := by
  simp only [ForcedVertex.bernRepairLeaf, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hv
  simp only [bernRepair, mem_union, mem_filter, mem_univ, true_and]
  rcases hv with rfl | hS | hcard
  · exact (hne rfl).elim
  · exact Or.inl hS
  · by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · right
      refine ⟨hvS, ?_⟩
      have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v ∩ insert u S := fun x hx =>
        mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2,
          mem_insert_of_mem (mem_filter.mp hx).1⟩
      have hle := card_le_card hsub
      omega

/-- Global strict `p = r/s` bound with a single leaf `u` (`G.degree u ≤ 1`) forced into `S`
    and neighbor `w` (`2 ≤ G.degree w`). -/
theorem universal_prs_gamma2_lt_with_leaf (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    (hm_pos : 1 ≤ maxDegMult G) (hex3 : ∃ v : V, 3 ≤ G.degree v)
    {u w : V} (hleaf : G.degree u ≤ 1) (hadj : G.Adj u w) (hw_ge2 : 2 ≤ G.degree w) :
    (gamma2 G : ℚ) <
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
        Rational.teleTRS r s 3 * (maxDegMult G : ℚ) +
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (((univ : Finset V).filter (fun v => G.degree v ≤ 1)).card : ℚ) +
        Rational.bernTailRS r s 2 * (((univ : Finset V).filter (fun v => G.degree v = 2)).card : ℚ) -
        ((r : ℚ) * ((G.degree w : ℚ) - 1) / (s : ℚ)) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ G.degree w := by
  have hs_pos : 0 < s := by omega
  have hpos : (0 : ℚ) < (s : ℚ) ^ Fintype.card V := by positivity
  let wtL : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ ForcedVertex.bernRepairLeaf G u S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V
  let wtS : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V
  have hgamma_le : (gamma2 G : ℚ) ≤ ∑ v : V, wtL v := by
    simp only [wtL]
    rw [← sum_div, le_div_iff₀ hpos]
    have hnat : gamma2 G * s ^ Fintype.card V ≤
        ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ ForcedVertex.bernRepairLeaf G u S),
          Rational.wRS r s univ S := by
      have htot := Rational.sum_wRS_powerset r s (by omega) (univ : Finset V)
      rw [card_univ] at htot
      have hswap :
          ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ ForcedVertex.bernRepairLeaf G u S),
              Rational.wRS r s univ S =
            ∑ S ∈ (univ : Finset V).powerset, (ForcedVertex.bernRepairLeaf G u S).card * Rational.wRS r s univ S := by
        calc ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ ForcedVertex.bernRepairLeaf G u S),
                Rational.wRS r s univ S
            = ∑ v : V, ∑ S ∈ (univ : Finset V).powerset,
                (if v ∈ ForcedVertex.bernRepairLeaf G u S then Rational.wRS r s univ S else 0) := by
              apply sum_congr rfl; intro v _; rw [sum_filter]
          _ = ∑ S ∈ (univ : Finset V).powerset,
                ∑ v : V, (if v ∈ ForcedVertex.bernRepairLeaf G u S then Rational.wRS r s univ S else 0) := sum_comm
          _ = ∑ S ∈ (univ : Finset V).powerset, (ForcedVertex.bernRepairLeaf G u S).card * Rational.wRS r s univ S := by
              apply sum_congr rfl; intro S _
              rw [← sum_filter]
              have hfe : (univ : Finset V).filter (fun v => v ∈ ForcedVertex.bernRepairLeaf G u S) =
                  ForcedVertex.bernRepairLeaf G u S := by ext v; simp
              rw [hfe, sum_const, smul_eq_mul]
      rw [hswap]
      calc gamma2 G * s ^ Fintype.card V
          = gamma2 G * ∑ S ∈ (univ : Finset V).powerset, Rational.wRS r s univ S := by rw [htot]
        _ = ∑ S ∈ (univ : Finset V).powerset, gamma2 G * Rational.wRS r s univ S := by rw [mul_sum]
        _ ≤ ∑ S ∈ (univ : Finset V).powerset, (ForcedVertex.bernRepairLeaf G u S).card * Rational.wRS r s univ S := by
            apply sum_le_sum; intro S _
            exact Nat.mul_le_mul_right _ (gamma2_le_card G (ForcedVertex.bernRepairLeaf_isTwoDom G u S))
    exact_mod_cast hnat
  have hwtL_le : ∀ v : V, wtL v ≤ wtS v + (if v = w then
      -(((r : ℚ) * ((G.degree w : ℚ) - 1) / (s : ℚ)) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ G.degree w) else 0) := by
    intro v
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      have hL := vertex_weightRS_leaf_neighbor_div_eq G r s hr hlt hadj
      have hS := Rational.vertex_weightRS_div_eq G r s hr hlt v
      change wtL v = _ at hL
      change wtS v = _ at hS
      rw [hL, hS]
      unfold Rational.bernTailRS
      have hs0 : (s : ℚ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp [hs0]; ring
    · simp only [hvw, ite_false, add_zero]
      by_cases hvu : v = u
      · subst hvu
        have hL_le : wtL v ≤ 1 := by
          simp only [wtL]
          rw [div_le_one hpos]
          have hsub : (univ : Finset V).powerset.filter (fun S => v ∈ ForcedVertex.bernRepairLeaf G v S) ⊆
              (univ : Finset V).powerset := filter_subset _ _
          have hsum := Finset.sum_le_sum_of_subset hsub (f := fun S => Rational.wRS r s univ S)
          rw [Rational.sum_wRS_powerset r s (by omega) univ, card_univ] at hsum
          exact_mod_cast hsum
        have hS_eq : wtS v = 1 := by
          have hsub : (univ : Finset V).powerset ⊆
              (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S) := by
            intro S hS
            refine mem_filter.mpr ⟨hS, ?_⟩
            by_contra hnot
            have h2 := bernRepair_isTwoDom G S v hnot
            have hsubN : (bernRepair G S).filter (G.Adj v) ⊆ G.neighborFinset v := fun x hx =>
              (G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2
            have hle := card_le_card hsubN
            rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
            omega
          simp only [wtS]
          rw [Finset.Subset.antisymm (filter_subset _ _) hsub,
            Rational.sum_wRS_powerset r s (by omega) univ, card_univ]
          push_cast
          exact div_self (ne_of_gt hpos)
        linarith
      · simp only [wtL, wtS]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (Finset.sum_le_sum_of_subset
          (fun S hS => mem_filter.mpr ⟨(mem_filter.mp hS).1,
            mem_bernRepair_of_mem_bernRepairLeaf_ne G hvu (mem_filter.mp hS).2⟩))
  have hsum_L_le : ∑ v : V, wtL v ≤ ∑ v : V, wtS v -
      ((r : ℚ) * ((G.degree w : ℚ) - 1) / (s : ℚ)) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ G.degree w := by
    have := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hwtL_le v)
    rw [sum_add_distrib, sum_ite_eq' univ w] at this
    simpa [sub_eq_add_neg] using this
  have hsum_S_lt : ∑ v : V, wtS v <
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
        Rational.teleTRS r s 3 * (maxDegMult G : ℚ) +
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (((univ : Finset V).filter (fun v => G.degree v ≤ 1)).card : ℚ) +
        Rational.bernTailRS r s 2 * (((univ : Finset V).filter (fun v => G.degree v = 2)).card : ℚ) := by
    have hsplit : ∑ v : V, wtS v =
        (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
          ∑ v : V, Rational.bernTailRS r s (G.degree v) := by
      have heq : ∀ v : V, wtS v = (r : ℚ) / (s : ℚ) + Rational.bernTailRS r s (G.degree v) :=
        fun v => Rational.vertex_weightRS_div_eq G r s hr hlt v
      calc ∑ v : V, wtS v
          = ∑ v : V, ((r : ℚ) / (s : ℚ) + Rational.bernTailRS r s (G.degree v)) :=
            sum_congr rfl (fun v _ => heq v)
        _ = (∑ _v : V, (r : ℚ) / (s : ℚ)) + ∑ v : V, Rational.bernTailRS r s (G.degree v) :=
            sum_add_distrib
        _ = (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
              ∑ v : V, Rational.bernTailRS r s (G.degree v) := by
            rw [sum_const, card_univ, nsmul_eq_mul]
    rw [hsplit]
    let L1 := (univ : Finset V).filter (fun v => G.degree v ≤ 1)
    let L2 := (univ : Finset V).filter (fun v => G.degree v = 2)
    let H := (univ : Finset V).filter (fun v => 3 ≤ G.degree v)
    have hpart : (univ : Finset V) = (L1 ∪ L2) ∪ H := by
      ext v; simp only [L1, L2, H, mem_union, mem_filter, mem_univ, true_and, true_iff]; omega
    have hd12 : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hd12H : Disjoint (L1 ∪ L2) H := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [L1, L2, H, mem_union, mem_filter, mem_univ, true_and] at h1 h2; omega
    have hsum_part : ∑ v : V, Rational.bernTailRS r s (G.degree v) =
        ∑ v ∈ L1, Rational.bernTailRS r s (G.degree v) +
        ∑ v ∈ L2, Rational.bernTailRS r s (G.degree v) +
        ∑ v ∈ H, Rational.bernTailRS r s (G.degree v) := by
      conv_lhs => rw [hpart]
      rw [sum_union hd12H, sum_union hd12]
    have hL1_le : ∑ v ∈ L1, Rational.bernTailRS r s (G.degree v) ≤
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (L1.card : ℚ) := by
      calc ∑ v ∈ L1, Rational.bernTailRS r s (G.degree v)
          ≤ ∑ _v ∈ L1, (((s : ℚ) - (r : ℚ)) / (s : ℚ)) := by
            apply sum_le_sum; intro v hv
            have hd := (mem_filter.mp hv).2
            interval_cases (G.degree v)
            · unfold Rational.bernTailRS; simp
            · unfold Rational.bernTailRS; push_cast; rw [pow_one]
              have h1 : (((s : ℚ) - (r : ℚ)) + (r : ℚ) * 1) / (s : ℚ) = 1 := by field_simp; ring
              rw [h1, one_mul]
        _ = (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (L1.card : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have hL2_eq : ∑ v ∈ L2, Rational.bernTailRS r s (G.degree v) =
        Rational.bernTailRS r s 2 * (L2.card : ℚ) := by
      calc ∑ v ∈ L2, Rational.bernTailRS r s (G.degree v)
          = ∑ _v ∈ L2, Rational.bernTailRS r s 2 :=
            sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2])
        _ = Rational.bernTailRS r s 2 * (L2.card : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
    have hH_lt : ∑ v ∈ H, Rational.bernTailRS r s (G.degree v) <
        Rational.teleTRS r s 3 * (maxDegMult G : ℚ) := by
      have hgrp : ∑ v ∈ H, Rational.bernTailRS r s (G.degree v) =
          ∑ d ∈ Finset.Ico 3 (Fintype.card V),
            ((H.filter (fun v => G.degree v = d)).card : ℚ) * Rational.bernTailRS r s d := by
        rw [← sum_fiberwise_of_maps_to (s := H) (t := Finset.Ico 3 (Fintype.card V)) (g := fun v => G.degree v)
          (fun v hv => mem_Ico.mpr ⟨(mem_filter.mp hv).2, G.degree_lt_card_verts v⟩)]
        apply sum_congr rfl; intro d _
        rw [sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2]), sum_const, nsmul_eq_mul]
      rw [hgrp]
      have hle_m : ∑ d ∈ Finset.Ico 3 (Fintype.card V),
            ((H.filter (fun v => G.degree v = d)).card : ℚ) * Rational.bernTailRS r s d ≤
          (maxDegMult G : ℚ) * ∑ d ∈ Finset.Ico 3 (Fintype.card V), Rational.bernTailRS r s d := by
        rw [mul_sum]
        apply sum_le_sum; intro d _
        have hbt_nn : 0 ≤ Rational.bernTailRS r s d := by
          unfold Rational.bernTailRS
          apply mul_nonneg
          · apply div_nonneg
            · have : (r : ℚ) ≤ s := by exact_mod_cast (le_of_lt hlt)
              have : (0 : ℚ) ≤ r := by positivity
              have : (0 : ℚ) ≤ d := by positivity
              nlinarith
            · positivity
          · apply pow_nonneg
            apply div_nonneg
            · linarith [show (r : ℚ) ≤ s by exact_mod_cast (le_of_lt hlt)]
            · positivity
        have hcard_le : ((H.filter (fun v => G.degree v = d)).card : ℚ) ≤ (maxDegMult G : ℚ) := by
          exact_mod_cast (show (H.filter (fun v => G.degree v = d)).card ≤ maxDegMult G by
            have hsub : H.filter (fun v => G.degree v = d) ⊆
                (univ : Finset V).filter (fun v => G.degree v = d) := by
              intro v hv; exact mem_filter.mpr ⟨mem_univ v, (mem_filter.mp hv).2⟩
            exact le_trans (card_le_card hsub) (card_filter_deg_eq_le G d))
        exact mul_le_mul_of_nonneg_right hcard_le hbt_nn
      have hne_ico : 3 ≤ Fintype.card V := by
        obtain ⟨v₀, hv₀⟩ := hex3
        have := G.degree_lt_card_verts v₀; omega
      have hico := Rational.sum_bernTailRS_Ico_lt r s (Fintype.card V) hr hlt hne_ico
      have hmul_lt : (maxDegMult G : ℚ) * ∑ d ∈ Finset.Ico 3 (Fintype.card V), Rational.bernTailRS r s d <
          Rational.teleTRS r s 3 * (maxDegMult G : ℚ) := by
        have hm_q : (0 : ℚ) < (maxDegMult G : ℚ) := by exact_mod_cast (show 0 < maxDegMult G by omega)
        calc (maxDegMult G : ℚ) * ∑ d ∈ Finset.Ico 3 (Fintype.card V), Rational.bernTailRS r s d
            < (maxDegMult G : ℚ) * Rational.teleTRS r s 3 := mul_lt_mul_of_pos_left hico hm_q
          _ = Rational.teleTRS r s 3 * (maxDegMult G : ℚ) := mul_comm _ _
      linarith
    linarith
  linarith

/-- Unimodality of `sav(d) = (d - 1) * (19/23)^d` on `[2, 35]`:
    for every `d ∈ [2, 35]`, `sav(35) ≤ sav(d)`. -/
private lemma sav_4_23_ge_at_35 (d : ℕ) (h2 : 2 ≤ d) (h35 : d ≤ 35) :
    (34 : ℚ) * ((19 : ℚ) / 23) ^ 35 ≤ ((d : ℚ) - 1) * ((19 : ℚ) / 23) ^ d := by
  have hstep_up : ∀ k : ℕ, 2 ≤ k → k ≤ 5 →
      ((k : ℚ) - 1) * ((19 : ℚ) / 23) ^ k ≤ ((k + 1 : ℚ) - 1) * ((19 : ℚ) / 23) ^ (k + 1) := by
    intro k hk2 hk5
    have hpow_pos : (0 : ℚ) < ((19 : ℚ) / 23) ^ k := by positivity
    rw [pow_succ]
    have hq : (k : ℚ) - 1 ≤ (k : ℚ) * ((19 : ℚ) / 23) := by
      have : (k : ℚ) ≤ 5 := by exact_mod_cast hk5
      linarith
    calc ((k : ℚ) - 1) * ((19 : ℚ) / 23) ^ k
        ≤ ((k : ℚ) * ((19 : ℚ) / 23)) * ((19 : ℚ) / 23) ^ k :=
          mul_le_mul_of_nonneg_right hq (le_of_lt hpow_pos)
      _ = ((k + 1 : ℚ) - 1) * (((19 : ℚ) / 23) ^ k * ((19 : ℚ) / 23)) := by ring
  have hstep_down : ∀ k : ℕ, 6 ≤ k →
      ((k + 1 : ℚ) - 1) * ((19 : ℚ) / 23) ^ (k + 1) ≤ ((k : ℚ) - 1) * ((19 : ℚ) / 23) ^ k := by
    intro k hk6
    have hpow_pos : (0 : ℚ) < ((19 : ℚ) / 23) ^ k := by positivity
    rw [pow_succ]
    have hq : (k : ℚ) * ((19 : ℚ) / 23) ≤ (k : ℚ) - 1 := by
      have : (6 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk6
      linarith
    calc ((k + 1 : ℚ) - 1) * (((19 : ℚ) / 23) ^ k * ((19 : ℚ) / 23))
        = ((k : ℚ) * ((19 : ℚ) / 23)) * ((19 : ℚ) / 23) ^ k := by ring
      _ ≤ ((k : ℚ) - 1) * ((19 : ℚ) / 23) ^ k :=
          mul_le_mul_of_nonneg_right hq (le_of_lt hpow_pos)
  by_cases hd6 : d ≤ 6
  · interval_cases d <;> norm_num
  · have hanti : ∀ k : ℕ, 6 ≤ k → k ≤ 35 →
        (34 : ℚ) * ((19 : ℚ) / 23) ^ 35 ≤ ((k : ℚ) - 1) * ((19 : ℚ) / 23) ^ k := by
      intro k hk6 hk35
      induction' hgap : 35 - k with t ih generalizing k
      · have hk_eq : k = 35 := by omega
        subst hk_eq; norm_num
      · have hk1 : k + 1 ≤ 35 := by omega
        have hih := ih (k + 1) (by omega) hk1 (by omega)
        have hdn := hstep_down k hk6
        exact le_trans hih (by push_cast at hdn ⊢; exact hdn)
    exact hanti d (by omega) h35

/-- In a connected graph of order `> 2`, the neighbor of a leaf has degree `≥ 2`. -/
private lemma adj_of_leaf_deg_ge_two (hconn : G.Connected) (hn : 2 < Fintype.card V)
    {u w : V} (hleaf : G.degree u ≤ 1) (hadj : G.Adj u w) : 2 ≤ G.degree w := by
  by_contra hlt2
  push Not at hlt2
  have hu1 : G.degree u = 1 := by
    have hpos : 0 < G.degree u := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨w, by rwa [SimpleGraph.mem_neighborFinset]⟩
    omega
  have hw1 : G.degree w = 1 := by
    have hpos : 0 < G.degree w := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact card_pos.mpr ⟨u, by rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm⟩
    omega
  have hwalk_closed : ∀ {a b : V}, G.Walk a b → a ∈ ({u, w} : Finset V) → b ∈ ({u, w} : Finset V) := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih =>
      apply ih
      rcases mem_insert.mp ha with hxu | hx
      · have hyeq : y = w := by
          have hy_mem : y ∈ G.neighborFinset u := by rw [SimpleGraph.mem_neighborFinset, ← hxu]; exact hxy
          have hw_mem : w ∈ G.neighborFinset u := by rwa [SimpleGraph.mem_neighborFinset]
          have hc : (G.neighborFinset u).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hu1
          exact Finset.card_le_one.mp (le_of_eq hc) y hy_mem w hw_mem
        rw [hyeq]; simp
      · have hxw : x = w := by simpa using hx
        have hyeq : y = u := by
          have hy_mem : y ∈ G.neighborFinset w := by rw [SimpleGraph.mem_neighborFinset, ← hxw]; exact hxy
          have hu_mem : u ∈ G.neighborFinset w := by
            rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
          have hc : (G.neighborFinset w).card = 1 := by
            rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hw1
          exact Finset.card_le_one.mp (le_of_eq hc) y hy_mem u hu_mem
        rw [hyeq]; simp
  have hsub : (univ : Finset V) ⊆ ({u, w} : Finset V) := by
    intro z _
    obtain ⟨p⟩ := hconn u z
    exact hwalk_closed p (by simp)
  have hle2 := card_le_card hsub
  rw [card_univ] at hle2
  have h2' : ({u, w} : Finset V).card ≤ 2 := card_le_two
  omega

theorem q17_a2_leaf_neighbor_deg_ge_36 (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 17)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G)))
    {u w : V} (hleaf : G.degree u ≤ 1) (hadj : G.Adj u w) :
    36 ≤ G.degree w := by
  have ⟨hm, hn128, hL1, hL2⟩ :=
    Rational.q17_a2_two_leaves_forced G hconn hn h4 ha hq hfail
  have hw_ge2 : 2 ≤ G.degree w := adj_of_leaf_deg_ge_two G hconn hn hleaf hadj
  have hex3 : ∃ v : V, 3 ≤ G.degree v := by
    by_contra hno; push Not at hno
    have hsub : (univ : Finset V) ⊆ (univ : Finset V).filter (fun v => G.degree v ≤ 2) :=
      fun v _ => mem_filter.mpr ⟨mem_univ v, by have := hno v; omega⟩
    have hc := card_le_card hsub; rw [card_univ] at hc
    change Fintype.card V ≤ lowDegCount G at hc
    omega
  by_contra hlt36
  push Not at hlt36
  have hb := universal_prs_gamma2_lt_with_leaf G 4 23 (by norm_num) (by norm_num)
    (by omega) hex3 hleaf hadj hw_ge2
  rw [hm, hn128, hL1, hL2] at hb
  have hsav := sav_4_23_ge_at_35 (G.degree w) hw_ge2 (by omega)
  have hgam : (38 : ℚ) ≤ (gamma2 G : ℚ) := by
    rw [hm, hq, ha] at hfail
    exact_mod_cast (show 38 ≤ gamma2 G by omega)
  have hnum : (128 : ℚ) * ((4 : ℚ) / 23) +
      Rational.teleTRS 4 23 3 * (2 : ℚ) +
      (((23 : ℚ) - 4) / 23) * (2 : ℚ) -
      ((4 : ℚ) / 23) * ((34 : ℚ) * ((19 : ℚ) / 23) ^ 35) ≤ (38 : ℚ) := by
    unfold Rational.teleTRS
    norm_num
  have hmul : ((4 : ℚ) / 23) * ((34 : ℚ) * ((19 : ℚ) / 23) ^ 35) ≤
      ((4 : ℚ) * ((G.degree w : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ G.degree w := by
    have : (((23 : ℚ) - 4) / 23) = (19 : ℚ) / 23 := by norm_num
    rw [this]
    have hrhs : ((4 : ℚ) * ((G.degree w : ℚ) - 1) / 23) * ((19 : ℚ) / 23) ^ G.degree w =
        ((4 : ℚ) / 23) * (((G.degree w : ℚ) - 1) * ((19 : ℚ) / 23) ^ G.degree w) := by ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_left hsav (by norm_num)
  linarith

end LeafForcedPRS

end WrittenOnTheWall.QuartileTwoDomination.OneLeaf
