module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Rational
public import QuartileTwoDomination.OneLeaf

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.TwoLeaves

section TwoLeafForcedPRS

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Two-leaf forced Bernoulli repair: force `u₁, u₂ ∈ S`, then repair all vertices with
    `< 2` neighbors in `insert u₁ (insert u₂ S)`. -/
def bernRepairTwoLeaves (u₁ u₂ : V) (S : Finset V) : Finset V :=
  insert u₁ (insert u₂ (S ∪ (univ : Finset V).filter
    (fun v => (G.neighborFinset v ∩ insert u₁ (insert u₂ S)).card < 2)))

/-- `bernRepairTwoLeaves G u₁ u₂ S` is ALWAYS a 2-dominating set of `G`. -/
theorem bernRepairTwoLeaves_isTwoDom (u₁ u₂ : V) (S : Finset V) :
    IsTwoDom G (bernRepairTwoLeaves G u₁ u₂ S) := by
  intro v hv
  have hsub : insert u₁ (insert u₂ S) ⊆ bernRepairTwoLeaves G u₁ u₂ S := by
    intro x hx
    simp only [bernRepairTwoLeaves, mem_insert, mem_union] at hx ⊢
    rcases hx with rfl | rfl | hS
    · left; rfl
    · right; left; rfl
    · right; right; left; exact hS
  have hge2 : 2 ≤ (G.neighborFinset v ∩ insert u₁ (insert u₂ S)).card := by
    by_contra hlt; push Not at hlt
    apply hv
    simp only [bernRepairTwoLeaves, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    right; right; right; exact hlt
  exact le_trans hge2 (card_le_card (fun x hx => by
    rw [mem_filter]
    exact ⟨hsub (mem_inter.mp hx).2, (G.mem_neighborFinset v x).mp (mem_inter.mp hx).1⟩))

/-- For any vertex `v ∉ {u₁, u₂}`, `bernRepairTwoLeaves G u₁ u₂ S ⊆ bernRepair G S`. -/
private lemma mem_bernRepair_of_mem_twoLeaves_ne {u₁ u₂ v : V}
    (hne₁ : v ≠ u₁) (hne₂ : v ≠ u₂) {S : Finset V}
    (hv : v ∈ bernRepairTwoLeaves G u₁ u₂ S) : v ∈ bernRepair G S := by
  simp only [bernRepairTwoLeaves, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hv
  simp only [bernRepair, mem_union, mem_filter, mem_univ, true_and]
  rcases hv with rfl | rfl | hS | hcard
  · exact (hne₁ rfl).elim
  · exact (hne₂ rfl).elim
  · exact Or.inl hS
  · by_cases hvS : v ∈ S
    · exact Or.inl hvS
    · right
      refine ⟨hvS, ?_⟩
      have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v ∩ insert u₁ (insert u₂ S) := fun x hx =>
        mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr (mem_filter.mp hx).2,
          mem_insert_of_mem (mem_insert_of_mem (mem_filter.mp hx).1)⟩
      have hle := card_le_card hsub
      omega

/-- If `u₁ ≠ u₂` are both adjacent to `w`, then `w` is in `bernRepairTwoLeaves` iff `w ∈ S`. -/
theorem vertex_weightRS_two_leaves_shared_div_eq (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    {u₁ u₂ w : V} (hne : u₁ ≠ u₂) (h1 : G.Adj u₁ w) (h2 : G.Adj u₂ w) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V =
      (r : ℚ) / (s : ℚ) := by
  have hwu₁ : w ≠ u₁ := (G.ne_of_adj h1).symm
  have hwu₂ : w ≠ u₂ := (G.ne_of_adj h2).symm
  have hset_eq : (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairTwoLeaves G u₁ u₂ S) =
      (univ : Finset V).powerset.filter (fun S => w ∈ S) := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and,
      bernRepairTwoLeaves, mem_insert, mem_union, mem_univ]
    constructor
    · intro h
      rcases h with rfl | rfl | hS | hcard
      · exact (hwu₁ rfl).elim
      · exact (hwu₂ rfl).elim
      · exact hS
      · exfalso
        have hsub : ({u₁, u₂} : Finset V) ⊆ G.neighborFinset w ∩ insert u₁ (insert u₂ S) := by
          intro x hx
          rcases mem_insert.mp hx with hxu1 | hx'
          · rw [hxu1]
            exact mem_inter.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h1.symm,
              mem_insert_self u₁ _⟩
          · have hxu2 : x = u₂ := by simpa using hx'
            rw [hxu2]
            exact mem_inter.mpr ⟨by rw [SimpleGraph.mem_neighborFinset]; exact h2.symm,
              mem_insert_of_mem (mem_insert_self u₂ _)⟩
        have hc2 : 2 ≤ (G.neighborFinset w ∩ insert u₁ (insert u₂ S)).card := by
          calc 2 = ({u₁, u₂} : Finset V).card := (card_pair hne).symm
            _ ≤ (G.neighborFinset w ∩ insert u₁ (insert u₂ S)).card := card_le_card hsub
        omega
    · intro hwS
      exact Or.inr (Or.inr (Or.inl hwS))
  rw [hset_eq, Rational.sum_wRS_mem r s (by omega) w]
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  push_cast
  have hpow : (s : ℚ) ^ Fintype.card V = (s : ℚ) ^ (Fintype.card V - 1) * (s : ℚ) := by
    rw [← pow_succ]; congr 1; omega
  rw [hpow]
  field_simp [hs0]

/-- For any `w ≠ u₂` adjacent to `u₁`, forcing both `u₁, u₂` keeps `w`'s probability at most
    `r / s + ((s - r) / s) ^ G.degree w`. -/
theorem vertex_weightRS_two_leaves_single_div_le (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    {u₁ u₂ w : V} (hne₂ : w ≠ u₂) (hadj : G.Adj u₁ w) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V ≤
      (r : ℚ) / (s : ℚ) + (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ G.degree w := by
  have hsub : (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairTwoLeaves G u₁ u₂ S) ⊆
      (univ : Finset V).powerset.filter (fun S => w ∈ ForcedVertex.bernRepairLeaf G u₁ S) := by
    intro S hS
    refine mem_filter.mpr ⟨(mem_filter.mp hS).1, ?_⟩
    have hw := (mem_filter.mp hS).2
    simp only [bernRepairTwoLeaves, mem_insert, mem_union, mem_filter, mem_univ, true_and] at hw
    simp only [ForcedVertex.bernRepairLeaf, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    rcases hw with rfl | rfl | hS' | hcard
    · exact Or.inl rfl
    · exact (hne₂ rfl).elim
    · exact Or.inr (Or.inl hS')
    · right; right
      have hsub' : G.neighborFinset w ∩ insert u₁ S ⊆
          G.neighborFinset w ∩ insert u₁ (insert u₂ S) := by
        apply inter_subset_inter_left
        intro x hx
        rcases mem_insert.mp hx with hxu1 | hxS
        · rw [hxu1]; exact mem_insert_self u₁ _
        · exact mem_insert_of_mem (mem_insert_of_mem hxS)
      exact lt_of_le_of_lt (card_le_card hsub') hcard
  have hle : ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V ≤
      ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ ForcedVertex.bernRepairLeaf G u₁ S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (Finset.sum_le_sum_of_subset hsub)
  rw [OneLeaf.vertex_weightRS_leaf_neighbor_div_eq G r s hr hlt hadj] at hle
  exact hle

/-- Helper: strict `p = r/s` upper bound on `∑ wtS` (reusable by both two-leaf cases). -/
private lemma sum_wtS_lt_prs (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    (hm_pos : 1 ≤ maxDegMult G) (hex3 : ∃ v : V, 3 ≤ G.degree v) :
    ∑ v : V, ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V <
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
        Rational.teleTRS r s 3 * (maxDegMult G : ℚ) +
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (((univ : Finset V).filter (fun v => G.degree v ≤ 1)).card : ℚ) +
        Rational.bernTailRS r s 2 * (((univ : Finset V).filter (fun v => G.degree v = 2)).card : ℚ) := by
  have hsplit : ∑ v : V, ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V =
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
        ∑ v : V, Rational.bernTailRS r s (G.degree v) := by
    calc _ = ∑ v : V, ((r : ℚ) / (s : ℚ) + Rational.bernTailRS r s (G.degree v)) :=
            sum_congr rfl (fun v _ => Rational.vertex_weightRS_div_eq G r s hr hlt v)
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
            have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
            have h1 : (((s : ℚ) - (r : ℚ)) + (r : ℚ) * 1) / (s : ℚ) = 1 := by field_simp [hs0]; ring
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
    have hm_q : (0 : ℚ) < (maxDegMult G : ℚ) := by exact_mod_cast (show 0 < maxDegMult G by omega)
    have hmul_lt := mul_lt_mul_of_pos_left hico hm_q
    linarith
  linarith

/-- Helper: expected size of `bernRepairTwoLeaves` dominates `gamma2 G`. -/
private lemma gamma2_le_sum_wt2L (r s : ℕ) (hrs : r ≤ s) (hs : 0 < s) (u₁ u₂ : V) :
    (gamma2 G : ℚ) ≤
      ∑ v : V, ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepairTwoLeaves G u₁ u₂ S),
          Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V := by
  have hpos : (0 : ℚ) < (s : ℚ) ^ Fintype.card V := by positivity
  rw [← sum_div, le_div_iff₀ hpos]
  have htot := Rational.sum_wRS_powerset r s hrs (univ : Finset V)
  rw [card_univ] at htot
  have hnat : gamma2 G * s ^ Fintype.card V ≤
      ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS r s univ S := by
    have hswap :
        ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepairTwoLeaves G u₁ u₂ S),
            Rational.wRS r s univ S =
          ∑ S ∈ (univ : Finset V).powerset, (bernRepairTwoLeaves G u₁ u₂ S).card * Rational.wRS r s univ S := by
      calc _ = ∑ v : V, ∑ S ∈ (univ : Finset V).powerset,
              (if v ∈ bernRepairTwoLeaves G u₁ u₂ S then Rational.wRS r s univ S else 0) := by
            apply sum_congr rfl; intro v _; rw [sum_filter]
        _ = ∑ S ∈ (univ : Finset V).powerset,
              ∑ v : V, (if v ∈ bernRepairTwoLeaves G u₁ u₂ S then Rational.wRS r s univ S else 0) := sum_comm
        _ = ∑ S ∈ (univ : Finset V).powerset, (bernRepairTwoLeaves G u₁ u₂ S).card * Rational.wRS r s univ S := by
            apply sum_congr rfl; intro S _
            rw [← sum_filter]
            have hfe : (univ : Finset V).filter (fun v => v ∈ bernRepairTwoLeaves G u₁ u₂ S) =
                bernRepairTwoLeaves G u₁ u₂ S := by ext v; simp
            rw [hfe, sum_const, smul_eq_mul]
    rw [hswap]
    calc gamma2 G * s ^ Fintype.card V
        = gamma2 G * ∑ S ∈ (univ : Finset V).powerset, Rational.wRS r s univ S := by rw [htot]
      _ = ∑ S ∈ (univ : Finset V).powerset, gamma2 G * Rational.wRS r s univ S := by rw [mul_sum]
      _ ≤ ∑ S ∈ (univ : Finset V).powerset, (bernRepairTwoLeaves G u₁ u₂ S).card * Rational.wRS r s univ S := by
          apply sum_le_sum; intro S _
          exact Nat.mul_le_mul_right _ (gamma2_le_card G (bernRepairTwoLeaves_isTwoDom G u₁ u₂ S))
  exact_mod_cast hnat

/-- Helper: for a leaf `u` (`deg u ≤ 1`), `wtS u = 1`. -/
private lemma wtS_leaf_eq_one (r s : ℕ) (hrs : r ≤ s) (hs : 0 < s) {u : V} (hleaf : G.degree u ≤ 1) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => u ∈ bernRepair G S),
        Rational.wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V = 1 := by
  have hpos : (0 : ℚ) < (s : ℚ) ^ Fintype.card V := by positivity
  have hsub : (univ : Finset V).powerset ⊆
      (univ : Finset V).powerset.filter (fun S => u ∈ bernRepair G S) := by
    intro S hS
    refine mem_filter.mpr ⟨hS, ?_⟩
    by_contra hnot
    have h2 := bernRepair_isTwoDom G S u hnot
    have hsubN : (bernRepair G S).filter (G.Adj u) ⊆ G.neighborFinset u := fun x hx =>
      (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2
    have hle := card_le_card hsubN
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hle
    omega
  rw [Finset.Subset.antisymm (filter_subset _ _) hsub,
    Rational.sum_wRS_powerset r s hrs univ, card_univ]
  push_cast
  exact div_self (ne_of_gt hpos)

/-- Helper: `bernTailRS 4 23 d` is decreasing for `d ≥ 2`. -/
private lemma bernTailRS_4_23_anti {d₁ d₂ : ℕ} (h2 : 2 ≤ d₁) (hle : d₁ ≤ d₂) :
    Rational.bernTailRS 4 23 d₂ ≤ Rational.bernTailRS 4 23 d₁ := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      Rational.bernTailRS 4 23 (k + 1) ≤ Rational.bernTailRS 4 23 k := by
    intro k hk
    unfold Rational.bernTailRS
    have hpow_pos : (0 : ℚ) < (((23 : ℚ) - 4) / 23) ^ k := by positivity
    rw [pow_succ]
    have hq : (((23 : ℚ) - 4 + 4 * ((k + 1 : ℕ) : ℚ)) / 23) * (((23 : ℚ) - 4) / 23) ≤
        ((23 : ℚ) - 4 + 4 * (k : ℚ)) / 23 := by
      push_cast
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    calc (((23 : ℚ) - 4 + 4 * ((k + 1 : ℕ) : ℚ)) / 23) * ((((23 : ℚ) - 4) / 23) ^ k * (((23 : ℚ) - 4) / 23))
        = ((((23 : ℚ) - 4 + 4 * ((k + 1 : ℕ) : ℚ)) / 23) * (((23 : ℚ) - 4) / 23)) * (((23 : ℚ) - 4) / 23) ^ k := by ring
      _ ≤ (((23 : ℚ) - 4 + 4 * (k : ℚ)) / 23) * (((23 : ℚ) - 4) / 23) ^ k :=
          mul_le_mul_of_nonneg_right hq (le_of_lt hpow_pos)
  induction' hgap : d₂ - d₁ with t ih generalizing d₂
  · have : d₂ = d₁ := by omega
    subst this; exact le_rfl
  · have hle' : d₁ ≤ d₂ - 1 := by omega
    have hih := ih (d₂ := d₂ - 1) hle' (by omega)
    have hst := hstep (d₂ - 1) (by omega)
    have heq : d₂ - 1 + 1 = d₂ := by omega
    rw [heq] at hst
    exact le_trans hst hih

theorem q17_a2_shared_support_deg_ge_37 (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 17)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G)))
    {u₁ u₂ w : V} (hne : u₁ ≠ u₂) (hleaf₁ : G.degree u₁ ≤ 1) (hleaf₂ : G.degree u₂ ≤ 1)
    (h1 : G.Adj u₁ w) (h2 : G.Adj u₂ w) :
    37 ≤ G.degree w := by
  have ⟨hm, hn128, hL1, hL2⟩ :=
    Rational.q17_a2_two_leaves_forced G hconn hn h4 ha hq hfail
  have hge36 := OneLeaf.q17_a2_leaf_neighbor_deg_ge_36 G hconn hn h4 ha hq hfail hleaf₁ h1
  by_contra hlt37
  have hdw : G.degree w = 36 := by omega
  have hex3 : ∃ v : V, 3 ≤ G.degree v := ⟨w, by omega⟩
  have hpos : (0 : ℚ) < (23 : ℚ) ^ Fintype.card V := by positivity
  let wt2L : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS 4 23 univ S : ℕ) : ℚ) / (23 : ℚ) ^ Fintype.card V
  let wtS : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        Rational.wRS 4 23 univ S : ℕ) : ℚ) / (23 : ℚ) ^ Fintype.card V
  have hgam_le : (gamma2 G : ℚ) ≤ ∑ v : V, wt2L v := gamma2_le_sum_wt2L G 4 23 (by norm_num) (by norm_num) u₁ u₂
  have hwt_le : ∀ v : V, wt2L v ≤ wtS v + (if v = w then -Rational.bernTailRS 4 23 36 else 0) := by
    intro v
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true]
      have hL := vertex_weightRS_two_leaves_shared_div_eq G 4 23 (by norm_num) (by norm_num) hne h1 h2
      have hS := Rational.vertex_weightRS_div_eq G 4 23 (by norm_num) (by norm_num) v
      rw [hdw] at hS
      change wt2L v = _ at hL; change wtS v = _ at hS
      linarith
    · simp only [hvw, ite_false, add_zero]
      by_cases hvu1 : v = u₁
      · subst hvu1
        have hS1 := wtS_leaf_eq_one G 4 23 (by norm_num) (by norm_num) hleaf₁
        have hL1' : wt2L v ≤ 1 := by
          simp only [wt2L]; rw [div_le_one hpos]
          have hs := Finset.sum_le_sum_of_subset (filter_subset (fun S => v ∈ bernRepairTwoLeaves G v u₂ S) univ.powerset)
            (f := fun S => Rational.wRS 4 23 univ S)
          rw [Rational.sum_wRS_powerset 4 23 (by norm_num) univ, card_univ] at hs
          exact_mod_cast hs
        change wtS v = 1 at hS1; linarith
      · by_cases hvu2 : v = u₂
        · subst hvu2
          have hS2 := wtS_leaf_eq_one G 4 23 (by norm_num) (by norm_num) hleaf₂
          have hL2' : wt2L v ≤ 1 := by
            simp only [wt2L]; rw [div_le_one hpos]
            have hs := Finset.sum_le_sum_of_subset (filter_subset (fun S => v ∈ bernRepairTwoLeaves G u₁ v S) univ.powerset)
              (f := fun S => Rational.wRS 4 23 univ S)
            rw [Rational.sum_wRS_powerset 4 23 (by norm_num) univ, card_univ] at hs
            exact_mod_cast hs
          change wtS v = 1 at hS2; linarith
        · simp only [wt2L, wtS]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.sum_le_sum_of_subset
            (fun S hS => mem_filter.mpr ⟨(mem_filter.mp hS).1,
              mem_bernRepair_of_mem_twoLeaves_ne G hvu1 hvu2 (mem_filter.mp hS).2⟩))
  have hsum_le : ∑ v : V, wt2L v ≤ ∑ v : V, wtS v - Rational.bernTailRS 4 23 36 := by
    have := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hwt_le v)
    rw [sum_add_distrib, sum_ite_eq' univ w] at this
    simpa [sub_eq_add_neg] using this
  have hsum_lt := sum_wtS_lt_prs G 4 23 (by norm_num) (by norm_num) (by omega) hex3
  change ∑ v : V, wtS v < _ at hsum_lt
  rw [hm, hn128, hL1, hL2] at hsum_lt
  push_cast at hsum_lt
  have hgam : (38 : ℚ) ≤ (gamma2 G : ℚ) := by
    rw [hm, hq, ha] at hfail
    exact_mod_cast (show 38 ≤ gamma2 G by omega)
  have hnum : (128 : ℚ) * ((4 : ℚ) / 23) +
      Rational.teleTRS 4 23 3 * (2 : ℚ) +
      (((23 : ℚ) - 4) / 23) * (2 : ℚ) -
      Rational.bernTailRS 4 23 36 ≤ (38 : ℚ) := by
    unfold Rational.teleTRS Rational.bernTailRS
    norm_num
  linarith

theorem q17_a2_distinct_supports_max_deg_ge_41 (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 17)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G)))
    {u₁ u₂ w₁ w₂ : V} (hne_u : u₁ ≠ u₂) (hne_w : w₁ ≠ w₂)
    (hleaf₁ : G.degree u₁ ≤ 1) (hleaf₂ : G.degree u₂ ≤ 1)
    (h1 : G.Adj u₁ w₁) (h2 : G.Adj u₂ w₂) :
    41 ≤ max (G.degree w₁) (G.degree w₂) := by
  have ⟨hm, hn128, hL1, hL2⟩ :=
    Rational.q17_a2_two_leaves_forced G hconn hn h4 ha hq hfail
  have hge36₁ := OneLeaf.q17_a2_leaf_neighbor_deg_ge_36 G hconn hn h4 ha hq hfail hleaf₁ h1
  have hge36₂ := OneLeaf.q17_a2_leaf_neighbor_deg_ge_36 G hconn hn h4 ha hq hfail hleaf₂ h2
  have hw1_ne_u2 : w₁ ≠ u₂ := fun h => by subst h; omega
  have hw2_ne_u1 : w₂ ≠ u₁ := fun h => by subst h; omega
  by_contra hlt41
  push Not at hlt41
  have hd1_le : G.degree w₁ ≤ 40 := by omega
  have hd2_le : G.degree w₂ ≤ 40 := by omega
  have hex3 : ∃ v : V, 3 ≤ G.degree v := ⟨w₁, by omega⟩
  have hpos : (0 : ℚ) < (23 : ℚ) ^ Fintype.card V := by positivity
  let sav40 : ℚ := ((4 : ℚ) * (39 : ℚ) / 23) * (((23 : ℚ) - 4) / 23) ^ 40
  have hsav_anti : ∀ k : ℕ, 6 ≤ k → k ≤ 40 →
      sav40 ≤ ((4 : ℚ) * ((k : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ k := by
    intro k hk6 hk40
    have hstep : ∀ j : ℕ, 6 ≤ j →
        ((4 : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ (j + 1) ≤
          ((4 : ℚ) * ((j : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ j := by
      intro j hj6
      have hpp : (0 : ℚ) < (((23 : ℚ) - 4) / 23) ^ j := by positivity
      rw [pow_succ]
      have hq' : (j : ℚ) * (((23 : ℚ) - 4) / 23) ≤ (j : ℚ) - 1 := by
        have : (6 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj6
        linarith
      calc ((4 : ℚ) * (((j + 1 : ℕ) : ℚ) - 1) / 23) * ((((23 : ℚ) - 4) / 23) ^ j * (((23 : ℚ) - 4) / 23))
          = ((4 : ℚ) / 23) * ((j : ℚ) * (((23 : ℚ) - 4) / 23)) * (((23 : ℚ) - 4) / 23) ^ j := by push_cast; ring
        _ ≤ ((4 : ℚ) / 23) * ((j : ℚ) - 1) * (((23 : ℚ) - 4) / 23) ^ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' (by norm_num)) (le_of_lt hpp)
        _ = ((4 : ℚ) * ((j : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ j := by ring
    induction' hgap : 40 - k with t ih generalizing k
    · have : k = 40 := by omega
      subst this; unfold sav40; norm_num
    · have hih := ih (k + 1) (by omega) (by omega) (by omega)
      exact le_trans hih (hstep k hk6)
  have hsav1 := hsav_anti (G.degree w₁) (by omega) hd1_le
  have hsav2 := hsav_anti (G.degree w₂) (by omega) hd2_le
  let wt2L : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepairTwoLeaves G u₁ u₂ S),
        Rational.wRS 4 23 univ S : ℕ) : ℚ) / (23 : ℚ) ^ Fintype.card V
  let wtS : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        Rational.wRS 4 23 univ S : ℕ) : ℚ) / (23 : ℚ) ^ Fintype.card V
  have hgam_le : (gamma2 G : ℚ) ≤ ∑ v : V, wt2L v := gamma2_le_sum_wt2L G 4 23 (by norm_num) (by norm_num) u₁ u₂
  have hwt_le : ∀ v : V, wt2L v ≤ wtS v +
      (if v = w₁ then -sav40 else 0) + (if v = w₂ then -sav40 else 0) := by
    intro v
    by_cases hvw1 : v = w₁
    · subst hvw1
      have hvw2 : v ≠ w₂ := hne_w
      simp only [ite_true, hvw2, ite_false, add_zero]
      have hL := vertex_weightRS_two_leaves_single_div_le G 4 23 (by norm_num) (by norm_num) hw1_ne_u2 h1
      have hS := Rational.vertex_weightRS_div_eq G 4 23 (by norm_num) (by norm_num) v
      change wt2L v ≤ _ at hL; change wtS v = _ at hS
      have hdiff : Rational.bernTailRS 4 23 (G.degree v) - (((23 : ℚ) - 4) / 23) ^ G.degree v =
          ((4 : ℚ) * ((G.degree v : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ G.degree v := by
        unfold Rational.bernTailRS; ring
      dsimp only [sav40]
      norm_num at hL hS hdiff hsav1 ⊢
      linarith [hL, hS, hdiff, hsav1]
    · by_cases hvw2 : v = w₂
      · subst hvw2
        simp only [hvw1, ite_false, ite_true]
        have hswap_eq : bernRepairTwoLeaves G u₁ u₂ = bernRepairTwoLeaves G u₂ u₁ := by
          funext S; simp only [bernRepairTwoLeaves]
          ext x; simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and]
          have : insert u₁ (insert u₂ S) = insert u₂ (insert u₁ S) := by
            ext y; simp [or_left_comm]
          rw [this]; tauto
        have hL := vertex_weightRS_two_leaves_single_div_le G 4 23 (by norm_num) (by norm_num) hw2_ne_u1 h2
        have hL' : wt2L v ≤ (4 : ℚ) / 23 + (((23 : ℚ) - 4) / 23) ^ G.degree v := by
          simp only [wt2L, hswap_eq]
          simpa using hL
        have hS := Rational.vertex_weightRS_div_eq G 4 23 (by norm_num) (by norm_num) v
        change wtS v = _ at hS
        have hdiff : Rational.bernTailRS 4 23 (G.degree v) - (((23 : ℚ) - 4) / 23) ^ G.degree v =
            ((4 : ℚ) * ((G.degree v : ℚ) - 1) / 23) * (((23 : ℚ) - 4) / 23) ^ G.degree v := by
          unfold Rational.bernTailRS; ring
        dsimp only [sav40]
        norm_num at hL' hS hdiff hsav2 ⊢
        linarith [hL', hS, hdiff, hsav2]
      · simp only [hvw1, hvw2, ite_false, add_zero]
        by_cases hvu1 : v = u₁
        · subst hvu1
          have hS1 := wtS_leaf_eq_one G 4 23 (by norm_num) (by norm_num) hleaf₁
          have hL1' : wt2L v ≤ 1 := by
            simp only [wt2L]; rw [div_le_one hpos]
            have hs := Finset.sum_le_sum_of_subset (filter_subset (fun S => v ∈ bernRepairTwoLeaves G v u₂ S) univ.powerset)
              (f := fun S => Rational.wRS 4 23 univ S)
            rw [Rational.sum_wRS_powerset 4 23 (by norm_num) univ, card_univ] at hs
            exact_mod_cast hs
          change wtS v = 1 at hS1; linarith
        · by_cases hvu2 : v = u₂
          · subst hvu2
            have hS2 := wtS_leaf_eq_one G 4 23 (by norm_num) (by norm_num) hleaf₂
            have hL2' : wt2L v ≤ 1 := by
              simp only [wt2L]; rw [div_le_one hpos]
              have hs := Finset.sum_le_sum_of_subset (filter_subset (fun S => v ∈ bernRepairTwoLeaves G u₁ v S) univ.powerset)
                (f := fun S => Rational.wRS 4 23 univ S)
              rw [Rational.sum_wRS_powerset 4 23 (by norm_num) univ, card_univ] at hs
              exact_mod_cast hs
            change wtS v = 1 at hS2; linarith
          · simp only [wt2L, wtS]
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast (Finset.sum_le_sum_of_subset
              (fun S hS => mem_filter.mpr ⟨(mem_filter.mp hS).1,
                mem_bernRepair_of_mem_twoLeaves_ne G hvu1 hvu2 (mem_filter.mp hS).2⟩))
  have hsum_le : ∑ v : V, wt2L v ≤ ∑ v : V, wtS v - 2 * sav40 := by
    have := sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hwt_le v)
    rw [sum_add_distrib, sum_add_distrib, sum_ite_eq' univ w₁, sum_ite_eq' univ w₂] at this
    simp only [mem_univ, ite_true] at this
    linarith
  have hsum_lt := sum_wtS_lt_prs G 4 23 (by norm_num) (by norm_num) (by omega) hex3
  change ∑ v : V, wtS v < _ at hsum_lt
  rw [hm, hn128, hL1, hL2] at hsum_lt
  have hgam : (38 : ℚ) ≤ (gamma2 G : ℚ) := by
    rw [hm, hq, ha] at hfail
    exact_mod_cast (show 38 ≤ gamma2 G by omega)
  have hnum : (128 : ℚ) * ((4 : ℚ) / 23) +
      Rational.teleTRS 4 23 3 * (2 : ℚ) +
      (((23 : ℚ) - 4) / 23) * (2 : ℚ) -
      2 * sav40 ≤ (38 : ℚ) := by
    unfold Rational.teleTRS sav40
    norm_num
  norm_num [Rational.teleTRS, sav40] at hsum_lt hnum hsum_le
  linarith

end TwoLeafForcedPRS

end WrittenOnTheWall.QuartileTwoDomination.TwoLeaves
