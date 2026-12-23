module
public import Mathlib

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Core

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A subset `D : Finset V` is 2-dominating if every vertex outside `D` has at least 2 neighbors in `D`. -/
def IsTwoDom (D : Finset V) : Prop :=
  ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card

noncomputable def gamma2 : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsTwoDom G D}

omit [Fintype V] [DecidableEq V] in
lemma gamma2_le_card {D : Finset V} (hD : IsTwoDom G D) :
    gamma2 G ≤ D.card :=
  Nat.sInf_le ⟨D, rfl, hD⟩

def maxDegMult : ℕ :=
  Finset.univ.sup (fun v : V => (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)

def lowDegCount : ℕ :=
  (Finset.univ.filter (fun v : V => G.degree v ≤ 2)).card

def sortedDegs : List ℕ :=
  (Finset.univ.val.map (fun v : V => G.degree v)).sort (· ≤ ·)

def quartileDeg : ℕ :=
  (sortedDegs G).getD (Fintype.card V / 4 - 1) 0

/-! ## Section 1: Pigeonhole `2 ≤ m` -/

omit [DecidableEq V] in
lemma degree_pos_of_connected (hconn : G.Connected) (hn : 2 < Fintype.card V) (v : V) :
    0 < G.degree v := by
  have h1 : 1 < Fintype.card V := by omega
  obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card h1 v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ hadj _ =>
    rw [SimpleGraph.degree, Finset.card_pos]
    exact ⟨u, by simp [SimpleGraph.mem_neighborFinset, hadj]⟩

lemma two_le_maxDegMult (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    2 ≤ maxDegMult G := by
  by_contra hlt
  push Not at hlt
  have hinj : Function.Injective (fun v : V => G.degree v) := by
    intro v w hvw
    by_contra hne
    have hcard : 2 ≤ (Finset.univ.filter (fun u => G.degree u = G.degree v)).card := by
      refine Finset.one_lt_card.mpr ⟨v, ?_, w, ?_, hne⟩
      · simp
      · simp [hvw]
    have hle : (Finset.univ.filter (fun u => G.degree u = G.degree v)).card ≤ maxDegMult G :=
      Finset.le_sup (f := fun v : V => (Finset.univ.filter (fun u => G.degree u = G.degree v)).card)
        (Finset.mem_univ v)
    omega
  have hmaps : Set.MapsTo (fun v : V => G.degree v) (Finset.univ : Finset V)
      (Finset.Ico 1 (Fintype.card V)) := by
    intro v _
    simp only [Finset.mem_coe, Finset.mem_Ico]
    exact ⟨degree_pos_of_connected G hconn hn v, G.degree_lt_card_verts v⟩
  have hcard_le := Finset.card_le_card_of_injOn (fun v => G.degree v) hmaps
    (fun v _ w _ h => hinj h)
  simp only [Finset.card_univ, Nat.card_Ico] at hcard_le
  omega

omit [DecidableEq V] in
lemma card_filter_deg_eq_le (k : ℕ) :
    (Finset.univ.filter (fun w : V => G.degree w = k)).card ≤ maxDegMult G := by
  by_cases h : (Finset.univ.filter (fun w : V => G.degree w = k)).Nonempty
  · obtain ⟨v, hv⟩ := h
    have hvk : G.degree v = k := (Finset.mem_filter.mp hv).2
    rw [← hvk]
    exact Finset.le_sup (f := fun v : V => (Finset.univ.filter (fun w => G.degree w = G.degree v)).card)
      (Finset.mem_univ v)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _

/-! ## Section 2: Quartile-Order Inequality -/

omit [DecidableEq V] in
/-- At least `n / 4` vertices have degree `≤ quartileDeg G`. -/
lemma quartile_le_count_deg_le (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V) :
    Fintype.card V / 4 ≤ (Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G)).card := by
  set i := Fintype.card V / 4
  have hi_pos : 0 < i := by
    obtain ⟨k, hk⟩ := h4
    omega
  have hlen : (sortedDegs G).length = Fintype.card V := by
    simp [sortedDegs, Multiset.length_sort]
  have hi_le : i ≤ (sortedDegs G).length := by
    rw [hlen]; exact Nat.div_le_self _ _
  have hsort : List.Pairwise (· ≤ ·) (sortedDegs G) :=
    Multiset.pairwise_sort _ (· ≤ ·)

  have hcount_list : i ≤ (sortedDegs G).countP (fun x => decide (x ≤ quartileDeg G)) := by
    have htake_len : ((sortedDegs G).take i).length = i := by
      rw [List.length_take, Nat.min_eq_left hi_le]
    have htake_all : ∀ x ∈ (sortedDegs G).take i, x ≤ quartileDeg G := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      rw [htake_len] at hj
      have hj_lt : j < (sortedDegs G).length := lt_of_lt_of_le hj hi_le
      have hi1_lt : i - 1 < (sortedDegs G).length := by omega
      have hget_take : ((sortedDegs G).take i)[j] = (sortedDegs G)[j] :=
        List.getElem_take
      rw [hget_take]
      have hq_eq : quartileDeg G = (sortedDegs G)[i - 1] := by
        simp only [quartileDeg, i, sortedDegs]; exact List.getD_eq_getElem _ _ hi1_lt
      rw [hq_eq]
      by_cases hjeq : j = i - 1
      · subst hjeq; exact le_rfl
      · exact List.pairwise_iff_getElem.mp hsort j (i - 1) hj_lt hi1_lt (by omega)
    have h1 : i = ((sortedDegs G).take i).countP (fun x => decide (x ≤ quartileDeg G)) := by
      rw [List.countP_eq_length.mpr (fun x hx => decide_eq_true (htake_all x hx)), htake_len]
    rw [h1]
    have hsub := List.take_append_drop i (sortedDegs G)
    conv_rhs => rw [← hsub, List.countP_append]
    exact Nat.le_add_right _ _

  have hperm : (sortedDegs G : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) :=
    Multiset.sort_eq _ (· ≤ ·)
  have hcard_eq : (sortedDegs G).countP (fun x => decide (x ≤ quartileDeg G)) =
      (Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G)).card := by
    rw [← Multiset.coe_countP, hperm, Multiset.countP_map]
    simp [Finset.card_def]
  omega

omit [DecidableEq V] in
/-- For `q ≤ 2`, `n ≤ 4 * a`. -/
lemma card_le_four_mul_lowDeg (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (hq : quartileDeg G ≤ 2) :
    Fintype.card V ≤ 4 * lowDegCount G := by
  have h1 := quartile_le_count_deg_le G hn h4
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G) ⊆
      Finset.univ.filter (fun v : V => G.degree v ≤ 2) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have h2 := Finset.card_le_card hsub
  change Fintype.card V / 4 ≤ _ at h1
  change _ ≤ lowDegCount G at h2
  have hdiv : Fintype.card V = 4 * (Fintype.card V / 4) := (Nat.mul_div_cancel' h4).symm
  omega

/-- For `q ≥ 3`, `n ≤ 4 * a + 4 * m * (q - 2)`. -/
lemma card_le_four_mul_lowDeg_add_mult (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (_hq : 3 ≤ quartileDeg G) :
    Fintype.card V ≤ 4 * lowDegCount G + 4 * maxDegMult G * (quartileDeg G - 2) := by
  have h1 := quartile_le_count_deg_le G hn h4
  have hsplit : (Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G)).card ≤
      lowDegCount G + ∑ k ∈ Finset.Icc 3 (quartileDeg G),
        (Finset.univ.filter (fun v : V => G.degree v = k)).card := by
    have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G) ⊆
        (Finset.univ.filter (fun v : V => G.degree v ≤ 2)) ∪
        (Finset.Icc 3 (quartileDeg G)).biUnion (fun k => Finset.univ.filter (fun v : V => G.degree v = k)) := by
      intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      by_cases hle2 : G.degree v ≤ 2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨G.degree v,
          Finset.mem_Icc.mpr ⟨by omega, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩)
    calc (Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G)).card
        ≤ ((Finset.univ.filter (fun v : V => G.degree v ≤ 2)) ∪
            (Finset.Icc 3 (quartileDeg G)).biUnion
              (fun k => Finset.univ.filter (fun v : V => G.degree v = k))).card :=
          Finset.card_le_card hsub
      _ ≤ lowDegCount G + ((Finset.Icc 3 (quartileDeg G)).biUnion
            (fun k => Finset.univ.filter (fun v : V => G.degree v = k))).card :=
          Finset.card_union_le _ _
      _ ≤ lowDegCount G + ∑ k ∈ Finset.Icc 3 (quartileDeg G),
            (Finset.univ.filter (fun v : V => G.degree v = k)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
  have hsum_le : ∑ k ∈ Finset.Icc 3 (quartileDeg G),
      (Finset.univ.filter (fun v : V => G.degree v = k)).card ≤
      maxDegMult G * (quartileDeg G - 2) := by
    calc ∑ k ∈ Finset.Icc 3 (quartileDeg G),
          (Finset.univ.filter (fun v : V => G.degree v = k)).card
        ≤ ∑ _k ∈ Finset.Icc 3 (quartileDeg G), maxDegMult G :=
          Finset.sum_le_sum (fun k _ => card_filter_deg_eq_le G k)
      _ = (Finset.Icc 3 (quartileDeg G)).card * maxDegMult G := by simp
      _ = maxDegMult G * (quartileDeg G - 2) := by
          rw [Nat.card_Icc, mul_comm]; congr 1
  have hdiv : Fintype.card V = 4 * (Fintype.card V / 4) := (Nat.mul_div_cancel' h4).symm
  have htot : (Finset.univ.filter (fun v : V => G.degree v ≤ quartileDeg G)).card ≤ lowDegCount G + maxDegMult G * (quartileDeg G - 2) := by omega
  have hq' : Fintype.card V / 4 ≤ lowDegCount G + maxDegMult G * (quartileDeg G - 2) := le_trans h1 htot
  have := Nat.mul_le_mul_left 4 hq'
  linarith

/-! ## Section 3: Unconditional Max-Cut Bound (`q ≤ 2` and `q = 3` except `(2, 4, 24)`) -/

def cutSize (S : Finset V) : ℕ :=
  ∑ u ∈ S, (Sᶜ.filter (G.Adj u)).card

lemma maxCut_ge_half_mem {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S)
    {v : V} (hv : v ∈ S) :
    (S.filter (G.Adj v)).card ≤ (Sᶜ.filter (G.Adj v)).card := by
  have hle := hmax (S.erase v)
  have hdiff : cutSize G (S.erase v) + (Sᶜ.filter (G.Adj v)).card =
      cutSize G S + (S.filter (G.Adj v)).card := by
    unfold cutSize
    have hS : S = insert v (S.erase v) := (Finset.insert_erase hv).symm
    have hnv : v ∉ S.erase v := Finset.notMem_erase v S
    have hSc : (S.erase v)ᶜ = insert v Sᶜ := by
      ext x
      simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [hSc]
    have hsum1 : ∑ u ∈ S.erase v, ((insert v Sᶜ).filter (G.Adj u)).card =
        ∑ u ∈ S.erase v, (Sᶜ.filter (G.Adj u)).card + (S.filter (G.Adj v)).card := by
      have hterm : ∀ u ∈ S.erase v,
          ((insert v Sᶜ).filter (G.Adj u)).card =
          (Sᶜ.filter (G.Adj u)).card + if G.Adj u v then 1 else 0 := by
        intro u _
        have hvSc : v ∉ Sᶜ := by simp [hv]
        rw [Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem]
          simp [hvSc]
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, huS⟩, huv⟩
        exact ⟨huS, huv.symm⟩
      · rintro ⟨huS, hvu⟩
        exact ⟨⟨fun h => G.loopless.irrefl v (h ▸ hvu), huS⟩, hvu.symm⟩
    have hsum2 : ∑ u ∈ S, (Sᶜ.filter (G.Adj u)).card =
        ∑ u ∈ S.erase v, (Sᶜ.filter (G.Adj u)).card + (Sᶜ.filter (G.Adj v)).card := by
      rw [← Finset.sum_erase_add S _ hv]
    omega
  omega

lemma cutSize_compl (S : Finset V) : cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  simp only [compl_compl]
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := Sᶜ) (r := G.Adj)
  simpa [Finset.bipartiteAbove, Finset.bipartiteBelow, SimpleGraph.adj_comm] using this.symm

lemma maxCut_ge_half_not_mem {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S)
    {v : V} (hv : v ∉ S) :
    (Sᶜ.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card := by
  have hmax' : ∀ T : Finset V, cutSize G T ≤ cutSize G Sᶜ := by
    intro T; rw [cutSize_compl]; exact hmax T
  have hv' : v ∈ Sᶜ := Finset.mem_compl.mpr hv
  have h := maxCut_ge_half_mem G hmax' hv'
  simpa only [compl_compl] using h

theorem two_mul_gamma2_le_card_add_lowDeg :
    2 * gamma2 G ≤ Fintype.card V + lowDegCount G := by
  have hne : (Finset.univ : Finset (Finset V)).Nonempty := ⟨∅, Finset.mem_univ _⟩
  obtain ⟨S, _, hmax⟩ := Finset.exists_max_image Finset.univ (cutSize G) hne
  have hmax' : ∀ T : Finset V, cutSize G T ≤ cutSize G S := fun T => hmax T (Finset.mem_univ T)
  let A2 : Finset V := Finset.univ.filter (fun v => G.degree v ≤ 2)
  let D1 : Finset V := S ∪ (Sᶜ ∩ A2)
  let D2 : Finset V := Sᶜ ∪ (S ∩ A2)
  have hD1 : IsTwoDom G D1 := by
    intro v hv
    have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    have hvA2 : v ∉ A2 := fun h => hv (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvS, h⟩))
    have hdeg3 : 3 ≤ G.degree v := by
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvA2
      exact hvA2
    have hpart : (S.filter (G.Adj v)).card + (Sᶜ.filter (G.Adj v)).card = G.degree v := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.filter_union, Finset.union_compl, SimpleGraph.degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      · exact Finset.disjoint_filter_filter disjoint_compl_right
    have hhalf := maxCut_ge_half_not_mem G hmax' hvS
    have hsub : S.filter (G.Adj v) ⊆ D1.filter (G.Adj v) :=
      Finset.filter_subset_filter _ Finset.subset_union_left
    have hle := Finset.card_le_card hsub
    omega
  have hD2 : IsTwoDom G D2 := by
    intro v hv
    have hvSc : v ∉ Sᶜ := fun h => hv (Finset.mem_union_left _ h)
    have hvS : v ∈ S := by simpa using hvSc
    have hvA2 : v ∉ A2 := fun h => hv (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvS, h⟩))
    have hdeg3 : 3 ≤ G.degree v := by
      simp only [A2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvA2
      exact hvA2
    have hpart : (S.filter (G.Adj v)).card + (Sᶜ.filter (G.Adj v)).card = G.degree v := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.filter_union, Finset.union_compl, SimpleGraph.degree]
        congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
      · exact Finset.disjoint_filter_filter disjoint_compl_right
    have hhalf := maxCut_ge_half_mem G hmax' hvS
    have hsub : Sᶜ.filter (G.Adj v) ⊆ D2.filter (G.Adj v) :=
      Finset.filter_subset_filter _ Finset.subset_union_left
    have hle := Finset.card_le_card hsub
    omega
  have hcard1 : D1.card = S.card + (Sᶜ ∩ A2).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_compl_right)
  have hcard2 : D2.card = Sᶜ.card + (S ∩ A2).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right Finset.inter_subset_left disjoint_compl_left)
  have hsumS : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hsumA2 : (Sᶜ ∩ A2).card + (S ∩ A2).card = A2.card := by
    rw [← Finset.card_union_of_disjoint]
    · rw [← Finset.union_inter_distrib_right, Finset.union_comm, Finset.union_compl, Finset.univ_inter]
    · exact Finset.disjoint_left.mpr (fun x hx1 hx2 => (Finset.mem_compl.mp (Finset.mem_inter.mp hx1).1) (Finset.mem_inter.mp hx2).1)
  have hg1 := gamma2_le_card G hD1
  have hg2 := gamma2_le_card G hD2
  change 2 * gamma2 G ≤ Fintype.card V + A2.card
  omega

/-- Every vertex of degree ≤ 2 has degree 1 or 2 (connected `n > 2`), so `a ≤ 2 * m`. -/
lemma lowDegCount_le_two_mul_maxDegMult (hconn : G.Connected) (hn : 2 < Fintype.card V) :
    lowDegCount G ≤ 2 * maxDegMult G := by
  have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ 2) ⊆
      (Finset.univ.filter (fun v : V => G.degree v = 1)) ∪
      (Finset.univ.filter (fun v : V => G.degree v = 2)) := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hpos := degree_pos_of_connected G hconn hn v
    have h12 : G.degree v = 1 ∨ G.degree v = 2 := by omega
    rcases h12 with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
  calc lowDegCount G
      ≤ ((Finset.univ.filter (fun v : V => G.degree v = 1)) ∪
          (Finset.univ.filter (fun v : V => G.degree v = 2))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter (fun v : V => G.degree v = 1)).card +
        (Finset.univ.filter (fun v : V => G.degree v = 2)).card := Finset.card_union_le _ _
    _ ≤ maxDegMult G + maxDegMult G :=
        Nat.add_le_add (card_filter_deg_eq_le G 1) (card_filter_deg_eq_le G 2)
    _ = 2 * maxDegMult G := by omega

theorem theorem_q_le_two (hconn : G.Connected) (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (hq : quartileDeg G ≤ 2) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hconn hn
  have hmc := two_mul_gamma2_le_card_add_lowDeg G
  have hn4a := card_le_four_mul_lowDeg G hn h4 hq
  have ha2m := lowDegCount_le_two_mul_maxDegMult G hconn hn
  have hqpos : 1 ≤ quartileDeg G := by
    set i := Fintype.card V / 4
    have hi1 : i - 1 < (sortedDegs G).length := by
      simp [sortedDegs, Multiset.length_sort]; obtain ⟨k, hk⟩ := h4; omega
    have hmem : quartileDeg G ∈ sortedDegs G := by
      change (sortedDegs G).getD (i - 1) 0 ∈ sortedDegs G
      rw [List.getD_eq_getElem _ _ hi1]
      exact List.getElem_mem hi1
    have hmem' : quartileDeg G ∈ (sortedDegs G : Multiset ℕ) := hmem
    rw [show (sortedDegs G : Multiset ℕ) = Finset.univ.val.map (fun v : V => G.degree v) from Multiset.sort_eq _ _] at hmem'
    obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem'
    rw [← hv]
    exact degree_pos_of_connected G hconn hn v

  by_cases hq1 : quartileDeg G = 1
  · have hcount1 : Fintype.card V / 4 ≤ maxDegMult G := by
      have hle := quartile_le_count_deg_le G hn h4
      rw [hq1] at hle
      have hsub : Finset.univ.filter (fun v : V => G.degree v ≤ 1) ⊆
          Finset.univ.filter (fun v : V => G.degree v = 1) := by
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        have := degree_pos_of_connected G hconn hn v
        omega
      exact le_trans hle (le_trans (Finset.card_le_card hsub) (card_filter_deg_eq_le G 1))
    have hn4m : Fintype.card V ≤ 4 * maxDegMult G := by obtain ⟨k, hk⟩ := h4; omega
    have ha_pos : 1 ≤ lowDegCount G := by omega

    nlinarith
  ·

    have hq2 : quartileDeg G = 2 := by omega
    rw [hq2]
    nlinarith

theorem theorem_q_eq_three_of_ne_boundary (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (hq : quartileDeg G = 3)
    (hnb : ¬ (maxDegMult G = 2 ∧ lowDegCount G = 4 ∧ Fintype.card V = 24)) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hconn hn
  have hmc := two_mul_gamma2_le_card_add_lowDeg G
  have hn_le := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  have ha2m := lowDegCount_le_two_mul_maxDegMult G hconn hn
  rw [hq] at hn_le ⊢

  obtain ⟨k, hk⟩ := h4
  by_cases hm2 : maxDegMult G = 2
  · by_cases ha4 : lowDegCount G = 4
    · have hn24 : Fintype.card V ≠ 24 := fun h => hnb ⟨hm2, ha4, h⟩
      rw [hm2, ha4] at hn_le ⊢; omega
    · rw [hm2] at hn_le ha2m ⊢; omega
  · have hm3 : 3 ≤ maxDegMult G := by omega
    nlinarith

/-! ## Section 4: Finite Weighted-Sum Bernoulli (`p = 1/6`) Closing All `q ≥ 19` -/

def bernRepair (S : Finset V) : Finset V :=
  S ∪ (Finset.univ.filter (fun v => v ∉ S ∧ (S.filter (G.Adj v)).card ≤ 1))

lemma bernRepair_isTwoDom (S : Finset V) : IsTwoDom G (bernRepair G S) := by
  intro v hv
  have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  have hv2 : 2 ≤ (S.filter (G.Adj v)).card := by
    by_contra hlt
    push Not at hlt
    exact hv (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, by omega⟩))
  exact le_trans hv2 (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))

/-- Telescoping potential `T(k) = (k + 10) * (5/6)^k`. -/
def teleT (k : ℕ) : ℚ :=
  ((k : ℚ) + 10) * (5 / 6 : ℚ) ^ k

/-- Tail summand `g(k) = (5/6) * ((5/6)^k + k * (1/6) * (5/6)^(k - 1))` (valid for `k ≥ 1`). -/
def bernTail (k : ℕ) : ℚ :=
  ((k : ℚ) + 5) / 6 * (5 / 6 : ℚ) ^ k

lemma teleT_sub_succ (k : ℕ) : teleT k - teleT (k + 1) = bernTail k := by
  unfold teleT bernTail
  rw [pow_succ]
  push_cast
  ring

private lemma sum_Ico_sub_succ' {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction' h : b - a with n ih generalizing b
  · have : b = a := by omega
    subst this; simp
  · have hb_pos : a ≤ b - 1 := by omega
    have hsplit : b = (b - 1) + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top hb_pos, ih hb_pos (by omega)]
    ring

omit [Fintype V] in
private lemma sum_powerset_pow_five (s : Finset V) :
    ∑ T ∈ s.powerset, (5 : ℕ) ^ (s.card - T.card) = 6 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha]
    · have h1 : ∑ T ∈ s.powerset, (5 : ℕ) ^ (s.card + 1 - T.card) = 5 * 6 ^ s.card := by
        have : ∀ T ∈ s.powerset, (5 : ℕ) ^ (s.card + 1 - T.card) = 5 * 5 ^ (s.card - T.card) := by
          intro T hT
          have hle := Finset.card_le_card (Finset.mem_powerset.mp hT)
          have : s.card + 1 - T.card = (s.card - T.card) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, ih]
      have h2 : ∑ T ∈ s.powerset.image (insert a), (5 : ℕ) ^ (s.card + 1 - T.card) = 6 ^ s.card := by
        rw [Finset.sum_image]
        · have : ∀ T ∈ s.powerset, (5 : ℕ) ^ (s.card + 1 - (insert a T).card) = 5 ^ (s.card - T.card) := by
            intro T hT
            have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
            rw [Finset.card_insert_of_notMem haT]
            congr 1; omega
          rw [Finset.sum_congr rfl this, ih]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha2 : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congr_arg (fun t => t.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, pow_succ]; ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

lemma sum_bernTail_Ico_lt (N : ℕ) :
    ∑ k ∈ Finset.Ico 3 N, bernTail k < 1625 / 216 := by
  by_cases hN : 3 ≤ N
  · have hsum : ∑ k ∈ Finset.Ico 3 N, bernTail k = teleT 3 - teleT N := by
      have h1 : ∀ k, bernTail k = teleT k - teleT (k + 1) := fun k => (teleT_sub_succ k).symm
      simp_rw [h1]
      exact sum_Ico_sub_succ' hN teleT
    rw [hsum]
    have hT3 : teleT 3 = 1625 / 216 := by unfold teleT; norm_num
    have hTN : 0 < teleT N := by
      unfold teleT
      positivity
    linarith
  · have hemp : Finset.Ico 3 N = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    norm_num

/-- Total weight identity: `∑ S : Finset V, 5^(n - |S|) = 6^n`. -/
lemma sum_pow_five_sub_card :
    ∑ S : Finset V, (5 : ℕ) ^ (Fintype.card V - S.card) = 6 ^ Fintype.card V := by
  simpa [Finset.powerset_univ, Finset.card_univ] using (sum_powerset_pow_five (Finset.univ : Finset V))

/-- For any disjoint `A, B : Finset V`, summing `5^(n - |S|)` over all `S` with `S ∩ A = C`
    (for a fixed `C ⊆ A`) equals `5^(|A| - |C|) * 6^(n - |A|)`. -/
lemma sum_weight_restrict (A C : Finset V) (hCA : C ⊆ A) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V => S ∩ A = C),
      (5 : ℕ) ^ (Fintype.card V - S.card) =
    5 ^ (A.card - C.card) * 6 ^ (Fintype.card V - A.card) := by

  have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset V => S ∩ A = C),
        (5 : ℕ) ^ (Fintype.card V - S.card) =
      ∑ T ∈ Aᶜ.powerset, (5 : ℕ) ^ (Fintype.card V - (C.card + T.card)) := by
    refine Finset.sum_bij (fun S _ => S \ A) ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_compl]
      intro x hx; exact hx.2
    · intro S1 hS1 S2 hS2 heq
      have h1 : S1 ∩ A = C := (Finset.mem_filter.mp hS1).2
      have h2 : S2 ∩ A = C := (Finset.mem_filter.mp hS2).2
      have hiu : ∀ X : Finset V, X = (X ∩ A) ∪ (X \ A) := fun X => by ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hiu S1, hiu S2, h1, h2, heq]
    · intro T hT
      have hTA : Disjoint T A := by
        rw [Finset.mem_powerset] at hT
        exact Finset.disjoint_of_subset_left hT disjoint_compl_left
      refine ⟨C ∪ T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hCA,
            Finset.disjoint_iff_inter_eq_empty.mp hTA, Finset.union_empty]
      · rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hCA,
            Finset.empty_union, Disjoint.sdiff_eq_left hTA]
    · intro S hS
      have h1 : S ∩ A = C := (Finset.mem_filter.mp hS).2
      have hcard : S.card = C.card + (S \ A).card := by
        rw [← h1, Finset.card_inter_add_card_sdiff]
      rw [hcard]
  rw [hbij]
  have hsub : ∀ T ∈ Aᶜ.powerset,
      (5 : ℕ) ^ (Fintype.card V - (C.card + T.card)) =
      5 ^ (A.card - C.card) * 5 ^ (Aᶜ.card - T.card) := by
    intro T hT
    rw [← pow_add]
    congr 1
    have hAc : A.card + Aᶜ.card = Fintype.card V := Finset.card_add_card_compl A
    have hCA_le : C.card ≤ A.card := Finset.card_le_card hCA
    have hTAc : T.card ≤ Aᶜ.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    omega
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  congr 1
  have hAc_eq : Aᶜ.card = Fintype.card V - A.card := by
    have := Finset.card_add_card_compl A; omega
  rw [← hAc_eq]
  exact sum_powerset_pow_five Aᶜ

/-- Per-vertex rational weight of `v ∈ bernRepair G S` under `p = 1/6`. -/
lemma vertex_bern_weight (v : V) (hdeg : 3 ≤ G.degree v) :
    ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (Fintype.card V - S.card) else 0 : ℕ) : ℚ) /
      (6 : ℚ) ^ Fintype.card V =
    1 / 6 + bernTail (G.degree v) := by
  set n := Fintype.card V
  set Nv : Finset V := G.neighborFinset v
  set k := G.degree v
  have hk_eq : Nv.card = k := rfl
  have hv_not_Nv : v ∉ Nv := G.notMem_neighborFinset_self v
  let A : Finset V := insert v Nv
  have hA_card : A.card = k + 1 := Finset.card_insert_of_notMem hv_not_Nv
  have hA_le : k + 1 ≤ n := by
    rw [← hA_card]; exact Finset.card_le_univ A

  have hpart_nat :
      (∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0) =
      6 ^ (n - 1) + 5 ^ (k + 1) * 6 ^ (n - (k + 1)) + k * 5 ^ k * 6 ^ (n - (k + 1)) := by

    let F1 := Finset.univ.filter (fun S : Finset V => S ∩ {v} = {v})
    let F2 := Finset.univ.filter (fun S : Finset V => S ∩ A = ∅)
    let F3 := Nv.biUnion (fun u => Finset.univ.filter (fun S : Finset V => S ∩ A = {u}))
    have hfilter_eq : Finset.univ.filter (fun S : Finset V => v ∈ bernRepair G S) = F1 ∪ F2 ∪ F3 := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_biUnion,
        F1, F2, F3, bernRepair, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hSNv : S.filter (G.Adj v) = S ∩ Nv := by
        ext u; simp [Nv, SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        rcases h with hvS | ⟨hvS, hle1⟩
        · left; left
          ext x; simp [Finset.mem_inter, Finset.mem_singleton]; exact fun hx => hx ▸ hvS
        · rw [hSNv] at hle1
          have hSA : S ∩ A = S ∩ Nv := by
            ext x; simp only [A, Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨hxS, rfl | hxN⟩
              · exact absurd hxS hvS
              · exact ⟨hxS, hxN⟩
            · rintro ⟨hxS, hxN⟩; exact ⟨hxS, Or.inr hxN⟩
          have : Nonempty V := ⟨v⟩
          rw [Finset.card_le_one_iff_subset_singleton] at hle1
          by_cases hemp : S ∩ Nv = ∅
          · left; right; rw [hSA, hemp]
          · right
            obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have huN : u ∈ Nv := (Finset.mem_inter.mp hu).2
            refine ⟨u, huN, ?_⟩
            rw [hSA]
            obtain ⟨w, hw⟩ := hle1
            have huw : u = w := Finset.mem_singleton.mp (hw hu)
            subst huw
            exact Finset.Subset.antisymm hw (Finset.singleton_subset_iff.mpr hu)
      · intro h
        rcases h with (h1 | h2) | ⟨u, huN, h3⟩
        · left
          have : v ∈ S ∩ {v} := by rw [h1]; simp
          exact (Finset.mem_inter.mp this).1
        · right
          have hvS : v ∉ S := by
            intro hvS
            have : v ∈ S ∩ A := Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_self v Nv⟩
            rw [h2] at this; exact Finset.notMem_empty v this
          refine ⟨hvS, ?_⟩
          rw [hSNv]
          have : S ∩ Nv = ∅ := Finset.subset_empty.mp
            (by rw [← h2]; exact Finset.inter_subset_inter_left (Finset.subset_insert v Nv))
          rw [this]; simp
        · right
          have hvS : v ∉ S := by
            intro hvS
            have : v ∈ S ∩ A := Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_self v Nv⟩
            rw [h3, Finset.mem_singleton] at this
            exact hv_not_Nv (this ▸ huN)
          refine ⟨hvS, ?_⟩
          rw [hSNv]
          have hsub : S ∩ Nv ⊆ {u} := by
            rw [← h3]; exact Finset.inter_subset_inter_left (Finset.subset_insert v Nv)
          exact le_trans (Finset.card_le_card hsub) (by simp)
    have hsum_F1 : ∑ S ∈ F1, (5 : ℕ) ^ (n - S.card) = 6 ^ (n - 1) := by
      have hf : F1 = Finset.univ.filter (fun S : Finset V => S ∩ {v} = {v}) := rfl
      rw [hf]; simpa [n] using sum_weight_restrict ({v} : Finset V) {v} Finset.Subset.rfl
    have hsum_F2 : ∑ S ∈ F2, (5 : ℕ) ^ (n - S.card) = 5 ^ (k + 1) * 6 ^ (n - (k + 1)) := by
      simpa [hA_card] using sum_weight_restrict A ∅ (Finset.empty_subset A)
    have hsum_F3 : ∑ S ∈ F3, (5 : ℕ) ^ (n - S.card) = k * 5 ^ k * 6 ^ (n - (k + 1)) := by
      rw [Finset.sum_biUnion]
      · have hterm : ∀ u ∈ Nv,
            ∑ S ∈ Finset.univ.filter (fun S : Finset V => S ∩ A = {u}),
              (5 : ℕ) ^ (n - S.card) = 5 ^ k * 6 ^ (n - (k + 1)) := by
          intro u hu
          have hsub : {u} ⊆ A := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hu)
          simpa [hA_card] using sum_weight_restrict A {u} hsub
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hk_eq, smul_eq_mul, mul_assoc]
      · intro u1 _ u2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro S h1 h2
        have e1 : S ∩ A = {u1} := (Finset.mem_filter.mp h1).2
        have e2 : S ∩ A = {u2} := (Finset.mem_filter.mp h2).2
        have : u1 = u2 := Finset.singleton_injective (e1.symm.trans e2)
        exact hne this
    have hdisj12 : Disjoint F1 F2 := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have e1 : S ∩ {v} = {v} := (Finset.mem_filter.mp h1).2
      have e2 : S ∩ A = ∅ := (Finset.mem_filter.mp h2).2
      have hvS : v ∈ S := (Finset.mem_inter.mp (e1.symm ▸ Finset.mem_singleton_self v)).1
      have : v ∈ S ∩ A := Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_self v Nv⟩
      rw [e2] at this; exact Finset.notMem_empty v this
    have hdisj12_3 : Disjoint (F1 ∪ F2) F3 := by
      rw [Finset.disjoint_left]; intro S h12 h3
      obtain ⟨u, huN, huS⟩ := Finset.mem_biUnion.mp h3
      have e3 : S ∩ A = {u} := (Finset.mem_filter.mp huS).2
      rcases Finset.mem_union.mp h12 with h1 | h2
      · have e1 : S ∩ {v} = {v} := (Finset.mem_filter.mp h1).2
        have hvS : v ∈ S := (Finset.mem_inter.mp (e1.symm ▸ Finset.mem_singleton_self v)).1
        have : v ∈ S ∩ A := Finset.mem_inter.mpr ⟨hvS, Finset.mem_insert_self v Nv⟩
        rw [e3, Finset.mem_singleton] at this
        exact hv_not_Nv (this ▸ huN)
      · have e2 : S ∩ A = ∅ := (Finset.mem_filter.mp h2).2
        have : u ∈ (∅ : Finset V) := e2 ▸ e3.symm ▸ Finset.mem_singleton_self u
        exact Finset.notMem_empty u this
    rw [← Finset.sum_filter, hfilter_eq, Finset.sum_union hdisj12_3,
        Finset.sum_union hdisj12, hsum_F1, hsum_F2, hsum_F3]
  rw [hpart_nat]
  unfold bernTail
  have h6ne : (6 : ℚ) ≠ 0 := by norm_num
  have h6n : (6 : ℚ) ^ n = 6 ^ (k + 1) * 6 ^ (n - (k + 1)) := by
    rw [← pow_add, Nat.add_sub_of_le hA_le]
  have h6n1 : (6 : ℚ) ^ n = 6 * 6 ^ (n - 1) := by
    have hn1 : 1 ≤ n := by omega
    rw [← pow_succ', Nat.sub_add_cancel hn1]
  push_cast
  have h6n1' : (6 : ℚ) ^ (n - 1) = 6 ^ k * 6 ^ (n - (k + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [h6n, h6n1']
  have h6pos : (6 : ℚ) ^ (n - (k + 1)) ≠ 0 := by positivity
  have h6k : (6 : ℚ) ^ k ≠ 0 := by positivity
  rw [div_pow]
  field_simp
  ring

theorem theorem_q_ge_nineteen (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (hq : 19 ≤ quartileDeg G) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  set n := Fintype.card V
  set m := maxDegMult G
  set a := lowDegCount G
  set q := quartileDeg G
  have hm : 2 ≤ m := two_le_maxDegMult G hconn hn
  have hn_le : n ≤ 4 * a + 4 * m * (q - 2) := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)

  have havg_nat : 6 ^ n * gamma2 G ≤
      ∑ v : V, ∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 := by
    calc 6 ^ n * gamma2 G
        = (∑ S : Finset V, (5 : ℕ) ^ (n - S.card)) * gamma2 G := by rw [sum_pow_five_sub_card]
      _ = ∑ S : Finset V, (5 : ℕ) ^ (n - S.card) * gamma2 G := Finset.sum_mul _ _ _
      _ ≤ ∑ S : Finset V, (5 : ℕ) ^ (n - S.card) * (bernRepair G S).card :=
          Finset.sum_le_sum (fun S _ => Nat.mul_le_mul_left _ (gamma2_le_card G (bernRepair_isTwoDom G S)))
      _ = ∑ S : Finset V, ∑ v : V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 2; ext v; simp
      _ = ∑ v : V, ∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 :=
          Finset.sum_comm

  have h6n_pos : (0 : ℚ) < (6 : ℚ) ^ n := by positivity
  have havg_rat : (gamma2 G : ℚ) ≤
      ∑ v : V,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n := by
    rw [← Finset.sum_div, le_div_iff₀ h6n_pos, mul_comm]
    exact_mod_cast havg_nat

  let A2 := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  let A3 := Finset.univ.filter (fun v : V => 3 ≤ G.degree v)
  have hA2_card : A2.card = a := rfl
  have hA3_card : A3.card = n - a := by
    have hdisj : Disjoint A2 A3 := by
      rw [Finset.disjoint_left]; intro v h2 h3
      simp only [A2, A3, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3; omega
    have hunion : A2 ∪ A3 = Finset.univ := by
      ext v; simp only [A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact le_or_gt (G.degree v) 2
    have hsum : A2.card + A3.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  have hbound_A2 :
      ∑ v ∈ A2,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n ≤ (a : ℚ) := by
    calc ∑ v ∈ A2, _
        ≤ ∑ _v ∈ A2, (1 : ℚ) := by
          refine Finset.sum_le_sum (fun v _ => ?_)
          rw [div_le_one h6n_pos]
          have hle : (∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0) ≤
              6 ^ n := by
            rw [← sum_pow_five_sub_card (V := V)]
            exact Finset.sum_le_sum (fun S _ => by split_ifs <;> [exact le_rfl; exact Nat.zero_le _])
          exact_mod_cast hle
      _ = (a : ℚ) := by simp [hA2_card]
  have hbound_A3 :
      ∑ v ∈ A3,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n < ((n - a : ℕ) : ℚ) / 6 + (m : ℚ) * (1625 / 216) := by
    have heq : ∑ v ∈ A3,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n = ∑ v ∈ A3, ((1 / 6 : ℚ) + bernTail (G.degree v)) := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      exact vertex_bern_weight G v (Finset.mem_filter.mp hv).2
    rw [heq, Finset.sum_add_distrib, Finset.sum_const, hA3_card, nsmul_eq_mul, mul_one_div]

    have hgroup : ∑ v ∈ A3, bernTail (G.degree v) =
        ∑ k ∈ Finset.Ico 3 n,
          ((Finset.univ.filter (fun v : V => G.degree v = k)).card : ℚ) * bernTail k := by
      have hmaps : ∀ v ∈ A3, G.degree v ∈ Finset.Ico 3 n := by
        intro v hv
        exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hv).2, G.degree_lt_card_verts v⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hfilt : A3.filter (fun v => G.degree v = k) = Finset.univ.filter (fun v => G.degree v = k) := by
        ext v; simp only [A3, Finset.mem_filter, Finset.mem_univ, true_and]
        have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hk3, h⟩
      rw [hfilt]
      have hconst : ∀ v ∈ Finset.univ.filter (fun v : V => G.degree v = k),
          bernTail (G.degree v) = bernTail k := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    have hle_m : ∑ k ∈ Finset.Ico 3 n,
        ((Finset.univ.filter (fun v : V => G.degree v = k)).card : ℚ) * bernTail k ≤
        (m : ℚ) * ∑ k ∈ Finset.Ico 3 n, bernTail k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hnn : 0 ≤ bernTail k := by unfold bernTail; positivity
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_deg_eq_le G k) hnn
    have hlt_tail : (m : ℚ) * ∑ k ∈ Finset.Ico 3 n, bernTail k < (m : ℚ) * (1625 / 216) :=
      mul_lt_mul_of_pos_left (sum_bernTail_Ico_lt n) (by exact_mod_cast (by omega : 0 < m))
    linarith

  have hsplit_all :
      ∑ v : V,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n =
      (∑ v ∈ A2,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n) +
      (∑ v ∈ A3,
        ((∑ S : Finset V, if v ∈ bernRepair G S then (5 : ℕ) ^ (n - S.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ n) := by
    have hdisj : Disjoint A2 A3 := by
      rw [Finset.disjoint_left]; intro v h2 h3
      simp only [A2, A3, Finset.mem_filter, Finset.mem_univ, true_and] at h2 h3; omega
    have hunion : A2 ∪ A3 = Finset.univ := by
      ext v; simp only [A2, A3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact le_or_gt (G.degree v) 2
    rw [← Finset.sum_union hdisj, hunion]
  have ha_le_n : a ≤ n := Finset.card_le_univ _
  have hlt_final : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) := by
    have h1 : (gamma2 G : ℚ) < (a : ℚ) + ((n - a : ℕ) : ℚ) / 6 + (m : ℚ) * (1625 / 216) := by
      linarith
    have hna : ((n - a : ℕ) : ℚ) = (n : ℚ) - (a : ℚ) := Nat.cast_sub ha_le_n
    have hn_rat : (n : ℚ) ≤ 4 * (a : ℚ) + 4 * (m : ℚ) * ((q : ℚ) - 2) := by
      have hq2 : (2 : ℕ) ≤ q := by omega
      have hsub : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub hq2
      have hcast : (n : ℚ) ≤ 4 * (a : ℚ) + 4 * (m : ℚ) * ((q - 2 : ℕ) : ℚ) := by exact_mod_cast hn_le
      rw [hsub] at hcast; exact hcast
    have hm_rat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have hq_rat : (19 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have ha_nn : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
    nlinarith
  have hlt_nat : gamma2 G < m * (q + a) := by exact_mod_cast hlt_final
  omega

end WrittenOnTheWall.QuartileTwoDomination.Core
