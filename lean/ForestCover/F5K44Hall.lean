-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K44Hall

open SimpleGraph

def EvenIdx : Finset (Fin 8) := {0, 2, 4, 6}
def OddIdx : Finset (Fin 8) := {1, 3, 5, 7}

def GoodEdge (U W : Finset (Fin 8)) (i : Fin 8) : Prop :=
  (i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)

instance (U W : Finset (Fin 8)) (i : Fin 8) : Decidable (GoodEdge U W i) :=
  inferInstanceAs (Decidable ((i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)))

def edgeSet (U W : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter (GoodEdge U W)

def Valid0 (S : Finset (Fin 8)) : Prop :=
  1 ≤ (S ∩ EvenIdx).card ∧ 1 ≤ (S ∩ OddIdx).card ∧ 4 ≤ S.card ∧
  ((S ∩ EvenIdx).card = 1 → (S ∩ OddIdx).card = 4) ∧
  ((S ∩ OddIdx).card = 1 → (S ∩ EvenIdx).card = 4)

def D22Valid (S : Finset (Fin 8)) : Prop :=
  (S ∩ EvenIdx).card = 2 ∧ (S ∩ OddIdx).card = 2

def Q3Valid (S : Finset (Fin 8)) : Prop :=
  2 ≤ (S ∩ EvenIdx).card ∧ 2 ≤ (S ∩ OddIdx).card ∧ 5 ≤ S.card

def Ge6Valid (S : Finset (Fin 8)) : Prop :=
  Q3Valid S ∧ ((S ∩ EvenIdx).card = 4 ∨ (S ∩ OddIdx).card = 4 ∨
    (3 ≤ (S ∩ EvenIdx).card ∧ 3 ≤ (S ∩ OddIdx).card))

private lemma even_union_odd : EvenIdx ∪ OddIdx = Finset.univ := by decide
private lemma even_disj_odd : Disjoint EvenIdx OddIdx := by decide
private lemma card_even : EvenIdx.card = 4 := by decide
private lemma card_odd : OddIdx.card = 4 := by decide

lemma card_eq_parts (S : Finset (Fin 8)) :
    S.card = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := by
  have hun : (S ∩ EvenIdx) ∪ (S ∩ OddIdx) = S := by
    rw [← Finset.inter_union_distrib_left, even_union_odd, Finset.inter_univ]
  have hd : Disjoint (S ∩ EvenIdx) (S ∩ OddIdx) :=
    even_disj_odd.mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card = ((S ∩ EvenIdx) ∪ (S ∩ OddIdx)).card := by rw [hun]
    _ = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := Finset.card_union_of_disjoint hd

lemma valid0_trichotomy {S : Finset (Fin 8)} (h : Valid0 S) :
    ((S ∩ EvenIdx).card = 1 ∧ (S ∩ OddIdx).card = 4) ∨
    ((S ∩ OddIdx).card = 1 ∧ (S ∩ EvenIdx).card = 4) ∨
    D22Valid S ∨
    Q3Valid S := by
  obtain ⟨hE, hO, h4, h1E, h1O⟩ := h
  have hc := card_eq_parts S
  by_cases he1 : (S ∩ EvenIdx).card = 1
  · exact Or.inl ⟨he1, h1E he1⟩
  · by_cases ho1 : (S ∩ OddIdx).card = 1
    · exact Or.inr (Or.inl ⟨ho1, h1O ho1⟩)
    · by_cases hd : (S ∩ EvenIdx).card = 2 ∧ (S ∩ OddIdx).card = 2
      · exact Or.inr (Or.inr (Or.inl hd))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

lemma subset_of_inter_card_four {S T : Finset (Fin 8)} (hT : T.card = 4)
    (h : (S ∩ T).card = 4) : T ⊆ S := by
  have heq : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  rw [← heq]; exact Finset.inter_subset_left

private lemma edgeSet_comm (U W : Finset (Fin 8)) : edgeSet U W = edgeSet W U := by
  ext i; simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge]; tauto

theorem exists_inj_of_hall_le_four_exact {α : Type*} [DecidableEq α]
    {k : ℕ} (hk : k ≤ 4) (E : Fin k → Finset α)
    (hE1 : ∀ j : Fin k, 1 ≤ (E j).card)
    (hE2 : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → 2 ≤ (E j₁ ∪ E j₂).card)
    (hE3 : ∀ j₁ j₂ j₃ : Fin k, j₁ ≠ j₂ → j₁ ≠ j₃ → j₂ ≠ j₃ →
      3 ≤ (E j₁ ∪ E j₂ ∪ E j₃).card)
    (hE4 : ∀ j₁ j₂ j₃ j₄ : Fin k,
      j₁ ≠ j₂ → j₁ ≠ j₃ → j₁ ≠ j₄ → j₂ ≠ j₃ → j₂ ≠ j₄ → j₃ ≠ j₄ →
      4 ≤ (E j₁ ∪ E j₂ ∪ E j₃ ∪ E j₄).card) :
    ∃ σ : Fin k → α, Function.Injective σ ∧ ∀ j : Fin k, σ j ∈ E j := by
  have hhall : ∀ s : Finset (Fin k), s.card ≤ (s.biUnion E).card := by
    intro s
    have hsc : s.card ≤ 4 := le_trans (Finset.card_le_univ s) (by simpa using hk)
    interval_cases hs : s.card
    · omega
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs
      simpa using hE1 j
    · obtain ⟨j₁, j₂, h12, rfl⟩ := Finset.card_eq_two.mp hs
      simpa [Finset.biUnion_insert] using hE2 j₁ j₂ h12
    · obtain ⟨j₁, j₂, j₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hs
      have := hE3 j₁ j₂ j₃ h12 h13 h23
      simpa [Finset.biUnion_insert, Finset.union_assoc] using this
    · have huniv_c : (Finset.univ : Finset (Fin k)).card = 4 := by
        simp; have := Finset.card_le_univ s; simp at this; omega
      have hk4 : k = 4 := by simpa using huniv_c
      subst hk4
      have hseq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
      have h4 := hE4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rw [hseq]
      have hbu : (Finset.univ : Finset (Fin 4)).biUnion E = E 0 ∪ E 1 ∪ E 2 ∪ E 3 := by
        ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨j, hj⟩; fin_cases j <;> tauto
        · intro h; rcases h with ((h | h) | h) | h
          · exact ⟨0, h⟩
          · exact ⟨1, h⟩
          · exact ⟨2, h⟩
          · exact ⟨3, h⟩
      rwa [hbu]
  exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hhall

private lemma pred_odd_of_even {e : Fin 8} (he : e ∈ EvenIdx) : e - 1 ∈ OddIdx := by
  fin_cases e <;> (simp_all [EvenIdx, OddIdx]; try decide)
private lemma succ_odd_of_even {e : Fin 8} (he : e ∈ EvenIdx) : e + 1 ∈ OddIdx := by
  fin_cases e <;> simp_all [EvenIdx, OddIdx]
private lemma pred_even_of_odd {o : Fin 8} (ho : o ∈ OddIdx) : o - 1 ∈ EvenIdx := by
  fin_cases o <;> simp_all [EvenIdx, OddIdx]
private lemma succ_even_of_odd {o : Fin 8} (ho : o ∈ OddIdx) : o + 1 ∈ EvenIdx := by
  fin_cases o <;> simp_all [EvenIdx, OddIdx]

private lemma card_nbr_even_ge_three {S : Finset (Fin 8)} (hsub : S ⊆ EvenIdx) (hc : 2 ≤ S.card) :
    3 ≤ (OddIdx.filter fun o => (o - 1) ∈ S ∨ (o + 1) ∈ S).card := by
  have h1 : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by
    have := Finset.card_le_card hsub; rw [card_even] at this; omega
  rcases h1 with h2 | h3 | h4
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
    have ha : a ∈ EvenIdx := hsub (by simp)
    have hb : b ∈ EvenIdx := hsub (by simp)
    fin_cases a <;> fin_cases b <;> simp_all [EvenIdx, OddIdx] <;> decide
  · have hno : ∀ o ∈ OddIdx, (o - 1) ∈ S ∨ (o + 1) ∈ S := by
      intro o ho; by_contra h; push Not at h
      have hsub' : S ⊆ EvenIdx \ {o - 1, o + 1} := fun x hx =>
        Finset.mem_sdiff.mpr ⟨hsub hx, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun he => h.1 (he ▸ hx), fun he => h.2 (he ▸ hx)⟩⟩
      have hc' := Finset.card_le_card hsub'
      have hd : (EvenIdx \ {o - 1, o + 1}).card = 2 := by fin_cases o <;> simp_all [OddIdx] <;> decide
      omega
    rw [Finset.filter_true_of_mem hno, card_odd]; omega
  · have hseq : S = EvenIdx := Finset.eq_of_subset_of_card_le hsub (by rw [card_even]; omega)
    subst hseq; decide

private lemma card_edgeSet_ge_two_of_odd_sub {U W : Finset (Fin 8)}
    (hU : OddIdx ⊆ U) (hW : 1 ≤ (W ∩ EvenIdx).card) : 2 ≤ (edgeSet U W).card := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (W ∩ EvenIdx).card)
  obtain ⟨heW, heE⟩ := Finset.mem_inter.mp he
  have h1 : e - 1 ∈ edgeSet U W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hU (pred_odd_of_even heE), by simpa using heW⟩⟩
  have h2 : e ∈ edgeSet U W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hU (succ_odd_of_even heE), heW⟩⟩
  have hne : e - 1 ≠ e := by fin_cases e <;> decide
  calc 2 = ({e - 1, e} : Finset (Fin 8)).card := (Finset.card_pair hne).symm
    _ ≤ (edgeSet U W).card := Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)

private lemma card_edgeSet_ge_two_of_even_sub {U W : Finset (Fin 8)}
    (hU : EvenIdx ⊆ U) (hW : 1 ≤ (W ∩ OddIdx).card) : 2 ≤ (edgeSet U W).card := by
  obtain ⟨o, ho⟩ := Finset.card_pos.mp (by omega : 0 < (W ∩ OddIdx).card)
  obtain ⟨hoW, hoO⟩ := Finset.mem_inter.mp ho
  have h1 : o - 1 ∈ edgeSet U W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hU (pred_even_of_odd hoO), by simpa using hoW⟩⟩
  have h2 : o ∈ edgeSet U W :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hU (succ_even_of_odd hoO), hoW⟩⟩
  have hne : o - 1 ≠ o := by fin_cases o <;> decide
  calc 2 = ({o - 1, o} : Finset (Fin 8)).card := (Finset.card_pair hne).symm
    _ ≤ (edgeSet U W).card := Finset.card_le_card (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption)

private lemma card_inc_edges_even_two {a b : Fin 8} (ha : a ∈ EvenIdx) (hb : b ∈ EvenIdx)
    (hab : a ≠ b) : 3 ≤ ({a - 1, a, b - 1, b} : Finset (Fin 8)).card := by
  fin_cases a <;> fin_cases b <;> simp_all [EvenIdx] <;> decide

private lemma card_inc_edges_odd_two {a b : Fin 8} (ha : a ∈ OddIdx) (hb : b ∈ OddIdx)
    (hab : a ≠ b) : 3 ≤ ({a - 1, a, b - 1, b} : Finset (Fin 8)).card := by
  fin_cases a <;> fin_cases b <;> simp_all [OddIdx]

private lemma card_edgeSet_ge_three_of_even_sub {U W : Finset (Fin 8)}
    (hU : EvenIdx ⊆ U) (hW : 2 ≤ (W ∩ OddIdx).card) : 3 ≤ (edgeSet U W).card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ OddIdx).card)
  obtain ⟨haW, haO⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbW, hbO⟩ := Finset.mem_inter.mp hb
  refine le_trans (card_inc_edges_odd_two haO hbO hab) (Finset.card_le_card ?_)
  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hU (pred_even_of_odd haO), by simpa using haW⟩
  · exact Or.inr ⟨hU (succ_even_of_odd haO), haW⟩
  · exact Or.inl ⟨hU (pred_even_of_odd hbO), by simpa using hbW⟩
  · exact Or.inr ⟨hU (succ_even_of_odd hbO), hbW⟩

private lemma card_edgeSet_ge_three_of_odd_sub {U W : Finset (Fin 8)}
    (hU : OddIdx ⊆ U) (hW : 2 ≤ (W ∩ EvenIdx).card) : 3 ≤ (edgeSet U W).card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ EvenIdx).card)
  obtain ⟨haW, haE⟩ := Finset.mem_inter.mp ha
  obtain ⟨hbW, hbE⟩ := Finset.mem_inter.mp hb
  refine le_trans (card_inc_edges_even_two haE hbE hab) (Finset.card_le_card ?_)
  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨hU (pred_odd_of_even haE), by simpa using haW⟩
  · exact Or.inr ⟨hU (succ_odd_of_even haE), haW⟩
  · exact Or.inl ⟨hU (pred_odd_of_even hbE), by simpa using hbW⟩
  · exact Or.inr ⟨hU (succ_odd_of_even hbE), hbW⟩

private lemma card_edgeSet_ge_one_of_two_two {U W : Finset (Fin 8)}
    (hUE : 2 ≤ (U ∩ EvenIdx).card) (hWO : 2 ≤ (W ∩ OddIdx).card) :
    1 ≤ (edgeSet U W).card := by
  have hnb := card_nbr_even_ge_three (Finset.inter_subset_right : U ∩ EvenIdx ⊆ EvenIdx) hUE
  have hsub1 : (OddIdx.filter fun o => (o - 1) ∈ U ∩ EvenIdx ∨ (o + 1) ∈ U ∩ EvenIdx) ⊆ OddIdx :=
    Finset.filter_subset _ _
  have hinter_pos : 0 < ((OddIdx.filter fun o => (o - 1) ∈ U ∩ EvenIdx ∨ (o + 1) ∈ U ∩ EvenIdx) ∩ (W ∩ OddIdx)).card := by
    have hu := Finset.card_union_add_card_inter
      (OddIdx.filter fun o => (o - 1) ∈ U ∩ EvenIdx ∨ (o + 1) ∈ U ∩ EvenIdx) (W ∩ OddIdx)
    have hle := Finset.card_le_card (Finset.union_subset hsub1 (Finset.inter_subset_right (s₁ := W) (s₂ := OddIdx)))
    rw [card_odd] at hle; omega
  obtain ⟨o, ho⟩ := Finset.card_pos.mp hinter_pos
  obtain ⟨ho1, ho2⟩ := Finset.mem_inter.mp ho
  have hoW : o ∈ W := (Finset.mem_inter.mp ho2).1
  rcases (Finset.mem_filter.mp ho1).2 with hpred | hsucc
  · exact Finset.card_pos.mpr ⟨o - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inl ⟨(Finset.mem_inter.mp hpred).1, by simpa using hoW⟩⟩⟩
  · exact Finset.card_pos.mpr ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Or.inr ⟨(Finset.mem_inter.mp hsucc).1, hoW⟩⟩⟩

theorem valid0_good_edges_ge_one {U W : Finset (Fin 8)} (hU : Valid0 U) (hW : Valid0 W) :
    1 ≤ (edgeSet U W).card := by
  rcases valid0_trichotomy hU with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hUd | hUq
  · have := card_edgeSet_ge_two_of_odd_sub (subset_of_inter_card_four card_odd hO4) hW.1; omega
  · have := card_edgeSet_ge_two_of_even_sub (subset_of_inter_card_four card_even hE4) hW.2.1; omega
  · rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
    · rw [edgeSet_comm]
      have := card_edgeSet_ge_two_of_odd_sub (subset_of_inter_card_four card_odd hO4) hU.1; omega
    · rw [edgeSet_comm]
      have := card_edgeSet_ge_two_of_even_sub (subset_of_inter_card_four card_even hE4) hU.2.1; omega
    · exact card_edgeSet_ge_one_of_two_two (by rw [hUd.1]) (by rw [hWd.2])
    · exact card_edgeSet_ge_one_of_two_two (by rw [hUd.1]) hWq.2.1
  · rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
    · rw [edgeSet_comm]
      have := card_edgeSet_ge_two_of_odd_sub (subset_of_inter_card_four card_odd hO4) hU.1; omega
    · rw [edgeSet_comm]
      have := card_edgeSet_ge_two_of_even_sub (subset_of_inter_card_four card_even hE4) hU.2.1; omega
    · exact card_edgeSet_ge_one_of_two_two hUq.1 (by rw [hWd.2])
    · exact card_edgeSet_ge_one_of_two_two hUq.1 hWq.2.1

private lemma avoid_edge_of_same_parity_even (i0 a b : Fin 8)
    (ha : a ∈ EvenIdx) (hb : b ∈ EvenIdx) (hab : a ≠ b) :
    (a ≠ i0 ∧ a - 1 ≠ i0) ∨ (b ≠ i0 ∧ b - 1 ≠ i0) := by
  by_cases h : a ≠ i0 ∧ a - 1 ≠ i0
  · exact Or.inl h
  · right
    have h1 : a = i0 ∨ a = i0 + 1 := by
      by_cases ha0 : a = i0
      · exact Or.inl ha0
      · right; have : a - 1 = i0 := by tauto
        rw [← this]; simp
    have hne : b ≠ i0 ∧ b ≠ i0 + 1 := by
      rcases h1 with rfl | rfl
      · exact ⟨hab.symm, fun hb1 => by
          have : b ∈ OddIdx := hb1 ▸ succ_odd_of_even ha
          exact Finset.disjoint_left.mp even_disj_odd hb this⟩
      · exact ⟨fun hb0 => by
          have : i0 + 1 ∈ OddIdx := by
            have := succ_odd_of_even (hb0 ▸ hb); simpa using this
          exact Finset.disjoint_left.mp even_disj_odd ha this, hab.symm⟩
    exact ⟨hne.1, fun hb2 => hne.2 (by rw [← hb2]; simp)⟩

private lemma avoid_edge_of_same_parity_odd (i0 a b : Fin 8)
    (ha : a ∈ OddIdx) (hb : b ∈ OddIdx) (hab : a ≠ b) :
    (a ≠ i0 ∧ a - 1 ≠ i0) ∨ (b ≠ i0 ∧ b - 1 ≠ i0) := by
  by_cases h : a ≠ i0 ∧ a - 1 ≠ i0
  · exact Or.inl h
  · right
    have h1 : a = i0 ∨ a = i0 + 1 := by
      by_cases ha0 : a = i0
      · exact Or.inl ha0
      · right; have : a - 1 = i0 := by tauto
        rw [← this]; simp
    have hne : b ≠ i0 ∧ b ≠ i0 + 1 := by
      rcases h1 with rfl | rfl
      · exact ⟨hab.symm, fun hb1 => by
          have : b ∈ EvenIdx := hb1 ▸ succ_even_of_odd ha
          exact Finset.disjoint_left.mp even_disj_odd this hb⟩
      · exact ⟨fun hb0 => by
          have : i0 + 1 ∈ EvenIdx := by
            have := succ_even_of_odd (hb0 ▸ hb); simpa using this
          exact Finset.disjoint_left.mp even_disj_odd this ha, hab.symm⟩
    exact ⟨hne.1, fun hb2 => hne.2 (by rw [← hb2]; simp)⟩

private lemma q3_ge_two_of_parts {U W : Finset (Fin 8)}
    (hU : Q3Valid U) (hWE : 2 ≤ (W ∩ EvenIdx).card) (hWO : 2 ≤ (W ∩ OddIdx).card) :
    2 ≤ (edgeSet U W).card := by
  by_contra hlt
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin 8, edgeSet U W ⊆ {i0} := by
    by_cases hz : (edgeSet U W).card = 0
    · exact ⟨0, by simp [Finset.card_eq_zero.mp hz]⟩
    · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp (by omega : (edgeSet U W).card = 1)
      exact ⟨i0, by rw [hi0]⟩
  have hno : ∀ i : Fin 8, i ≠ i0 → ¬ (i ∈ U ∧ i + 1 ∈ W) ∧ ¬ (i + 1 ∈ U ∧ i ∈ W) := fun i hi =>
    ⟨fun h => hi (Finset.mem_singleton.mp (hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩))),
     fun h => hi (Finset.mem_singleton.mp (hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h⟩)))⟩
  have h3 : 3 ≤ (U ∩ EvenIdx).card ∨ 3 ≤ (U ∩ OddIdx).card := by
    have := card_eq_parts U; have := hU.1; have := hU.2.1; have := hU.2.2; omega
  rcases h3 with hUE3 | hUO3
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ OddIdx).card)
    obtain ⟨haW, haO⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbW, hbO⟩ := Finset.mem_inter.mp hb
    obtain ⟨o, hoW, hoO, ho_ne1, ho_ne2⟩ : ∃ o : Fin 8, o ∈ W ∧ o ∈ OddIdx ∧ o ≠ i0 ∧ o - 1 ≠ i0 := by
      rcases avoid_edge_of_same_parity_odd i0 a b haO hbO hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, haW, haO, h1, h2⟩
      · exact ⟨b, hbW, hbO, h1, h2⟩
    have hhit : (o - 1) ∈ U ∨ (o + 1) ∈ U := by
      by_contra hh; push Not at hh
      have hsub : U ∩ EvenIdx ⊆ EvenIdx \ {o - 1, o + 1} := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                 fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
      have hc := Finset.card_le_card hsub
      have hd : (EvenIdx \ {o - 1, o + 1}).card = 2 := by fin_cases o <;> simp_all [OddIdx] <;> decide
      omega
    rcases hhit with hp | hs
    · exact (hno (o - 1) ho_ne2).1 ⟨hp, by simpa using hoW⟩
    · exact (hno o ho_ne1).2 ⟨hs, hoW⟩
  · obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ EvenIdx).card)
    obtain ⟨haW, haE⟩ := Finset.mem_inter.mp ha
    obtain ⟨hbW, hbE⟩ := Finset.mem_inter.mp hb
    obtain ⟨e, heW, heE, he_ne1, he_ne2⟩ : ∃ e : Fin 8, e ∈ W ∧ e ∈ EvenIdx ∧ e ≠ i0 ∧ e - 1 ≠ i0 := by
      rcases avoid_edge_of_same_parity_even i0 a b haE hbE hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, haW, haE, h1, h2⟩
      · exact ⟨b, hbW, hbE, h1, h2⟩
    have hhit : (e - 1) ∈ U ∨ (e + 1) ∈ U := by
      by_contra hh; push Not at hh
      have hsub : U ∩ OddIdx ⊆ OddIdx \ {e - 1, e + 1} := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                 fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
      have hc := Finset.card_le_card hsub
      have hd : (OddIdx \ {e - 1, e + 1}).card = 2 := by fin_cases e <;> simp_all [EvenIdx] <;> decide
      omega
    rcases hhit with hp | hs
    · exact (hno (e - 1) he_ne2).1 ⟨hp, by simpa using heW⟩
    · exact (hno e he_ne1).2 ⟨hs, heW⟩

theorem q3_good_edges_ge_two {U W : Finset (Fin 8)} (hU : Q3Valid U) (hW : Valid0 W) :
    2 ≤ (edgeSet U W).card := by
  rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
  · rw [edgeSet_comm]
    exact card_edgeSet_ge_two_of_odd_sub (subset_of_inter_card_four card_odd hO4) (by have := hU.1; omega)
  · rw [edgeSet_comm]
    exact card_edgeSet_ge_two_of_even_sub (subset_of_inter_card_four card_even hE4) (by have := hU.2.1; omega)
  · exact q3_ge_two_of_parts hU (by rw [hWd.1]) (by rw [hWd.2])
  · exact q3_ge_two_of_parts hU hWq.1 hWq.2.1

private lemma card_nbr_two_edges_ge_three (i1 i2 : Fin 8)
    (h1 : i1 ≠ i2) (h2 : i1 + 1 ≠ i2) (h3 : i2 + 1 ≠ i1) :
    3 ≤ ({i1 - 1, i1 + 2, i2 - 1, i2 + 2} : Finset (Fin 8)).card := by
  fin_cases i1 <;> fin_cases i2 <;> simp_all <;> decide

private lemma fin8_add_one_add_one (x : Fin 8) : x + 1 + 1 = x + 2 := by
  fin_cases x <;> decide

theorem ge6_good_edges_ge_three {U W : Finset (Fin 8)} (hU : Ge6Valid U) (hW : Valid0 W) :
    3 ≤ (edgeSet U W).card := by
  rcases hU.2 with hUE4 | hUO4 | ⟨hUE3, hUO3⟩
  · have hEs : EvenIdx ⊆ U := subset_of_inter_card_four card_even hUE4
    rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
    · exact card_edgeSet_ge_three_of_even_sub hEs (by rw [hO4]; omega)
    · rw [edgeSet_comm]
      exact card_edgeSet_ge_three_of_even_sub (subset_of_inter_card_four card_even hE4) hU.1.2.1
    · exact card_edgeSet_ge_three_of_even_sub hEs (by rw [hWd.2])
    · exact card_edgeSet_ge_three_of_even_sub hEs hWq.2.1
  · have hOs : OddIdx ⊆ U := subset_of_inter_card_four card_odd hUO4
    rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
    · rw [edgeSet_comm]
      exact card_edgeSet_ge_three_of_odd_sub (subset_of_inter_card_four card_odd hO4) hU.1.1
    · exact card_edgeSet_ge_three_of_odd_sub hOs (by rw [hE4]; omega)
    · exact card_edgeSet_ge_three_of_odd_sub hOs (by rw [hWd.1])
    · exact card_edgeSet_ge_three_of_odd_sub hOs hWq.1
  · rcases valid0_trichotomy hW with ⟨_, hO4⟩ | ⟨_, hE4⟩ | hWd | hWq
    · rw [edgeSet_comm]
      exact card_edgeSet_ge_three_of_odd_sub (subset_of_inter_card_four card_odd hO4) (by omega)
    · rw [edgeSet_comm]
      exact card_edgeSet_ge_three_of_even_sub (subset_of_inter_card_four card_even hE4) (by omega)
    ·

      by_contra hlt
      obtain ⟨i1, i2, hi12, hsub⟩ : ∃ i1 i2 : Fin 8, i1 ≠ i2 ∧ edgeSet U W ⊆ {i1, i2} := by
        have hle2 : (edgeSet U W).card ≤ 2 := by omega
        by_cases h0 : (edgeSet U W).card = 0
        · exact ⟨0, 1, by decide, by simp [Finset.card_eq_zero.mp h0]⟩
        by_cases h1 : (edgeSet U W).card = 1
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
          exact ⟨x, x + 1, by fin_cases x <;> decide, by rw [hx]; intro z hz; simp_all⟩
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (by omega : (edgeSet U W).card = 2)
          exact ⟨x, y, hxy, by rw [hxy_eq]⟩

      have hW_cov : W ⊆ {i1, i1 + 1, i2, i2 + 1} := by
        intro w hw
        by_contra hnw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnw
        have hnot1 : w - 1 ≠ i1 ∧ w - 1 ≠ i2 := by
          constructor
          · intro he; have hw1 : w = i1 + 1 := by rw [← he]; simp
            exact hnw.2.1 hw1
          · intro he; have hw2 : w = i2 + 1 := by rw [← he]; simp
            exact hnw.2.2.2 hw2
        have hnot2 : w ≠ i1 ∧ w ≠ i2 := ⟨hnw.1, hnw.2.2.1⟩
        have hhit : (w - 1) ∈ U ∨ (w + 1) ∈ U := by
          by_cases hwE : w ∈ EvenIdx
          · by_contra hh; push Not at hh
            have hs : U ∩ OddIdx ⊆ OddIdx \ {w - 1, w + 1} := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                       fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
            have hc := Finset.card_le_card hs
            have hd : (OddIdx \ {w - 1, w + 1}).card = 2 := by fin_cases w <;> simp_all [EvenIdx] <;> decide
            omega
          · have hwO : w ∈ OddIdx := by fin_cases w <;> simp_all [EvenIdx, OddIdx] <;> decide
            by_contra hh; push Not at hh
            have hs : U ∩ EvenIdx ⊆ EvenIdx \ {w - 1, w + 1} := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                       fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
            have hc := Finset.card_le_card hs
            have hd : (EvenIdx \ {w - 1, w + 1}).card = 2 := by fin_cases w <;> simp_all [OddIdx] <;> decide
            omega
        rcases hhit with hp | hs
        · have hm : w - 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hp, by simpa using hw⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h <;> tauto
        · have hm : w ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hs, hw⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h <;> tauto
      have hW_eq : W = {i1, i1 + 1, i2, i2 + 1} := by
        refine Finset.eq_of_subset_of_card_le hW_cov ?_
        have h4 : ({i1, i1 + 1, i2, i2 + 1} : Finset (Fin 8)).card ≤ 4 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
        have hW4 : 4 ≤ W.card := by
          have := card_eq_parts W; have := hWd.1; have := hWd.2; omega
        omega
      have hdisj_e : i1 + 1 ≠ i2 ∧ i2 + 1 ≠ i1 := by
        have hW4 : W.card = 4 := by
          have := card_eq_parts W; have := hWd.1; have := hWd.2; omega
        rw [hW_eq] at hW4
        constructor
        · intro heq; subst heq
          have h3 : ({i1, i1 + 1, i1 + 1, i1 + 1 + 1} : Finset (Fin 8)).card ≤ 3 := by
            have : ({i1, i1 + 1, i1 + 1, i1 + 1 + 1} : Finset (Fin 8)) = {i1, i1 + 1, i1 + 1 + 1} := by
              ext z; simp
            rw [this]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
          omega
        · intro heq; subst heq
          have h3 : ({i2 + 1, i2 + 1 + 1, i2, i2 + 1} : Finset (Fin 8)).card ≤ 3 := by
            have : ({i2 + 1, i2 + 1 + 1, i2, i2 + 1} : Finset (Fin 8)) = {i2 + 1, i2 + 1 + 1, i2} := by
              ext z; simp; tauto
            rw [this]
            exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
              (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))
          omega
      have hmiss : ({i1 - 1, i1 + 2, i2 - 1, i2 + 2} : Finset (Fin 8)) ⊆ Finset.univ \ U := by
        intro z hz; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzU => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · have hm : i1 - 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hzU, by rw [hW_eq]; simp⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact (by fin_cases i1 <;> decide : i1 - 1 ≠ i1) h
          · exact hdisj_e.2 (by rw [← h]; simp)
        · have hm : i1 + 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by rw [fin8_add_one_add_one]; exact hzU, by rw [hW_eq]; simp⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact (by fin_cases i1 <;> decide : i1 + 1 ≠ i1) h
          · exact hdisj_e.1 h
        · have hm : i2 - 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hzU, by rw [hW_eq]; simp⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact hdisj_e.1 (by rw [← h]; simp)
          · exact (by fin_cases i2 <;> decide : i2 - 1 ≠ i2) h
        · have hm : i2 + 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨by rw [fin8_add_one_add_one]; exact hzU, by rw [hW_eq]; simp⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h
          · exact hdisj_e.2 h
          · exact (by fin_cases i2 <;> decide : i2 + 1 ≠ i2) h
      have hcard_miss : 3 ≤ ({i1 - 1, i1 + 2, i2 - 1, i2 + 2} : Finset (Fin 8)).card :=
        card_nbr_two_edges_ge_three i1 i2 hi12 hdisj_e.1 hdisj_e.2
      have hU_le : U.card ≤ 5 := by
        have h1 := Finset.card_le_card hmiss
        have h2 : (Finset.univ \ U).card = 8 - U.card := by
          rw [Finset.card_sdiff]; simp
        omega
      have hU6 : 6 ≤ U.card := by have := card_eq_parts U; omega
      omega
    ·
      by_contra hlt
      obtain ⟨i1, i2, hi12, hsub⟩ : ∃ i1 i2 : Fin 8, i1 ≠ i2 ∧ edgeSet U W ⊆ {i1, i2} := by
        by_cases h0 : (edgeSet U W).card = 0
        · exact ⟨0, 1, by decide, by simp [Finset.card_eq_zero.mp h0]⟩
        by_cases h1 : (edgeSet U W).card = 1
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
          exact ⟨x, x + 1, by fin_cases x <;> decide, by rw [hx]; intro z hz; simp_all⟩
        · obtain ⟨x, y, hxy, hxy_eq⟩ := Finset.card_eq_two.mp (by omega : (edgeSet U W).card = 2)
          exact ⟨x, y, hxy, by rw [hxy_eq]⟩
      have hW_cov : W ⊆ {i1, i1 + 1, i2, i2 + 1} := by
        intro w hw
        by_contra hnw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnw
        have hnot1 : w - 1 ≠ i1 ∧ w - 1 ≠ i2 := by
          constructor
          · intro he; have hw1 : w = i1 + 1 := by rw [← he]; simp
            exact hnw.2.1 hw1
          · intro he; have hw2 : w = i2 + 1 := by rw [← he]; simp
            exact hnw.2.2.2 hw2
        have hnot2 : w ≠ i1 ∧ w ≠ i2 := ⟨hnw.1, hnw.2.2.1⟩
        have hhit : (w - 1) ∈ U ∨ (w + 1) ∈ U := by
          by_cases hwE : w ∈ EvenIdx
          · by_contra hh; push Not at hh
            have hs : U ∩ OddIdx ⊆ OddIdx \ {w - 1, w + 1} := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                       fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
            have hc := Finset.card_le_card hs
            have hd : (OddIdx \ {w - 1, w + 1}).card = 2 := by fin_cases w <;> simp_all [EvenIdx] <;> decide
            omega
          · have hwO : w ∈ OddIdx := by fin_cases w <;> simp_all [EvenIdx, OddIdx] <;> decide
            by_contra hh; push Not at hh
            have hs : U ∩ EvenIdx ⊆ EvenIdx \ {w - 1, w + 1} := fun x hx =>
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, by
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨fun h => hh.1 (h ▸ (Finset.mem_inter.mp hx).1),
                       fun h => hh.2 (h ▸ (Finset.mem_inter.mp hx).1)⟩⟩
            have hc := Finset.card_le_card hs
            have hd : (EvenIdx \ {w - 1, w + 1}).card = 2 := by fin_cases w <;> simp_all [OddIdx] <;> decide
            omega
        rcases hhit with hp | hs
        · have hm : w - 1 ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hp, by simpa using hw⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h <;> tauto
        · have hm : w ∈ edgeSet U W :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hs, hw⟩⟩
          have := hsub hm; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with h | h <;> tauto
      have h4 : ({i1, i1 + 1, i2, i2 + 1} : Finset (Fin 8)).card ≤ 4 :=
        le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
          (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
            (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
      have := Finset.card_le_card hW_cov
      have := hWq.2.2
      omega
