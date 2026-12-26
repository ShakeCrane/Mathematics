-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteUnbalStrongHall

open SimpleGraph

variable {V : Type*} [DecidableEq V]

private lemma isAcyclic_induce_double_star (G : SimpleGraph V)
    {I₁ I₂ : Finset V} {u v : V}
    (hI₁_ind : ∀ x ∈ I₁, ∀ y ∈ I₁, ¬ G.Adj x y)
    (hI₂_ind : ∀ x ∈ I₂, ∀ y ∈ I₂, ¬ G.Adj x y)
    (hcross : ∀ x ∈ I₁, ∀ y ∈ I₂, ¬ G.Adj x y)
    (hno_v₁ : ∀ x ∈ I₁, ¬ G.Adj v x)
    (hno_u₂ : ∀ y ∈ I₂, ¬ G.Adj u y) :
    (G.induce ((insert u (insert v (I₁ ∪ I₂)) : Finset V) : Set V)).IsAcyclic := by
  intro start c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hidx_eq : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      c.getVert i = c.getVert j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have hidx : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
        c.support.tail[m - 1]'(by simp [Walk.length_support]; omega) = c.getVert m := by
      intro m hm1 hm2
      rw [c.getVert_eq_support_getElem hm2, List.getElem_tail]
      congr 1; omega
    have h := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
      (a₁ := ⟨i - 1, by simp [Walk.length_support]; omega⟩)
      (a₂ := ⟨j - 1, by simp [Walk.length_support]; omega⟩)
      (by dsimp only; rw [hidx i hi1 hi2, hidx j hj1 hj2, heq])
    have := congrArg Fin.val h; dsimp only at this; omega
  have hprev_next_eq : ∀ m (hm : m < c.length),
      let prev := if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
      let next := c.getVert (m + 1)
      prev = next → False := by
    intro m hm prev next hpn
    by_cases h0 : m = 0
    · subst h0; simp only [prev, next, ↓reduceIte] at hpn
      have := hidx_eq (c.length - 1) 1 (by omega) (by omega) (by omega) (by omega) hpn; omega
    · simp only [prev, next, h0, ↓reduceIte] at hpn
      by_cases h1 : m = 1
      · subst h1; have h0eq : c.getVert 0 = c.getVert c.length := by simp
        rw [h0eq] at hpn
        have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) hpn; omega
      · have := hidx_eq (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) hpn; omega
  have hneighbors : ∀ m (hm : m < c.length),
      let prev := if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
      let next := c.getVert (m + 1)
      G.Adj (c.getVert m).1 prev.1 ∧ G.Adj (c.getVert m).1 next.1 := by
    intro m hm prev next
    refine ⟨?_, c.adj_getVert_succ hm⟩
    by_cases h0 : m = 0
    · subst h0; simp only [prev, ↓reduceIte]
      have h := (c.adj_getVert_succ (by omega : c.length - 1 < c.length)).symm
      have hle : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
        rw [show c.length - 1 + 1 = c.length by omega]; simp
      simpa [hle] using h
    · simp only [prev, h0, ↓reduceIte]
      have h := (c.adj_getVert_succ (by omega : m - 1 < c.length)).symm
      have hle : m - 1 + 1 = m := by omega
      simpa [hle] using h
  have hno_I₁ : ∀ m (hm : m < c.length), (c.getVert m).1 ∈ I₁ → False := by
    intro m hm hmI
    let prev := if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
    let next := c.getVert (m + 1)
    have ⟨hp, hn⟩ := hneighbors m hm
    have hpu : prev.1 = u := by
      have hm_mem := prev.2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hm_mem
      rcases hm_mem with h | h | h | h
      · exact h
      · exact (hno_v₁ _ hmI (by rw [h] at hp; exact hp.symm)).elim
      · exact (hI₁_ind _ hmI _ h hp).elim
      · exact (hcross _ hmI _ h hp).elim
    have hnu : next.1 = u := by
      have hm_mem := next.2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hm_mem
      rcases hm_mem with h | h | h | h
      · exact h
      · exact (hno_v₁ _ hmI (by rw [h] at hn; exact hn.symm)).elim
      · exact (hI₁_ind _ hmI _ h hn).elim
      · exact (hcross _ hmI _ h hn).elim
    exact hprev_next_eq m hm (Subtype.ext (hpu.trans hnu.symm))
  have hno_I₂ : ∀ m (hm : m < c.length), (c.getVert m).1 ∈ I₂ → False := by
    intro m hm hmI
    let prev := if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
    let next := c.getVert (m + 1)
    have ⟨hp, hn⟩ := hneighbors m hm
    have hpv : prev.1 = v := by
      have hm_mem := prev.2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hm_mem
      rcases hm_mem with h | h | h | h
      · exact (hno_u₂ _ hmI (by rw [h] at hp; exact hp.symm)).elim
      · exact h
      · exact (hcross _ h _ hmI hp.symm).elim
      · exact (hI₂_ind _ hmI _ h hp).elim
    have hnv : next.1 = v := by
      have hm_mem := next.2
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hm_mem
      rcases hm_mem with h | h | h | h
      · exact (hno_u₂ _ hmI (by rw [h] at hn; exact hn.symm)).elim
      · exact h
      · exact (hcross _ h _ hmI hn.symm).elim
      · exact (hI₂_ind _ hmI _ h hn).elim
    exact hprev_next_eq m hm (Subtype.ext (hpv.trans hnv.symm))
  have hall_uv : ∀ m, m < c.length → (c.getVert m).1 = u ∨ (c.getVert m).1 = v := by
    intro m hm
    have hm_mem := (c.getVert m).2
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hm_mem
    rcases hm_mem with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hno_I₁ m hm h).elim
    · exact (hno_I₂ m hm h).elim
  have h01 := G.ne_of_adj (c.adj_getVert_succ (by omega : 0 < c.length))
  have h12 := G.ne_of_adj (c.adj_getVert_succ (by omega : 1 < c.length))
  have h02 : (c.getVert 0).1 ≠ (c.getVert 2).1 := fun heq => by
    have h0eq : c.getVert 0 = c.getVert c.length := by simp
    have h02' : c.getVert c.length = c.getVert 2 := h0eq.symm.trans (Subtype.ext heq)
    have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) h02'
    omega
  rcases hall_uv 0 (by omega) with h0 | h0 <;>
  rcases hall_uv 1 (by omega) with h1 | h1 <;>
  rcases hall_uv 2 (by omega) with h2 | h2
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h12 (h1.trans h2.symm)
  · exact h02 (h0.trans h2.symm)
  · exact h01 (h0.trans h1.symm)
  · exact h01 (h0.trans h1.symm)

theorem unbal_f_le_k_add_two_strong_hall_A_to_B
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B S : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hS : S ⊂ A)
    (hNB_ne : (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).Nonempty) :
    S.card + 1 ≤ (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).card := by
  let NB : Finset V := B.filter (fun b => ∃ a ∈ S, G.Adj a b)
  obtain ⟨b₀, hb₀NB⟩ := hNB_ne
  have hb₀B : b₀ ∈ B := (Finset.mem_filter.mp hb₀NB).1
  obtain ⟨astar, haA, ha_not_S⟩ := Finset.exists_of_ssubset hS
  let I₂ : Finset V := B \ NB
  have hdisj_I : Disjoint S I₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact Finset.disjoint_left.mp hdisj (hS.subset hz1) (Finset.mem_sdiff.mp hz2).1
  have hacyc : (G.induce ((insert b₀ (insert astar (S ∪ I₂)) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_double_star G
      (fun x hx y hy => hA_ind x (hS.subset hx) y (hS.subset hy))
      (fun x hx y hy => hB_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
      (fun x hx y hy hxy =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hxy⟩))
      (fun x hx => hA_ind astar haA x (hS.subset hx))
      (fun y hy => hB_ind b₀ hb₀B y (Finset.mem_sdiff.mp hy).1)
  have ha_not_u : astar ∉ S ∪ I₂ := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact ha_not_S h1
    · exact Finset.disjoint_left.mp hdisj haA (Finset.mem_sdiff.mp h2).1
  have hb_not_u : b₀ ∉ insert astar (S ∪ I₂) := by
    intro h; rcases Finset.mem_insert.mp h with heq | h'
    · exact Finset.disjoint_left.mp hdisj (heq ▸ haA) hb₀B
    · rcases Finset.mem_union.mp h' with h1 | h2
      · exact Finset.disjoint_left.mp hdisj (hS.subset h1) hb₀B
      · exact (Finset.mem_sdiff.mp h2).2 hb₀NB
  have hle := hf (insert b₀ (insert astar (S ∪ I₂))) hacyc
  rw [Finset.card_insert_of_notMem hb_not_u,
      Finset.card_insert_of_notMem ha_not_u,
      Finset.card_union_of_disjoint hdisj_I] at hle
  have hsd : I₂.card + NB.card = k + 1 := by
    rw [← hB_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change S.card + 1 ≤ NB.card
  omega

theorem unbal_f_le_k_add_two_proper_hall_B_to_A
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B T : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hT : T ⊂ B)
    (hNA_ne : (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).Nonempty) :
    T.card ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card := by
  let NA : Finset V := A.filter (fun a => ∃ b ∈ T, G.Adj a b)
  obtain ⟨a₀, ha₀NA⟩ := hNA_ne
  have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀NA).1
  obtain ⟨bstar, hbB, hb_not_T⟩ := Finset.exists_of_ssubset hT
  let I₂ : Finset V := A \ NA
  have hdisj_I : Disjoint T I₂ := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hz2).1 (hT.subset hz1)
  have hacyc : (G.induce ((insert a₀ (insert bstar (T ∪ I₂)) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_double_star G
      (fun x hx y hy => hB_ind x (hT.subset hx) y (hT.subset hy))
      (fun x hx y hy => hA_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1)
      (fun x hx y hy hxy =>
        (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, x, hx, hxy.symm⟩))
      (fun x hx => hB_ind bstar hbB x (hT.subset hx))
      (fun y hy => hA_ind a₀ ha₀A y (Finset.mem_sdiff.mp hy).1)
  have hb_not_u : bstar ∉ T ∪ I₂ := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact hb_not_T h1
    · exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp h2).1 hbB
  have ha_not_u : a₀ ∉ insert bstar (T ∪ I₂) := by
    intro h; rcases Finset.mem_insert.mp h with heq | h'
    · exact Finset.disjoint_left.mp hdisj ha₀A (heq ▸ hbB)
    · rcases Finset.mem_union.mp h' with h1 | h2
      · exact Finset.disjoint_left.mp hdisj ha₀A (hT.subset h1)
      · exact (Finset.mem_sdiff.mp h2).2 ha₀NA
  have hle := hf (insert a₀ (insert bstar (T ∪ I₂))) hacyc
  rw [Finset.card_insert_of_notMem ha_not_u,
      Finset.card_insert_of_notMem hb_not_u,
      Finset.card_union_of_disjoint hdisj_I] at hle
  have hsd : I₂.card + NA.card = k := by
    rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change T.card ≤ NA.card
  omega

theorem unbal_f_le_k_add_two_pair_union_ge_three_A
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k) (hB_card : B.card = k + 1) (hk : 3 ≤ k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    {a₁ a₂ : V} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hne : a₁ ≠ a₂)
    (hNB_ne : (B.filter (fun b => ∃ a ∈ ({a₁, a₂} : Finset V), G.Adj a b)).Nonempty) :
    3 ≤ (B.filter (fun b => ∃ a ∈ ({a₁, a₂} : Finset V), G.Adj a b)).card := by
  have hsub : ({a₁, a₂} : Finset V) ⊂ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
               · exact ha₁
               · rw [Finset.mem_singleton.mp hx']; exact ha₂,
            fun heq => by
              have hcard := congrArg Finset.card heq
              rw [Finset.card_pair hne, hA_card] at hcard; omega⟩
  have h := unbal_f_le_k_add_two_strong_hall_A_to_B G hdisj hA_ind hB_ind hB_card hf hsub hNB_ne
  rw [Finset.card_pair hne] at h
  exact h

theorem unbal_f_le_k_add_two_delete_any_b_covers_A
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k) (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    {b : V} (hb : b ∈ B)
    (hNA_ne : (A.filter (fun a => ∃ b' ∈ B.erase b, G.Adj a b')).Nonempty) :
    A.filter (fun a => ∃ b' ∈ B.erase b, G.Adj a b') = A := by
  have hhall := unbal_f_le_k_add_two_proper_hall_B_to_A
    G hdisj hA_ind hB_ind hA_card hf (Finset.erase_ssubset hb) hNA_ne
  rw [Finset.card_erase_of_mem hb, hB_card] at hhall
  exact Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)

end ForestCoverBipartiteUnbalStrongHall
