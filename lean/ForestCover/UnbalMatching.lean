-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteUnbalMatching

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

private lemma strong_hall_A (G : SimpleGraph V) [DecidableRel G.Adj]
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

private lemma proper_hall_B (G : SimpleGraph V) [DecidableRel G.Adj]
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

theorem unbal_f_le_k_add_two_delete_any_b_has_matching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hB_ne : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b)
    {bstar : V} (hbstar : bstar ∈ B) :
    ∃ m : V → V,
      Set.InjOn m (B.erase bstar : Set V) ∧
      (∀ b ∈ B.erase bstar, m b ∈ A ∧ G.Adj b (m b)) := by
  let t : V → Finset V := fun b => A.filter (fun a => G.Adj a b)
  have hhall : ∀ s : Finset (B.erase bstar), s.card ≤ (s.biUnion (fun b => t b.1)).card := by
    intro s
    by_cases hs : s.Nonempty
    · let T : Finset V := s.image Subtype.val
      have hT_sub : T ⊆ B.erase bstar := by
        intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hy
      have hT_ssub : T ⊂ B := lt_of_le_of_lt hT_sub (Finset.erase_ssubset hbstar)
      have hbi_eq : s.biUnion (fun b => t b.1) = A.filter (fun a => ∃ b ∈ T, G.Adj a b) := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_filter, t, T, Finset.mem_image]
        constructor
        · rintro ⟨⟨b, hb⟩, hbs, haA, hab⟩
          exact ⟨haA, b, ⟨⟨b, hb⟩, hbs, rfl⟩, hab⟩
        · rintro ⟨haA, b, ⟨⟨b', hb'⟩, hb's, rfl⟩, hab⟩
          exact ⟨⟨b', hb'⟩, hb's, haA, hab⟩
      have hNA_ne : (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).Nonempty := by
        obtain ⟨⟨b, hb⟩, hbs⟩ := hs
        obtain ⟨a, haA, hab⟩ := hB_ne b (Finset.mem_of_mem_erase hb)
        exact ⟨a, Finset.mem_filter.mpr ⟨haA, b, Finset.mem_image.mpr ⟨⟨b, hb⟩, hbs, rfl⟩, hab⟩⟩
      rw [hbi_eq]
      have hcard_eq : T.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      rw [← hcard_eq]
      exact proper_hall_B G hdisj hA_ind hB_ind hA_card hf hT_ssub hNA_ne
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun b : B.erase bstar => t b.1)).mp hhall
  refine ⟨fun b => if h : b ∈ B.erase bstar then f ⟨b, h⟩ else b, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hfinj hxy)
  · intro b hb
    simp only [hb, ↓reduceDIte]
    have hmem := Finset.mem_filter.mp (hfmem ⟨b, hb⟩)
    exact ⟨hmem.1, hmem.2.symm⟩

theorem unbal_f_le_k_add_two_delete_any_b_perfect_matching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k) (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hB_ne : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b)
    {bstar : V} (hbstar : bstar ∈ B) :
    ∃ m : V → V,
      Set.BijOn m (B.erase bstar : Set V) (A : Set V) ∧
      (∀ b ∈ B.erase bstar, G.Adj b (m b)) := by
  obtain ⟨m, hminj, hmedge⟩ :=
    unbal_f_le_k_add_two_delete_any_b_has_matching G hdisj hA_ind hB_ind hA_card hf hB_ne hbstar
  have hmaps : Set.MapsTo m (B.erase bstar : Set V) (A : Set V) := fun b hb => (hmedge b hb).1
  have hsurj : Set.SurjOn m (B.erase bstar : Set V) (A : Set V) := by
    have himg_sub : (B.erase bstar).image m ⊆ A := by
      intro x hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx; exact (hmedge b hb).1
    have himg_card : ((B.erase bstar).image m).card = A.card := by
      rw [Finset.card_image_of_injOn hminj, Finset.card_erase_of_mem hbstar, hB_card, hA_card]
      omega
    have himg_eq : (B.erase bstar).image m = A := Finset.eq_of_subset_of_card_le himg_sub (by omega)
    intro a ha
    rw [Finset.mem_coe, ← himg_eq] at ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨b, hb, rfl⟩
  exact ⟨m, ⟨hmaps, hminj, hsurj⟩, fun b hb => (hmedge b hb).2⟩

theorem unbal_f_le_k_add_two_delete_pair_has_matching_A
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hA_ne : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    {astar bstar : V} (hastar : astar ∈ A) :
    ∃ m : V → V,
      Set.InjOn m (A.erase astar : Set V) ∧
      (∀ a ∈ A.erase astar, m a ∈ B.erase bstar ∧ G.Adj a (m a)) := by
  let t : V → Finset V := fun a => (B.erase bstar).filter (fun b => G.Adj a b)
  have hhall : ∀ s : Finset (A.erase astar), s.card ≤ (s.biUnion (fun a => t a.1)).card := by
    intro s
    by_cases hs : s.Nonempty
    · let S : Finset V := s.image Subtype.val
      have hS_sub : S ⊆ A.erase astar := by
        intro x hx; obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hx; exact hy
      have hS_ssub : S ⊂ A := lt_of_le_of_lt hS_sub (Finset.erase_ssubset hastar)
      have hNB_ne : (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).Nonempty := by
        obtain ⟨⟨a, ha⟩, has⟩ := hs
        obtain ⟨b, hbB, hab⟩ := hA_ne a (Finset.mem_of_mem_erase ha)
        exact ⟨b, Finset.mem_filter.mpr ⟨hbB, a, Finset.mem_image.mpr ⟨⟨a, ha⟩, has, rfl⟩, hab⟩⟩
      have hsh := strong_hall_A G hdisj hA_ind hB_ind hB_card hf hS_ssub hNB_ne
      have hbi_eq : s.biUnion (fun a => t a.1) = (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).erase bstar := by
        ext b; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, t, S, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha⟩, has, ⟨hbne, hbB⟩, hab⟩
          exact ⟨hbne, hbB, a, ⟨⟨a, ha⟩, has, rfl⟩, hab⟩
        · rintro ⟨hbne, hbB, a, ⟨⟨a', ha'⟩, ha's, rfl⟩, hab⟩
          exact ⟨⟨a', ha'⟩, ha's, ⟨hbne, hbB⟩, hab⟩
      rw [hbi_eq]
      have hcard_eq : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
      have her := Finset.pred_card_le_card_erase (s := B.filter (fun b => ∃ a ∈ S, G.Adj a b)) (a := bstar)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp
  obtain ⟨f, hfinj, hfmem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a : A.erase astar => t a.1)).mp hhall
  refine ⟨fun a => if h : a ∈ A.erase astar then f ⟨a, h⟩ else a, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    simp only [hx, hy, ↓reduceDIte] at hxy
    exact congrArg Subtype.val (hfinj hxy)
  · intro a ha
    simp only [ha, ↓reduceDIte]
    exact Finset.mem_filter.mp (hfmem ⟨a, ha⟩)

theorem unbal_f_le_k_add_two_every_edge_extends_to_matching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hA_ne : ∀ a ∈ A, ∃ b ∈ B, G.Adj a b)
    {a₀ b₀ : V} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (hadj₀ : G.Adj a₀ b₀) :
    ∃ m : V → V,
      m a₀ = b₀ ∧
      Set.InjOn m (A : Set V) ∧
      (∀ a ∈ A, m a ∈ B ∧ G.Adj a (m a)) := by
  obtain ⟨m', hm'inj, hm'edge⟩ :=
    unbal_f_le_k_add_two_delete_pair_has_matching_A G hdisj hA_ind hB_ind hB_card hf hA_ne
      (astar := a₀) (bstar := b₀) ha₀
  let m : V → V := fun a => if a = a₀ then b₀ else m' a
  refine ⟨m, by simp [m], ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe] at hx hy
    by_cases hx0 : x = a₀ <;> by_cases hy0 : y = a₀
    · exact hx0.trans hy0.symm
    · simp only [m, hx0, hy0, ↓reduceIte] at hxy
      have := (hm'edge y (Finset.mem_erase.mpr ⟨hy0, hy⟩)).1
      exact ((Finset.mem_erase.mp this).1 hxy.symm).elim
    · simp only [m, hx0, hy0, ↓reduceIte] at hxy
      have := (hm'edge x (Finset.mem_erase.mpr ⟨hx0, hx⟩)).1
      exact ((Finset.mem_erase.mp this).1 hxy).elim
    · simp only [m, hx0, hy0, ↓reduceIte] at hxy
      exact hm'inj (Finset.mem_erase.mpr ⟨hx0, hx⟩) (Finset.mem_erase.mpr ⟨hy0, hy⟩) hxy
  · intro a ha
    by_cases ha0 : a = a₀
    · subst ha0; simp [m, hb₀, hadj₀]
    · simp only [m, ha0, ↓reduceIte]
      have h := hm'edge a (Finset.mem_erase.mpr ⟨ha0, ha⟩)
      exact ⟨Finset.mem_of_mem_erase h.1, h.2⟩

end ForestCoverBipartiteUnbalMatching
