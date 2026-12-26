-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteStrongPairHall

open SimpleGraph
open scoped Classical

variable {V : Type*} [DecidableEq V]

private lemma isAcyclic_induce_insert_deg_le_one (G : SimpleGraph V)
    {S : Finset V} {u : V} (_hu : u ∉ S)
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj u y → x = y) :
    (G.induce ((insert u S : Finset V) : Set V)).IsAcyclic := by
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
  by_cases hhit : ∃ m, m < c.length ∧ (c.getVert m).1 = u
  · obtain ⟨m, hm, hmu⟩ := hhit
    let prev : ((insert u S : Finset V) : Set V) :=
      if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
    let next : ((insert u S : Finset V) : Set V) := c.getVert (m + 1)
    have hprev_adj : G.Adj u prev.1 := by
      by_cases h0 : m = 0
      · subst h0
        simp only [prev, ↓reduceIte]
        have h' : G.Adj (c.getVert 0).1 (c.getVert (c.length - 1)).1 := by
          have ha' := (c.adj_getVert_succ (by omega : c.length - 1 < c.length)).symm
          have hle : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
            rw [show c.length - 1 + 1 = c.length by omega]; simp
          rw [hle] at ha'; exact ha'
        rwa [hmu] at h'
      · simp only [prev, ite_eq_right h0]
        have h' : G.Adj (c.getVert m).1 (c.getVert (m - 1)).1 := by
          have ha' := (c.adj_getVert_succ (by omega : m - 1 < c.length)).symm
          have hle : c.getVert (m - 1 + 1) = c.getVert m := by congr 1; omega
          rw [hle] at ha'; exact ha'
        rwa [hmu] at h'
    have hnext_adj : G.Adj u next.1 := by
      have h' : G.Adj (c.getVert m).1 (c.getVert (m + 1)).1 := c.adj_getVert_succ hm
      rwa [hmu] at h'
    have hprev_mem : prev.1 ∈ S := by
      have hm' : prev.1 ∈ insert u S := prev.2
      rcases Finset.mem_insert.mp hm' with heq | hmem
      · rw [heq] at hprev_adj; exact (G.loopless.irrefl u hprev_adj).elim
      · exact hmem
    have hnext_mem : next.1 ∈ S := by
      have hm' : next.1 ∈ insert u S := next.2
      rcases Finset.mem_insert.mp hm' with heq | hmem
      · rw [heq] at hnext_adj; exact (G.loopless.irrefl u hnext_adj).elim
      · exact hmem
    have hpeq : prev = next := Subtype.ext (hdeg prev.1 hprev_mem next.1 hnext_mem hprev_adj hnext_adj)
    by_cases h0 : m = 0
    · subst h0
      simp only [prev, ↓reduceIte, next] at hpeq
      have := hidx_eq (c.length - 1) 1 (by omega) (by omega) (by omega) (by omega) hpeq
      omega
    · simp only [prev, ite_eq_right h0, next] at hpeq
      by_cases h1 : m = 1
      · subst h1
        have h0eq : c.getVert 0 = c.getVert c.length := by simp
        rw [show (1 : ℕ) - 1 = 0 by omega, h0eq] at hpeq
        have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) hpeq
        omega
      · have := hidx_eq (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) hpeq
        omega
  · push Not at hhit
    have hall : ∀ v ∈ c.support, v.1 ∈ S := by
      intro v hv
      have hvm : v.1 ∈ insert u S := v.2
      rcases Finset.mem_insert.mp hvm with heq | hmem
      · obtain ⟨i, hi, hiv⟩ := List.getElem_of_mem hv
        have hi_lt : i < c.length + 1 := by simpa [Walk.length_support] using hi
        have hgv : c.getVert i = v := by
          rw [c.getVert_eq_support_getElem (by omega : i ≤ c.length)]; exact hiv
        by_cases hlt : i < c.length
        · exact (hhit i hlt (by rw [hgv, heq])).elim
        · have hi_eq : i = c.length := by omega
          rw [hi_eq, show c.getVert c.length = c.getVert 0 by simp] at hgv
          exact (hhit 0 (by omega) (by rw [hgv, heq])).elim
      · exact hmem
    let emb : G.induce (S : Set V) ↪g G.induce ((insert u S : Finset V) : Set V) :=
      { toFun := fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        inj' := by intro x y h; cases x; cases y; injection h with h'; subst h'; rfl
        map_rel_iff' := Iff.rfl }
    have hstart : start.1 ∈ S := hall start c.start_mem_support
    have hlift : ∀ {x y : ((insert u S : Finset V) : Set V)}
        (w : (G.induce ((insert u S : Finset V) : Set V)).Walk x y)
        (hx : x.1 ∈ S) (hy : y.1 ∈ S),
        (∀ v ∈ w.support, v.1 ∈ S) →
        ∃ w' : (G.induce (S : Set V)).Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩, w'.map emb.toHom = w := by
      intro x y w
      induction w with
      | nil => intro _ _ _; exact ⟨Walk.nil, rfl⟩
      | cons h p ih =>
        intro hx hy hw
        have hnext : _ ∈ S := hw _ (List.mem_cons_of_mem _ p.start_mem_support)
        obtain ⟨p', hp'⟩ := ih hnext hy (fun v hv => hw v (List.mem_cons_of_mem _ hv))
        refine ⟨Walk.cons (show (G.induce (S : Set V)).Adj ⟨_, hx⟩ ⟨_, hnext⟩ from h) p', ?_⟩
        simp only [Walk.map_cons, hp']
    obtain ⟨c', hc'_map⟩ := hlift c hstart hstart hall
    have hc'_cycle : c'.IsCycle := by
      rw [← hc'_map] at hc
      exact hc.of_map
    exact hS c' hc'_cycle

omit [DecidableEq V] in
private lemma isAcyclic_induce_of_indep (G : SimpleGraph V) (S : Finset V)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro start c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hadj : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
  exact hind _ (c.getVert 0).2 _ (c.getVert 1).2 hadj

private lemma isAcyclic_induce_union_indep_deg_le_one (G : SimpleGraph V)
    {S T : Finset V} (hdisj : Disjoint S T)
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hT_ind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
    (hdeg : ∀ t ∈ T, ∀ x ∈ S, ∀ y ∈ S, G.Adj t x → G.Adj t y → x = y) :
    (G.induce ((T ∪ S : Finset V) : Set V)).IsAcyclic := by
  induction T using Finset.induction with
  | empty => rw [Finset.empty_union]; exact hS
  | @insert t T' ht ih =>
    have hdisj' : Disjoint S T' := hdisj.mono_right (Finset.subset_insert t T')
    have hT'_ind : ∀ x ∈ T', ∀ y ∈ T', ¬ G.Adj x y :=
      fun x hx y hy => hT_ind x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hdeg' : ∀ u ∈ T', ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj u y → x = y :=
      fun u hu => hdeg u (Finset.mem_insert_of_mem hu)
    have hprev := ih hdisj' hT'_ind hdeg'
    have ht_not : t ∉ T' ∪ S := by
      simp only [Finset.mem_union, not_or]
      exact ⟨ht, (Finset.disjoint_right.mp hdisj) (Finset.mem_insert_self t T')⟩
    have hdeg_t : ∀ x ∈ T' ∪ S, ∀ y ∈ T' ∪ S, G.Adj t x → G.Adj t y → x = y := by
      intro x hx y hy htx hty
      rcases Finset.mem_union.mp hx with hxT | hxS
      · exact (hT_ind t (Finset.mem_insert_self t T') x (Finset.mem_insert_of_mem hxT) htx).elim
      · rcases Finset.mem_union.mp hy with hyT | hyS
        · exact (hT_ind t (Finset.mem_insert_self t T') y (Finset.mem_insert_of_mem hyT) hty).elim
        · exact hdeg t (Finset.mem_insert_self t T') x hxS y hyS htx hty
    rw [Finset.insert_union]
    exact isAcyclic_induce_insert_deg_le_one G ht_not hprev hdeg_t

theorem bipartite_f_le_B_add_one_strong_pair_hall (G : SimpleGraph V)
    {A B : Finset V} (hAB : Disjoint A B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hf : ∀ T : Finset V, (G.induce (T : Set V)).IsAcyclic → T.card ≤ B.card + 1)
    {S : Finset V} (hSA : S ⊆ A) (hS2 : 2 ≤ S.card) :
    S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card := by
  let H : Finset V := B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)

  have hH_ne : H.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint S B := hAB.mono_left hSA
    have hS_acyc : (G.induce (S : Set V)).IsAcyclic :=
      isAcyclic_induce_of_indep G S (fun x hx y hy => hA_ind x (hSA hx) y (hSA hy))
    have hdeg : ∀ b ∈ B, ∀ x ∈ S, ∀ y ∈ S, G.Adj b x → G.Adj b y → x = y := by
      intro b hb x hx y hy hbx hby
      by_contra hxy
      have h2 : 2 ≤ (S.filter (fun a => G.Adj a b)).card := by
        have hsub : ({x, y} : Finset V) ⊆ S.filter (fun a => G.Adj a b) := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hx, hbx.symm⟩
          · exact Finset.mem_filter.mpr ⟨hy, hby.symm⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton] at hc
        exact hc
      have hbH : b ∈ H := Finset.mem_filter.mpr ⟨hb, h2⟩
      rw [hempty] at hbH; exact Finset.notMem_empty b hbH
    have hBS_acyc : (G.induce ((B ∪ S : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_induce_union_indep_deg_le_one G hdisj hS_acyc hB_ind hdeg
    have hbound := hf (B ∪ S) hBS_acyc
    have hc : (B ∪ S).card = B.card + S.card := Finset.card_union_of_disjoint hdisj.symm
    omega
  obtain ⟨bstar, hbstar_H⟩ := hH_ne
  have hbstar_B : bstar ∈ B := (Finset.mem_filter.mp hbstar_H).1
  let R : Finset V := B \ H
  let S₀ : Finset V := insert bstar S
  have hbstar_not_S : bstar ∉ S := fun h => Finset.disjoint_left.mp hAB (hSA h) hbstar_B
  have hS₀_acyc : (G.induce (S₀ : Set V)).IsAcyclic := by
    have hb_acyc : (G.induce (({bstar} : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_induce_of_indep G {bstar} (fun x hx y hy => by
        simp only [Finset.mem_singleton] at hx hy; subst hx hy; exact G.loopless.irrefl _)
    have hdisj : Disjoint ({bstar} : Finset V) S := by
      rw [Finset.disjoint_singleton_left]; exact hbstar_not_S
    have hS_ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
      fun x hx y hy => hA_ind x (hSA hx) y (hSA hy)
    have hdeg : ∀ a ∈ S, ∀ x ∈ ({bstar} : Finset V), ∀ y ∈ ({bstar} : Finset V),
        G.Adj a x → G.Adj a y → x = y := by
      intro _ _ x hx y hy _ _; simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]
    have h' := isAcyclic_induce_union_indep_deg_le_one G hdisj hb_acyc hS_ind hdeg
    have heq : S ∪ {bstar} = S₀ := by ext v; simp [S₀]
    rwa [heq] at h'
  have hdisj_R : Disjoint S₀ R := by
    rw [Finset.disjoint_left]; intro v hv hvR
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hvR).1
    have hv_not_H : v ∉ H := (Finset.mem_sdiff.mp hvR).2
    rcases Finset.mem_insert.mp hv with rfl | hvS
    · exact hv_not_H hbstar_H
    · exact Finset.disjoint_left.mp hAB (hSA hvS) hvB
  have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y := fun x hx y hy =>
    hB_ind x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
  have hdeg_R : ∀ t ∈ R, ∀ x ∈ S₀, ∀ y ∈ S₀, G.Adj t x → G.Adj t y → x = y := by
    intro t ht x hx y hy htx hty
    have htB : t ∈ B := (Finset.mem_sdiff.mp ht).1
    have ht_not_H : t ∉ H := (Finset.mem_sdiff.mp ht).2
    have hxS : x ∈ S := by
      rcases Finset.mem_insert.mp hx with rfl | h
      · exact (hB_ind t htB x hbstar_B htx).elim
      · exact h
    have hyS : y ∈ S := by
      rcases Finset.mem_insert.mp hy with rfl | h
      · exact (hB_ind t htB y hbstar_B hty).elim
      · exact h
    by_contra hxy
    have h2 : 2 ≤ (S.filter (fun a => G.Adj a t)).card := by
      have hsub : ({x, y} : Finset V) ⊆ S.filter (fun a => G.Adj a t) := by
        intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hxS, htx.symm⟩
        · exact Finset.mem_filter.mpr ⟨hyS, hty.symm⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton] at hc
      exact hc
    exact ht_not_H (Finset.mem_filter.mpr ⟨htB, h2⟩)
  have hT_acyc : (G.induce ((R ∪ S₀ : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_union_indep_deg_le_one G hdisj_R hS₀_acyc hR_ind hdeg_R
  have hbound := hf (R ∪ S₀) hT_acyc
  have hR_card : R.card + H.card = B.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hS₀_card : S₀.card = S.card + 1 := Finset.card_insert_of_notMem hbstar_not_S
  have hc : (R ∪ S₀).card = R.card + S₀.card := Finset.card_union_of_disjoint hdisj_R.symm
  change S.card ≤ H.card
  omega

theorem unbal_f_le_k_add_two_strong_pair_hall (G : SimpleGraph V)
    {A B : Finset V} {k : ℕ} (hAB : Disjoint A B)
    (hB_card : B.card = k + 1)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hf : ∀ T : Finset V, (G.induce (T : Set V)).IsAcyclic → T.card ≤ k + 2)
    {S : Finset V} (hSA : S ⊆ A) (hS2 : 2 ≤ S.card) :
    S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card :=
  bipartite_f_le_B_add_one_strong_pair_hall G hAB hA_ind hB_ind
    (fun T hT => by have := hf T hT; omega) hSA hS2

theorem bal_f_le_k_add_one_strong_pair_hall (G : SimpleGraph V)
    {A B : Finset V} {k : ℕ} (hAB : Disjoint A B)
    (hB_card : B.card = k)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hf : ∀ T : Finset V, (G.induce (T : Set V)).IsAcyclic → T.card ≤ k + 1)
    {S : Finset V} (hSA : S ⊆ A) (hS2 : 2 ≤ S.card) :
    S.card ≤ (B.filter (fun b => 2 ≤ (S.filter (fun a => G.Adj a b)).card)).card :=
  bipartite_f_le_B_add_one_strong_pair_hall G hAB hA_ind hB_ind
    (fun T hT => by have := hf T hT; omega) hSA hS2

end ForestCoverBipartiteStrongPairHall
