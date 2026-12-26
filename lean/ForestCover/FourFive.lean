-- SPDX-License-Identifier: Apache-2.0
import ForestCover.K45HamFinal
import ForestCover.K44F5HamCycle
import ForestCover.UnbalDegTwo
import ForestCover.UnbalStrongHall
import ForestCover.UnbalMatching
import Mathlib.Data.List.FinRange

namespace ForestCover

open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Both branches return the same spanning list. No completeness assumption on the cut. -/
theorem traceable_four_five (hc : G.Connected)
    {A B : Finset V} (cover : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (ha : A.card = 4) (hb : B.card = 5)
    (ia : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (ib : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ 6) :
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  have nb : ∀ b ∈ B, ∃ a ∈ A, G.Adj a b := by
    intro b h
    obtain ⟨a, e⟩ := hc.preconnected.exists_adj_of_nontrivial b
    have h' : a ∈ A ∪ B := by rw [cover]; exact Finset.mem_univ _
    exact ⟨a, (Finset.mem_union.mp h').resolve_right (fun t => ib b h a t e), e.symm⟩
  by_cases h2 : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card
  · have h2a := fun a (h : a ∈ A) =>
      ForestCoverBipartiteUnbalDegTwo.unbal_f_le_k_add_two_deg_ge_two
        G hd ia ib ha hb (by decide) hf h
    have h3 : ∀ T ⊆ B, T.card = 3 →
        3 ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card := by
      intro T h ht
      obtain ⟨b, hbt⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
      obtain ⟨a, hat, e⟩ := nb b (h hbt)
      have hsub : T ⊂ B := ⟨h, fun h' => by have := Finset.card_le_card h'; omega⟩
      exact ht ▸ ForestCoverBipartiteUnbalStrongHall.unbal_f_le_k_add_two_proper_hall_B_to_A
        G hd ia ib ha hf hsub ⟨a, Finset.mem_filter.mpr ⟨hat, b, hbt, e⟩⟩
    obtain ⟨b, h⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    obtain ⟨m, hm, adj⟩ :=
      ForestCoverBipartiteUnbalMatching.unbal_f_le_k_add_two_delete_any_b_perfect_matching
        G hd ia ib ha hb hf nb h
    let n := Function.invFunOn m (B.erase b : Set V)
    have hn : Set.BijOn n (A : Set V) (B.erase b : Set V) :=
      hm.symm hm.invOn_invFunOn.symm
    have hn' : ∀ a ∈ A, G.Adj a (n a) := by
      intro a ha'
      have e : m (n a) = a := hm.invOn_invFunOn.2 ha'
      have hma := (adj (n a) (hn.1 ha')).symm
      rw [e] at hma
      exact hma
    obtain ⟨p, hp, hs, he⟩ :=
      ForestCoverBipartiteK45HamFinal.k45_ham_path_of_min_deg_two_and_matching
        G hd ha hb h2a h2 h3 h n hn hn'
    exact ⟨p, hp, fun v => (hs v).mpr (by rw [cover]; exact Finset.mem_univ _), he⟩
  · push Not at h2
    obtain ⟨b, h, hlt⟩ := h2
    obtain ⟨a, ha', e⟩ := nb b h
    have single : ∀ x ∈ A, G.Adj b x → x = a := by
      intro x hx ex
      exact Finset.card_le_one.mp (Nat.le_of_lt_succ hlt)
        x (Finset.mem_filter.mpr ⟨hx, ex.symm⟩) a (Finset.mem_filter.mpr ⟨ha', e⟩)
    obtain ⟨p, hi, _, hs, he⟩ :=
      ForestCoverBipartiteK44F5HamCycle.k45_f_le_six_leaf_b_has_ham_path
        G ha hb hd ia ib (fun F _ => hf F) h ha' e.symm single
    refine ⟨List.ofFn p, List.nodup_ofFn.mpr hi, ?_, ?_⟩
    · intro v
      exact (List.mem_ofFn' p v).mpr (hs v (by rw [cover]; exact Finset.mem_univ _))
    · intro j hj
      have h9 : j + 1 < 9 := by simpa using hj
      simpa only [List.getElem_ofFn] using he j h9

end ForestCover
