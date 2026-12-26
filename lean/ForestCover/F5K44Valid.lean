-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K44Valid

set_option linter.unusedSectionVars false

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma cycle_step {F : Finset V} {w0 : ↑(F : Set V)}
    {c : (G.induce (F : Set V)).Walk w0 w0} (hc : c.IsCycle) :
    3 ≤ c.length ∧
    (∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val) ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ c.length →
      G.Adj (c.getVert i).val (c.getVert (i - 1)).val ∧
      G.Adj (c.getVert i).val (c.getVert (if i < c.length then i + 1 else 1)).val ∧
      (c.getVert (i - 1)).val ≠ (c.getVert (if i < c.length then i + 1 else 1)).val) := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have htls : c.support.tail.length = c.length := by simp [List.length_tail, hls]
  have hne : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have hgi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]; congr 1; omega
    have hgj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]; congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (Subtype.ext (by dsimp; rw [hgi, hgj]; exact heq))
    have := congrArg Fin.val hinj; dsimp at this; omega
  refine ⟨hlen, hne, fun i hi1 hi2 => ?_⟩
  have hprev : G.Adj (c.getVert i).val (c.getVert (i - 1)).val := by
    have := c.adj_getVert_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at this; exact this.symm
  have hnext : G.Adj (c.getVert i).val (c.getVert (if i < c.length then i + 1 else 1)).val := by
    split_ifs with hlt
    · exact c.adj_getVert_succ (i := i) (by omega)
    · have heq : i = c.length := by omega
      rw [heq, Walk.getVert_length]
      have h01 : G.Adj (c.getVert 0).val (c.getVert 1).val := c.adj_getVert_succ (i := 0) (by omega)
      rwa [Walk.getVert_zero] at h01
  have hne_pn : (c.getVert (i - 1)).val ≠ (c.getVert (if i < c.length then i + 1 else 1)).val := by
    split_ifs with hlt
    · by_cases hi1' : i = 1
      · subst hi1'
        have h0 : (c.getVert (1 - 1)).val = (c.getVert c.length).val := by
          show (c.getVert 0).val = (c.getVert c.length).val
          rw [Walk.getVert_zero, Walk.getVert_length]
        rw [h0]; exact hne c.length 2 (by omega) (le_refl _) (by omega) (by omega) (by omega)
      · exact hne (i - 1) (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hne (i - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hprev, hnext, hne_pn⟩

theorem k44_ext_hit_indep {A : Finset V}
    (hcardA : A.card = 4) (hindA : G.IsIndepSet (A : Set V))
    (hno5 : ∀ I : Finset V, I.card = 5 → ¬ G.IsIndepSet (I : Set V))
    {v : V} (hv : v ∉ A) :
    ∃ a ∈ A, G.Adj v a := by
  by_contra hno
  push Not at hno
  apply hno5 (insert v A) (by rw [Finset.card_insert_of_notMem hv, hcardA])
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact hxy rfl
  · exact hno y hy hadj
  · exact hno x hx hadj.symm
  · exact hindA hx hy hxy hadj

theorem isAcyclic_indep_plus_leaf_and_center {A : Finset V} {v b : V}
    (hindA : G.IsIndepSet (A : Set V))
    (hvb : ¬ G.Adj v b)
    (hv_le1 : ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj v a1 → G.Adj v a2 → a1 = a2) :
    (G.induce ((insert v (insert b A) : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hne, hstep⟩ := cycle_step G hc
  have hmem : ∀ i : ℕ, (c.getVert i).val = v ∨ (c.getVert i).val = b ∨ (c.getVert i).val ∈ A := by
    intro i; simpa [Finset.mem_coe, Finset.mem_insert] using (c.getVert i).property
  have hno_v : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val ≠ v := by
    intro i hi1 hi2 hiv
    obtain ⟨hp, hn, hne_pn⟩ := hstep i hi1 hi2
    have hpa : (c.getVert (i - 1)).val ∈ A := by
      rcases hmem (i - 1) with h | h | h
      · exact absurd (hiv.trans h.symm) (G.ne_of_adj hp)
      · exact absurd (by rwa [hiv, h] at hp) hvb
      · exact h
    have hna : (c.getVert (if i < c.length then i + 1 else 1)).val ∈ A := by
      rcases hmem (if i < c.length then i + 1 else 1) with h | h | h
      · exact absurd (hiv.trans h.symm) (G.ne_of_adj hn)
      · exact absurd (by rwa [hiv, h] at hn) hvb
      · exact h
    exact hne_pn (hv_le1 _ hpa _ hna (by rwa [hiv] at hp) (by rwa [hiv] at hn))

  have hba : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val = b ∨ (c.getVert i).val ∈ A :=
    fun i hi1 hi2 => (hmem i).resolve_left (hno_v i hi1 hi2)
  rcases hba 1 (by omega) (by omega) with h1 | h1 <;>
  rcases hba 2 (by omega) (by omega) with h2 | h2 <;>
  rcases hba 3 (by omega) (by omega) with h3 | h3
  · exact hne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
  · exact hne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
  · exact hne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h3.symm)
  · have h23 : G.Adj (c.getVert 2).val (c.getVert 3).val := c.adj_getVert_succ (i := 2) (by omega)
    exact hindA h2 h3 (G.ne_of_adj h23) h23
  · exact hne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h2.trans h3.symm)
  · have hlen4 : 4 ≤ c.length := by
      by_contra hlt3
      have hlen3 : c.length = 3 := by omega
      have h01 : G.Adj (c.getVert 0).val (c.getVert 1).val := c.adj_getVert_succ (i := 0) (by omega)
      have h30 : (c.getVert 3).val = (c.getVert 0).val := by
        rw [← hlen3, Walk.getVert_length, Walk.getVert_zero]
      rw [← h30] at h01
      exact hindA h3 h1 (G.ne_of_adj h01) h01
    rcases hba 4 (by omega) (by omega) with h4 | h4
    · exact hne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (h2.trans h4.symm)
    · have h34 : G.Adj (c.getVert 3).val (c.getVert 4).val := c.adj_getVert_succ (i := 3) (by omega)
      exact hindA h3 h4 (G.ne_of_adj h34) h34
  · have h12 : G.Adj (c.getVert 1).val (c.getVert 2).val := c.adj_getVert_succ (i := 1) (by omega)
    exact hindA h1 h2 (G.ne_of_adj h12) h12
  · have h12 : G.Adj (c.getVert 1).val (c.getVert 2).val := c.adj_getVert_succ (i := 1) (by omega)
    exact hindA h1 h2 (G.ne_of_adj h12) h12

theorem isAcyclic_indep_plus_two_deg2_miss {A : Finset V} {v b ai aj : V}
    (hindA : G.IsIndepSet (A : Set V))
    (hvb : ¬ G.Adj v b)
    (haib : ¬ G.Adj ai b)
    (hv_sub : ∀ a ∈ A, G.Adj v a → a = ai ∨ a = aj) :
    (G.induce ((insert v (insert b A) : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hne, hstep⟩ := cycle_step G hc
  have hmem : ∀ i : ℕ, (c.getVert i).val = v ∨ (c.getVert i).val = b ∨ (c.getVert i).val ∈ A := by
    intro i; simpa [Finset.mem_coe, Finset.mem_insert] using (c.getVert i).property

  have hdeg1_A : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val ∈ A →
      (c.getVert i).val = aj := by
    intro i hi1 hi2 hiA
    by_contra hnaj
    obtain ⟨hp, hn, hne_pn⟩ := hstep i hi1 hi2
    by_cases hai : (c.getVert i).val = ai
    · have hto_v : ∀ x : V, (x = v ∨ x = b ∨ x ∈ A) → G.Adj ai x → x = v := by
        intro x hx hax
        rcases hx with rfl | rfl | hA
        · rfl
        · exact absurd hax haib
        · exact absurd hax (hindA (by rwa [← hai]) hA (G.ne_of_adj hax))
      exact hne_pn ((hto_v _ (hmem _) (by rwa [hai] at hp)).trans
        (hto_v _ (hmem _) (by rwa [hai] at hn)).symm)
    · have hto_b : ∀ x : V, (x = v ∨ x = b ∨ x ∈ A) → G.Adj (c.getVert i).val x → x = b := by
        intro x hx hax
        rcases hx with rfl | rfl | hA
        · rcases hv_sub _ hiA hax.symm with h | h
          · exact absurd h hai
          · exact absurd h hnaj
        · rfl
        · exact absurd hax (hindA hiA hA (G.ne_of_adj hax))
      exact hne_pn ((hto_b _ (hmem _) hp).trans (hto_b _ (hmem _) hn).symm)

  have h3_set : ∀ i : ℕ, 1 ≤ i → i ≤ c.length →
      (c.getVert i).val = v ∨ (c.getVert i).val = b ∨ (c.getVert i).val = aj := by
    intro i hi1 hi2
    rcases hmem i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hdeg1_A i hi1 hi2 h))

  have hlen4 : 4 ≤ c.length := by
    by_contra hlt3
    have hlen3 : c.length = 3 := by omega
    have h12 : G.Adj (c.getVert 1).val (c.getVert 2).val := c.adj_getVert_succ (i := 1) (by omega)
    have h23 : G.Adj (c.getVert 2).val (c.getVert 3).val := c.adj_getVert_succ (i := 2) (by omega)
    have h31 : G.Adj (c.getVert 3).val (c.getVert 1).val := by
      have h01 : G.Adj (c.getVert 0).val (c.getVert 1).val := c.adj_getVert_succ (i := 0) (by omega)
      have h30 : (c.getVert 3).val = (c.getVert 0).val := by
        rw [← hlen3, Walk.getVert_length, Walk.getVert_zero]
      rwa [← h30] at h01
    rcases h3_set 1 (by omega) (by omega) with h1 | h1 | h1 <;>
    rcases h3_set 2 (by omega) (by omega) with h2 | h2 | h2 <;>
    rcases h3_set 3 (by omega) (by omega) with h3 | h3 | h3
    all_goals first
      | exact hvb (by rwa [h1, h2] at h12)
      | exact hvb (by rw [h2, h1] at h12; exact h12.symm)
      | exact hvb (by rwa [h2, h3] at h23)
      | exact hvb (by rw [h3, h2] at h23; exact h23.symm)
      | exact hvb (by rwa [h3, h1] at h31)
      | exact hvb (by rw [h1, h3] at h31; exact h31.symm)
      | exact hne 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
      | exact hne 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h2.trans h3.symm)
      | exact hne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h3.symm)

  have hcard : ({(c.getVert 1).val, (c.getVert 2).val, (c.getVert 3).val, (c.getVert 4).val} : Finset V).card ≤
      ({v, b, aj} : Finset V).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl
    · exact h3_set 1 (by omega) (by omega)
    · exact h3_set 2 (by omega) (by omega)
    · exact h3_set 3 (by omega) (by omega)
    · exact h3_set 4 (by omega) (by omega)
  have h4 : ({(c.getVert 1).val, (c.getVert 2).val, (c.getVert 3).val, (c.getVert 4).val} : Finset V).card = 4 := by
    have hn : ∀ i j : ℕ, 1 ≤ i → i ≤ 4 → 1 ≤ j → j ≤ 4 → i ≠ j →
        (c.getVert i).val ≠ (c.getVert j).val := fun i j hi1 hi4 hj1 hj4 hij =>
      hne i j hi1 (by omega) hj1 (by omega) hij
    rw [Finset.card_insert_of_notMem (by simp [hn 1 2 (by omega) (by omega) (by omega) (by omega) (by omega),
          hn 1 3 (by omega) (by omega) (by omega) (by omega) (by omega),
          hn 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hn 2 3 (by omega) (by omega) (by omega) (by omega) (by omega),
          hn 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)]),
        Finset.card_insert_of_notMem (by simp [hn 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)]),
        Finset.card_singleton]
  have h3le : ({v, b, aj} : Finset V).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (by exact Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  omega

end ForestCoverBipartiteF5K44Valid
