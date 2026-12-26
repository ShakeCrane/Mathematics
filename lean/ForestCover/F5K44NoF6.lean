-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K44NoF6

set_option linter.unusedSectionVars false

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma cycle_step_props {F : Finset V} {w0 : ↑(F : Set V)}
    {c : (G.induce (F : Set V)).Walk w0 w0} (hc : c.IsCycle) :
    3 ≤ c.length ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ c.length →
      G.Adj (c.getVert i).val (c.getVert (i - 1)).val ∧
      G.Adj (c.getVert i).val (c.getVert (if i < c.length then i + 1 else 1)).val ∧
      (c.getVert (i - 1)).val ≠ (c.getVert (if i < c.length then i + 1 else 1)).val) := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  have htail : c.support.tail.Nodup := hc.support_nodup
  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have htls : c.support.tail.length = c.length := by simp [List.length_tail, hls]
  have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have hgi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hgj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp htail
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (Subtype.ext (by dsimp; rw [hgi, hgj]; exact heq))
    have := congrArg Fin.val hinj; dsimp at this; omega
  refine ⟨hlen, fun i hi1 hi2 => ?_⟩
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
        rw [h0]
        exact hne_tail c.length 2 (by omega) (le_refl _) (by omega) (by omega) (by omega)
      · exact hne_tail (i - 1) (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hne_tail (i - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  exact ⟨hprev, hnext, hne_pn⟩

theorem isAcyclic_indep_union_two_nonadj {U : Finset V} {x y : V}
    (hU : G.IsIndepSet (U : Set V))
    (hxU : x ∉ U) (hyU : y ∉ U)
    (hxy : ¬ G.Adj x y)
    (hcommon : ∀ u1 ∈ U, ∀ u2 ∈ U, G.Adj u1 x → G.Adj u1 y → G.Adj u2 x → G.Adj u2 y → u1 = u2) :
    (G.induce ((U ∪ {x, y} : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hstep⟩ := cycle_step_props G hc
  have hmem : ∀ i : ℕ, (c.getVert i).val ∈ U ∨ (c.getVert i).val = x ∨ (c.getVert i).val = y := by
    intro i
    have hm := (c.getVert i).property
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm
  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have htls : c.support.tail.length = c.length := by simp [List.length_tail, hls]
    have hgi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hgj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (Subtype.ext (by dsimp; rw [hgi, hgj]; exact heq))
    have := congrArg Fin.val hinj; dsimp at this; omega

  have hU_nbrs : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val ∈ U →
      G.Adj (c.getVert i).val x ∧ G.Adj (c.getVert i).val y := by
    intro i hi1 hi2 hiU
    obtain ⟨hp, hn, hne⟩ := hstep i hi1 hi2
    have hmp := hmem (i - 1)
    have hmn := hmem (if i < c.length then i + 1 else 1)
    have hpx : (c.getVert (i - 1)).val = x ∨ (c.getVert (i - 1)).val = y :=
      hmp.resolve_left (fun hU' => hU hiU hU' (G.ne_of_adj hp) hp)
    have hnx : (c.getVert (if i < c.length then i + 1 else 1)).val = x ∨
               (c.getVert (if i < c.length then i + 1 else 1)).val = y :=
      hmn.resolve_left (fun hU' => hU hiU hU' (G.ne_of_adj hn) hn)
    rcases hpx with hpx | hpy <;> rcases hnx with hnx | hny
    · exact False.elim (hne (hpx.trans hnx.symm))
    · exact ⟨by rwa [hpx] at hp, by rwa [hny] at hn⟩
    · exact ⟨by rwa [hnx] at hn, by rwa [hpy] at hp⟩
    · exact False.elim (hne (hpy.trans hny.symm))

  have hat_most_one_U : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      (c.getVert i).val ∈ U → (c.getVert j).val ∈ U → i = j := by
    intro i j hi1 hi2 hj1 hj2 hiU hjU
    by_contra hij
    have ⟨hix, hiy⟩ := hU_nbrs i hi1 hi2 hiU
    have ⟨hjx, hjy⟩ := hU_nbrs j hj1 hj2 hjU
    exact hne_tail i j hi1 hi2 hj1 hj2 hij (hcommon _ hiU _ hjU hix hiy hjx hjy)

  have h123 : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (c.getVert i).val ∈ U ∨ (c.getVert i).val = x ∨ (c.getVert i).val = y :=
    fun i _ _ => hmem i
  have h_no_xy : ∀ i : ℕ, i < c.length →
      ¬ ((c.getVert i).val = x ∧ (c.getVert (i + 1)).val = y) ∧
      ¬ ((c.getVert i).val = y ∧ (c.getVert (i + 1)).val = x) := by
    intro i hi
    have hadj : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := c.adj_getVert_succ (i := i) hi
    exact ⟨fun ⟨hx, hy⟩ => hxy (by rwa [hx, hy] at hadj),
           fun ⟨hy, hx⟩ => hxy (by rw [hy, hx] at hadj; exact hadj.symm)⟩
  have h_no_xx : ∀ i : ℕ, i < c.length →
      ¬ ((c.getVert i).val = x ∧ (c.getVert (i + 1)).val = x) ∧
      ¬ ((c.getVert i).val = y ∧ (c.getVert (i + 1)).val = y) := by
    intro i hi
    have hadj : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := c.adj_getVert_succ (i := i) hi
    exact ⟨fun ⟨h1, h2⟩ => G.ne_of_adj hadj (h1.trans h2.symm),
           fun ⟨h1, h2⟩ => G.ne_of_adj hadj (h1.trans h2.symm)⟩

  have h1_2 := h_no_xy 1 (by omega)
  have h2_3 := h_no_xy 2 (by omega)
  have h1_2' := h_no_xx 1 (by omega)
  have h2_3' := h_no_xx 2 (by omega)

  have hno_consec_xy : ∀ i : ℕ, i < c.length →
      (c.getVert i).val ∈ U ∨ (c.getVert (i + 1)).val ∈ U := by
    intro i hi
    rcases hmem i with h1 | h1 | h1
    · exact Or.inl h1
    · rcases hmem (i + 1) with h2 | h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ (h_no_xx i hi).1
      · exact absurd ⟨h1, h2⟩ (h_no_xy i hi).1
    · rcases hmem (i + 1) with h2 | h2 | h2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ (h_no_xy i hi).2
      · exact absurd ⟨h1, h2⟩ (h_no_xx i hi).2

  rcases hmem 2 with h2U | h2x | h2y
  · have hlen4 : 4 ≤ c.length := by
      by_contra hlt3
      have hlen3 : c.length = 3 := by omega
      have h13 : (c.getVert 1).val ∈ U ∨ (c.getVert 3).val ∈ U := by
        have h30 : (c.getVert 3).val = (c.getVert 0).val := by
          rw [← hlen3, Walk.getVert_length, Walk.getVert_zero]
        have := hno_consec_xy 0 (by omega)
        rw [← h30] at this; exact this.symm
      rcases h13 with h1U | h3U
      · exact absurd (hat_most_one_U 1 2 (by omega) (by omega) (by omega) (by omega) h1U h2U) (by omega)
      · exact absurd (hat_most_one_U 3 2 (by omega) (by omega) (by omega) (by omega) h3U h2U) (by omega)
    have h4U : (c.getVert 4).val ∈ U :=
      (hno_consec_xy 3 (by omega)).resolve_left (fun h3U =>
        absurd (hat_most_one_U 2 3 (by omega) (by omega) (by omega) (by omega) h2U h3U) (by omega))
    exact absurd (hat_most_one_U 2 4 (by omega) (by omega) (by omega) (by omega) h2U h4U) (by omega)
  · have h1U : (c.getVert 1).val ∈ U :=
      (hno_consec_xy 1 (by omega)).resolve_right (by rwa [h2x])
    have h3U : (c.getVert 3).val ∈ U :=
      (hno_consec_xy 2 (by omega)).resolve_left (by rwa [h2x])
    exact absurd (hat_most_one_U 1 3 (by omega) (by omega) (by omega) (by omega) h1U h3U) (by omega)
  · have h1U : (c.getVert 1).val ∈ U :=
      (hno_consec_xy 1 (by omega)).resolve_right (by rwa [h2y])
    have h3U : (c.getVert 3).val ∈ U :=
      (hno_consec_xy 2 (by omega)).resolve_left (by rwa [h2y])
    exact absurd (hat_most_one_U 1 3 (by omega) (by omega) (by omega) (by omega) h1U h3U) (by omega)

theorem isAcyclic_indep_union_two_adj {U : Finset V} {x y : V}
    (hU : G.IsIndepSet (U : Set V))
    (hno_common : ∀ u ∈ U, ¬ (G.Adj u x ∧ G.Adj u y)) :
    (G.induce ((U ∪ {x, y} : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hstep⟩ := cycle_step_props G hc
  have hmem : ∀ i : ℕ, (c.getVert i).val ∈ U ∨ (c.getVert i).val = x ∨ (c.getVert i).val = y := by
    intro i
    have hm := (c.getVert i).property
    simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
    exact hm

  have hno_U : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val ∉ U := by
    intro i hi1 hi2 hiU
    obtain ⟨hp, hn, hne⟩ := hstep i hi1 hi2
    have hpx : (c.getVert (i - 1)).val = x ∨ (c.getVert (i - 1)).val = y :=
      (hmem (i - 1)).resolve_left (fun hU' => hU hiU hU' (G.ne_of_adj hp) hp)
    have hnx : (c.getVert (if i < c.length then i + 1 else 1)).val = x ∨
               (c.getVert (if i < c.length then i + 1 else 1)).val = y :=
      (hmem (if i < c.length then i + 1 else 1)).resolve_left (fun hU' => hU hiU hU' (G.ne_of_adj hn) hn)
    rcases hpx with hpx | hpy <;> rcases hnx with hnx | hny
    · exact hne (hpx.trans hnx.symm)
    · exact hno_common _ hiU ⟨by rwa [hpx] at hp, by rwa [hny] at hn⟩
    · exact hno_common _ hiU ⟨by rwa [hnx] at hn, by rwa [hpy] at hp⟩
    · exact hne (hpy.trans hny.symm)

  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have htls : c.support.tail.length = c.length := by simp [List.length_tail, hls]
    have hgi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hgj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (Subtype.ext (by dsimp; rw [hgi, hgj]; exact heq))
    have := congrArg Fin.val hinj; dsimp at this; omega
  have h1 : (c.getVert 1).val = x ∨ (c.getVert 1).val = y := (hmem 1).resolve_left (hno_U 1 (by omega) (by omega))
  have h2 : (c.getVert 2).val = x ∨ (c.getVert 2).val = y := (hmem 2).resolve_left (hno_U 2 (by omega) (by omega))
  have h3 : (c.getVert 3).val = x ∨ (c.getVert 3).val = y := (hmem 3).resolve_left (hno_U 3 (by omega) (by omega))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) (hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    | exact absurd (h2.trans h3.symm) (hne_tail 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    | exact absurd (h1.trans h3.symm) (hne_tail 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))

theorem isAcyclic_pair_common_miss {u1 u2 z x1 x2 y : V}
    (hu12 : ¬ G.Adj u1 u2)
    (hzx1 : ¬ G.Adj z x1) (hzx2 : ¬ G.Adj z x2) (hx12 : ¬ G.Adj x1 x2)
    (hu_no : ∀ u ∈ ({u1, u2} : Finset V), ∀ v ∈ ({x1, x2, y} : Finset V), ¬ G.Adj u v) :
    (G.induce (({u1, u2, z, x1, x2, y} : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hstep⟩ := cycle_step_props G hc
  have hmem : ∀ i : ℕ, (c.getVert i).val ∈ ({u1, u2, z, x1, x2, y} : Finset V) :=
    fun i => (c.getVert i).property
  have hdeg1 : ∀ v ∈ ({u1, u2, x1, x2} : Finset V),
      ∀ a ∈ ({u1, u2, z, x1, x2, y} : Finset V),
      ∀ b ∈ ({u1, u2, z, x1, x2, y} : Finset V),
      G.Adj v a → G.Adj v b → a = b := by
    intro v hv a ha b hb hva hvb
    have hto : ∀ w ∈ ({u1, u2, z, x1, x2, y} : Finset V), G.Adj v w →
        (v = u1 ∨ v = u2 → w = z) ∧ (v = x1 ∨ v = x2 → w = y) := by
      intro w hw hvw
      have hu1_no : ∀ t ∈ ({x1, x2, y} : Finset V), ¬ G.Adj u1 t := fun t ht => hu_no u1 (by simp) t ht
      have hu2_no : ∀ t ∈ ({x1, x2, y} : Finset V), ¬ G.Adj u2 t := fun t ht => hu_no u2 (by simp) t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
      refine ⟨fun hvu => ?_, fun hvx => ?_⟩
      · rcases hvu with hv1 | hv2
        · rw [hv1] at hvw
          rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
          · rw [hw1] at hvw; exact absurd hvw (G.loopless.irrefl _)
          · rw [hw2] at hvw; exact absurd hvw hu12
          · exact hw3
          · rw [hw4] at hvw; exact absurd hvw (hu1_no _ (by simp))
          · rw [hw5] at hvw; exact absurd hvw (hu1_no _ (by simp))
          · rw [hw6] at hvw; exact absurd hvw (hu1_no _ (by simp))
        · rw [hv2] at hvw
          rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
          · rw [hw1] at hvw; exact absurd hvw.symm hu12
          · rw [hw2] at hvw; exact absurd hvw (G.loopless.irrefl _)
          · exact hw3
          · rw [hw4] at hvw; exact absurd hvw (hu2_no _ (by simp))
          · rw [hw5] at hvw; exact absurd hvw (hu2_no _ (by simp))
          · rw [hw6] at hvw; exact absurd hvw (hu2_no _ (by simp))
      · rcases hvx with hv1 | hv2
        · rw [hv1] at hvw
          rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
          · rw [hw1] at hvw; exact absurd hvw.symm (hu1_no _ (by simp))
          · rw [hw2] at hvw; exact absurd hvw.symm (hu2_no _ (by simp))
          · rw [hw3] at hvw; exact absurd hvw.symm hzx1
          · rw [hw4] at hvw; exact absurd hvw (G.loopless.irrefl _)
          · rw [hw5] at hvw; exact absurd hvw hx12
          · exact hw6
        · rw [hv2] at hvw
          rcases hw with hw1 | hw2 | hw3 | hw4 | hw5 | hw6
          · rw [hw1] at hvw; exact absurd hvw.symm (hu1_no _ (by simp))
          · rw [hw2] at hvw; exact absurd hvw.symm (hu2_no _ (by simp))
          · rw [hw3] at hvw; exact absurd hvw.symm hzx2
          · rw [hw4] at hvw; exact absurd hvw.symm hx12
          · rw [hw5] at hvw; exact absurd hvw (G.loopless.irrefl _)
          · exact hw6
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ((hto a ha hva).1 (Or.inl rfl)).trans ((hto b hb hvb).1 (Or.inl rfl)).symm
    · exact ((hto a ha hva).1 (Or.inr rfl)).trans ((hto b hb hvb).1 (Or.inr rfl)).symm
    · exact ((hto a ha hva).2 (Or.inl rfl)).trans ((hto b hb hvb).2 (Or.inl rfl)).symm
    · exact ((hto a ha hva).2 (Or.inr rfl)).trans ((hto b hb hvb).2 (Or.inr rfl)).symm
  have honly_zy : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (c.getVert i).val = z ∨ (c.getVert i).val = y := by
    intro i hi1 hi3
    have hm := hmem i
    obtain ⟨hp, hn, hne⟩ := hstep i hi1 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h
    · exact False.elim (hne (hdeg1 _ (by simp [h]) _ (hmem _) _ (hmem _) hp hn))
    · exact False.elim (hne (hdeg1 _ (by simp [h]) _ (hmem _) _ (hmem _) hp hn))
    · exact Or.inl h
    · exact False.elim (hne (hdeg1 _ (by simp [h]) _ (hmem _) _ (hmem _) hp hn))
    · exact False.elim (hne (hdeg1 _ (by simp [h]) _ (hmem _) _ (hmem _) hp hn))
    · exact Or.inr h
  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have htls : c.support.tail.length = c.length := by simp [List.length_tail, hls]
    have hgi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hgj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
      congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
      (a₁ := ⟨i - 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (Subtype.ext (by dsimp; rw [hgi, hgj]; exact heq))
    have := congrArg Fin.val hinj; dsimp at this; omega
  rcases honly_zy 1 (by omega) (by omega) with h1 | h1 <;>
  rcases honly_zy 2 (by omega) (by omega) with h2 | h2 <;>
  rcases honly_zy 3 (by omega) (by omega) with h3 | h3
  all_goals first
    | exact absurd (h1.trans h2.symm) (hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega))
    | exact absurd (h2.trans h3.symm) (hne_tail 2 3 (by omega) (by omega) (by omega) (by omega) (by omega))
    | exact absurd (h1.trans h3.symm) (hne_tail 1 3 (by omega) (by omega) (by omega) (by omega) (by omega))

end ForestCoverBipartiteF5K44NoF6
