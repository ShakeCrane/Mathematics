-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5Ext

set_option linter.unusedSectionVars false

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsPathCoverOf (X : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, S.Nonempty) ∧
  (∀ S ∈ F, S ⊆ X) ∧
  (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
  (∀ v ∈ X, ∃ S ∈ F, v ∈ S) ∧
  (∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S)

lemma isPath_reverse_toFinset {a b : V} {w : G.Walk a b} (hw : w.IsPath) :
    w.reverse.IsPath ∧ w.reverse.support.toFinset = w.support.toFinset := by
  refine ⟨hw.reverse, ?_⟩
  ext z
  simp [Walk.support_reverse]

theorem path_merge_of_adj_starts {u₁ w₁ u₂ w₂ : V}
    (q₁ : G.Walk u₁ w₁) (hq₁ : q₁.IsPath)
    (q₂ : G.Walk u₂ w₂) (hq₂ : q₂.IsPath)
    (hdisj : Disjoint q₁.support.toFinset q₂.support.toFinset)
    (hadj : G.Adj u₁ u₂) :
    ∃ r : G.Walk w₁ w₂, r.IsPath ∧
      r.support.toFinset = q₁.support.toFinset ∪ q₂.support.toFinset := by
  let p₁ : G.Walk w₁ u₁ := q₁.reverse
  have ⟨hp₁, hs₁⟩ := isPath_reverse_toFinset G hq₁
  let r : G.Walk w₁ w₂ := p₁.append (Walk.cons hadj q₂)
  refine ⟨r, ?_, ?_⟩
  · rw [Walk.isPath_def]
    have hsupp : r.support = p₁.support ++ q₂.support := by
      simp [r, Walk.support_append, Walk.support_cons]
    rw [hsupp, List.nodup_append]
    refine ⟨hp₁.support_nodup, hq₂.support_nodup, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    have hx1' : x ∈ q₁.support.toFinset := by rw [← hs₁]; exact List.mem_toFinset.mpr hx1
    have hx2' : x ∈ q₂.support.toFinset := List.mem_toFinset.mpr hy2
    exact Finset.disjoint_left.mp hdisj hx1' hx2'
  · ext z
    have hsupp : r.support = p₁.support ++ q₂.support := by
      simp [r, Walk.support_append, Walk.support_cons]
    simp only [hsupp, List.mem_toFinset, List.mem_append, Finset.mem_union]
    constructor
    · rintro (h | h)
      · left; exact List.mem_toFinset.mp (hs₁ ▸ List.mem_toFinset.mpr h)
      · right; exact h
    · rintro (h | h)
      · left; exact List.mem_toFinset.mp (hs₁.symm ▸ List.mem_toFinset.mpr h)
      · right; exact h

theorem exists_indep_pathCover_of_indep_le (X : Finset V) (k : ℕ)
    (hind : ∀ I : Finset V, I ⊆ X → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ k) :
    ∃ (m : ℕ) (u w : Fin m → V) (q : ∀ j : Fin m, G.Walk (u j) (w j)),
      m ≤ k ∧
      (∀ j : Fin m, (q j).IsPath) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint (q j₁).support.toFinset (q j₂).support.toFinset) ∧
      (∀ j : Fin m, (q j).support.toFinset ⊆ X) ∧
      (∀ v ∈ X, ∃ j : Fin m, v ∈ (q j).support.toFinset) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) := by
  classical

  have hex : ∃ m : ℕ, ∃ F : Finset (Finset V), IsPathCoverOf G X F ∧ F.card = m := by
    let F0 : Finset (Finset V) := X.image (fun v => ({v} : Finset V))
    refine ⟨F0.card, F0, ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
    · intro S hS; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS; exact Finset.singleton_nonempty v
    · intro S hS; obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS; exact Finset.singleton_subset_iff.mpr hv
    · intro S hS T hT hne
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
    · intro v hv; exact ⟨{v}, Finset.mem_image_of_mem _ hv, Finset.mem_singleton_self v⟩
    · intro S hS; obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  let m := Nat.find hex
  obtain ⟨F, hF, hFcard⟩ := Nat.find_spec hex
  have hmin : ∀ F' : Finset (Finset V), IsPathCoverOf G X F' → F.card ≤ F'.card := by
    intro F' hF'
    rw [hFcard]
    exact Nat.find_min' hex ⟨F', hF', rfl⟩

  have eF : Fin m ≃ {S : Finset V // S ∈ F} :=
    (Fintype.equivFinOfCardEq (by simp [hFcard]; rfl)).symm
  let S : Fin m → Finset V := fun j => (eF j).1
  have hS_mem : ∀ j : Fin m, S j ∈ F := fun j => (eF j).2
  have hS_inj : Function.Injective S := fun i j hij => eF.injective (Subtype.ext hij)
  have hS_disj : ∀ i j : Fin m, i ≠ j → Disjoint (S i) (S j) := fun i j hne =>
    hF.2.2.1 (S i) (hS_mem i) (S j) (hS_mem j) (fun heq => hne (hS_inj heq))
  have hS_sub : ∀ j : Fin m, S j ⊆ X := fun j => hF.2.1 (S j) (hS_mem j)
  choose u w q hq hq_supp using fun j : Fin m => hF.2.2.2.2 (S j) (hS_mem j)
  have hu_mem : ∀ j : Fin m, u j ∈ S j := fun j =>
    hq_supp j ▸ List.mem_toFinset.mpr (q j).start_mem_support
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj i j hne) (hu_mem i) (hij ▸ hu_mem j)

  have hind_u : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (u i) (u j) := by
    intro i j hne hadj
    let U : Finset V := S i ∪ S j
    have hdisj_ij : Disjoint (q i).support.toFinset (q j).support.toFinset := by
      rw [hq_supp i, hq_supp j]; exact hS_disj i j hne
    obtain ⟨r, hr, hrs⟩ := path_merge_of_adj_starts G (q i) (hq i) (q j) (hq j) hdisj_ij hadj
    have hrs_U : r.support.toFinset = U := by rw [hrs, hq_supp i, hq_supp j]
    let F' : Finset (Finset V) := insert U ((F.erase (S i)).erase (S j))
    have hF'_cov : IsPathCoverOf G X F' := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro T hT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT
        rcases hT with rfl | ⟨_, _, hTF⟩
        · exact (hF.1 (S i) (hS_mem i)).mono Finset.subset_union_left
        · exact hF.1 T hTF
      · intro T hT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT
        rcases hT with rfl | ⟨_, _, hTF⟩
        · exact Finset.union_subset (hS_sub i) (hS_sub j)
        · exact hF.2.1 T hTF
      · intro T1 hT1 T2 hT2 hneT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT1 hT2
        rcases hT1 with rfl | ⟨hnj1, hni1, hTF1⟩ <;> rcases hT2 with rfl | ⟨hnj2, hni2, hTF2⟩
        · exact absurd rfl hneT
        · exact Finset.disjoint_union_left.mpr
            ⟨hF.2.2.1 (S i) (hS_mem i) T2 hTF2 (Ne.symm hni2),
             hF.2.2.1 (S j) (hS_mem j) T2 hTF2 (Ne.symm hnj2)⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hF.2.2.1 T1 hTF1 (S i) (hS_mem i) hni1,
             hF.2.2.1 T1 hTF1 (S j) (hS_mem j) hnj1⟩
        · exact hF.2.2.1 T1 hTF1 T2 hTF2 hneT
      · intro v hv
        obtain ⟨T, hTF, hvT⟩ := hF.2.2.2.1 v hv
        by_cases h1 : T = S i
        · subst h1; exact ⟨U, Finset.mem_insert_self _ _, Finset.mem_union_left _ hvT⟩
        · by_cases h2 : T = S j
          · subst h2; exact ⟨U, Finset.mem_insert_self _ _, Finset.mem_union_right _ hvT⟩
          · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hTF⟩⟩), hvT⟩
      · intro T hT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT
        rcases hT with rfl | ⟨_, _, hTF⟩
        · exact ⟨w i, w j, r, hr, hrs_U⟩
        · exact hF.2.2.2.2 T hTF
    have hcard_lt : F'.card < F.card := by
      have h1 : S i ∈ F := hS_mem i
      have h2 : S j ∈ F.erase (S i) := Finset.mem_erase.mpr ⟨fun h => hne (hS_inj h).symm, hS_mem j⟩
      have hce1 : (F.erase (S i)).card = F.card - 1 := Finset.card_erase_of_mem h1
      have hce2 : ((F.erase (S i)).erase (S j)).card = (F.erase (S i)).card - 1 := Finset.card_erase_of_mem h2
      have hge2 : 2 ≤ F.card := by
        rw [hFcard]
        have : 2 ≤ m := by
          have := Finset.card_le_univ ({i, j} : Finset (Fin m))
          simpa [Finset.card_pair hne] using this
        omega
      calc F'.card ≤ ((F.erase (S i)).erase (S j)).card + 1 := Finset.card_insert_le _ _
        _ = F.card - 1 := by omega
        _ < F.card := by omega
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (hmin F' hF'_cov) hcard_lt)

  let I : Finset V := Finset.univ.image u
  have hI_sub : I ⊆ X := by
    intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact hS_sub j (hu_mem j)
  have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _ hadj
    · exact hind_u i j hij hadj
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hm_le : m ≤ k := hI_card ▸ hind I hI_sub hI_ind
  refine ⟨m, u, w, q, hm_le, hq, ?_, ?_, ?_, hind_u⟩
  · intro i j hne; rw [hq_supp i, hq_supp j]; exact hS_disj i j hne
  · intro j; rw [hq_supp j]; exact hS_sub j
  · intro v hv
    obtain ⟨T, hTF, hvT⟩ := hF.2.2.2.1 v hv
    refine ⟨eF.symm ⟨T, hTF⟩, ?_⟩
    rw [hq_supp]
    have heq : S (eF.symm ⟨T, hTF⟩) = T := congrArg Subtype.val (eF.apply_symm_apply ⟨T, hTF⟩)
    rwa [heq]

end ForestCoverBipartiteF5Ext
