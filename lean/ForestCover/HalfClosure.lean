-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteHalfClosure

open SimpleGraph

set_option linter.unusedSectionVars false

section BasicForest

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma isAcyclic_induce_of_indep {I : Finset V}
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (G.induce (I : Set V)).IsAcyclic := by
  intro v c hc
  have h1 : (G.induce (I : Set V)).Adj v (c.getVert 1) := by
    have := c.adj_getVert_succ (i := 0) (by
      have h3 := hc.three_le_length; omega)
    simpa using this
  exact hind v.val v.property (c.getVert 1).val (c.getVert 1).property h1

theorem isAcyclic_induce_insert_of_indep {I : Finset V} (x : V)
    (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    (G.induce ((insert x I : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hno_step : ∀ i : ℕ, i < c.length →
      (c.getVert i).val = x ∨ (c.getVert (i + 1)).val = x := by
    intro i hi
    have hadj : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := c.adj_getVert_succ hi
    have hm1 : (c.getVert i).val ∈ insert x I := (c.getVert i).property
    have hm2 : (c.getVert (i + 1)).val ∈ insert x I := (c.getVert (i + 1)).property
    simp only [Finset.mem_insert] at hm1 hm2
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd hadj (hind _ h1 _ h2)
  have h01 := hno_step 0 (by omega)
  have h23 : (c.getVert 2).val = x ∨ (c.getVert 3).val = x := hno_step 2 (by omega)
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hmem_ne : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ c.length →
      c.getVert i ≠ c.getVert j := by
    intro i j hi hij hj heq
    have hidx : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hk2 : k ≤ c.length) →
        c.support.tail.get ⟨k - 1, by rw [List.length_tail, Walk.length_support]; omega⟩ = c.getVert k := by
      intro k hk1 hk2
      rw [List.get_eq_getElem, List.getElem_tail, Walk.getVert_eq_support_getElem c hk2]
      congr 1; dsimp only; omega
    have hsub := hidx i hi (by omega)
    have hsub' := hidx j (by omega) hj
    rw [← hsub, ← hsub'] at heq
    have hval := congrArg Fin.val (List.nodup_iff_injective_get.mp hnd heq)
    dsimp only at hval
    omega
  have hx_eq : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      (c.getVert i).val = x → (c.getVert j).val = x → i = j := by
    intro i j hi1 hi2 hj1 hj2 hxi hxj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmem_ne i j hi1 hlt hj2 (Subtype.ext (hxi.trans hxj.symm))
    · exact hmem_ne j i hj1 hgt hi2 (Subtype.ext (hxj.trans hxi.symm))
  rcases h01 with h0 | h1
  · have h30 : (c.getVert c.length).val = x := by
      rw [Walk.getVert_length]; simpa [Walk.getVert_zero] using h0
    rcases h23 with h2 | h3
    · have heq := hx_eq 2 c.length (by omega) (by omega) (by omega) le_rfl h2 h30
      exact absurd heq (by omega)
    · have h12 : (c.getVert 1).val = x ∨ (c.getVert 2).val = x := hno_step 1 (by omega)
      rcases h12 with h1' | h2
      · have heq := hx_eq 1 c.length (by omega) (by omega) (by omega) le_rfl h1' h30
        exact absurd heq (by omega)
      · have heq := hx_eq 2 c.length (by omega) (by omega) (by omega) le_rfl h2 h30
        exact absurd heq (by omega)
  · rcases h23 with h2 | h3
    · have := hx_eq 1 2 (by omega) (by omega) (by omega) (by omega) h1 h2
      omega
    · have := hx_eq 1 3 (by omega) (by omega) (by omega) (by omega) h1 h3
      omega

theorem indep_add_one_le_forest [Nontrivial V] (hconn : G.Connected)
    {I : Finset V} (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    ∃ F : Finset V, (G.induce (F : Set V)).IsAcyclic ∧ F.card = I.card + 1 := by
  by_cases hI : I.Nonempty
  · by_cases hall : I = Finset.univ
    · obtain ⟨u, v, huv⟩ := exists_pair_ne V
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact absurd rfl huv
      | @cons _ w _ hadj _ =>
        exact absurd hadj (hind u (hall ▸ Finset.mem_univ u) w (hall ▸ Finset.mem_univ w))
    · have hex_out : ∃ x : V, x ∉ I := by
        by_contra h
        push Not at h
        exact hall (Finset.eq_univ_of_forall h)
      obtain ⟨x, hx⟩ := hex_out
      refine ⟨insert x I, isAcyclic_induce_insert_of_indep G x hind,
        Finset.card_insert_of_notMem hx⟩
  · obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hI0 : I = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI
    refine ⟨{u}, isAcyclic_induce_of_indep G (by simp [G.loopless.irrefl]), by simp [hI0]⟩

theorem bipartite_card_le_two_mul_f_sub_two [Nontrivial V] (hconn : G.Connected)
    {fmax : ℕ} (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ fmax)
    {A B : Finset V}
    (hindA : ∀ a ∈ A, ∀ a' ∈ A, ¬ G.Adj a a')
    (hindB : ∀ b ∈ B, ∀ b' ∈ B, ¬ G.Adj b b') :
    (A ∪ B).card + 2 ≤ 2 * fmax := by
  obtain ⟨Fa, hFa, hFac⟩ := indep_add_one_le_forest G hconn hindA
  obtain ⟨Fb, hFb, hFbc⟩ := indep_add_one_le_forest G hconn hindB
  have h1 := hf Fa hFa
  have h2 := hf Fb hFb
  have hu := Finset.card_union_le A B
  omega

end BasicForest

section PathCover

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem path_merge_of_adj_starts {u₁ w₁ u₂ w₂ : V}
    (p₁ : G.Walk u₁ w₁) (hp₁ : p₁.IsPath)
    (p₂ : G.Walk u₂ w₂) (hp₂ : p₂.IsPath)
    (hdisj : Disjoint p₁.support.toFinset p₂.support.toFinset)
    (hadj : G.Adj u₁ u₂) :
    ∃ r : G.Walk w₁ w₂, r.IsPath ∧
      r.support.toFinset = p₁.support.toFinset ∪ p₂.support.toFinset := by
  let r : G.Walk w₁ w₂ := p₁.reverse.append (Walk.cons hadj p₂)
  have hsupp : r.support = p₁.reverse.support ++ p₂.support := by
    simp [r, Walk.support_append, Walk.support_cons]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨hp₁.reverse.support_nodup, hp₂.support_nodup, fun x hx1 y hy2 hxy => ?_⟩
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr (by simpa [Walk.support_reverse] using hx1))
      (List.mem_toFinset.mpr (hxy ▸ hy2))
  refine ⟨r, hr, ?_⟩
  ext z
  simp only [List.mem_toFinset, hsupp, List.mem_append, Finset.mem_union, Walk.support_reverse,
    List.mem_reverse]

def IsFullPathCover (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, S.Nonempty) ∧
  (∀ S₁ ∈ F, ∀ S₂ ∈ F, S₁ ≠ S₂ → Disjoint S₁ S₂) ∧
  (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
  (∀ S ∈ F, ∃ u w : V, ∃ q : G.Walk u w, q.IsPath ∧ q.support.toFinset = S)

theorem exists_indep_full_pathCover_of_indep_le {k : ℕ}
    (hind : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ k) :
    ∃ (m : ℕ) (u w : Fin m → V) (q : ∀ j : Fin m, G.Walk (u j) (w j)),
      m ≤ k ∧
      (∀ j : Fin m, (q j).IsPath) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (q i).support.toFinset (q j).support.toFinset) ∧
      (∀ v : V, ∃ j : Fin m, v ∈ (q j).support.toFinset) ∧
      (∀ i j : Fin m, i ≠ j → ¬ G.Adj (u i) (u j)) := by
  classical
  let F0 : Finset (Finset V) := Finset.univ.image (fun v : V => ({v} : Finset V))
  have hF0 : IsFullPathCover G F0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.singleton_nonempty v
    · intro S₁ hS₁ S₂ hS₂ hne
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_image.mp hS₁
      obtain ⟨v₂, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
    · intro v
      exact ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, Finset.mem_singleton_self v⟩
    · intro S hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩
  let P : ℕ → Prop := fun m => ∃ F : Finset (Finset V), IsFullPathCover G F ∧ F.card = m
  have hexP : ∃ m, P m := ⟨F0.card, F0, hF0, rfl⟩
  let m := Nat.find hexP
  obtain ⟨F, hF, hFcard⟩ := Nat.find_spec hexP
  have hmin : ∀ F' : Finset (Finset V), IsFullPathCover G F' → m ≤ F'.card := fun F' hF' =>
    Nat.find_min' hexP ⟨F', hF', rfl⟩
  let eF : Fin m ≃ {S : Finset V // S ∈ F} :=
    (Fintype.equivFinOfCardEq (by simp [hFcard]; rfl)).symm
  let S : Fin m → Finset V := fun j => (eF j).val
  have hS_mem : ∀ j : Fin m, S j ∈ F := fun j => (eF j).property
  have hS_inj : Function.Injective S := fun i j hij => eF.injective (Subtype.ext hij)
  have hS_disj : ∀ i j : Fin m, i ≠ j → Disjoint (S i) (S j) := fun i j hne =>
    hF.2.1 (S i) (hS_mem i) (S j) (hS_mem j) (fun h => hne (hS_inj h))
  have hpath : ∀ j : Fin m, ∃ u w : V, ∃ q : G.Walk u w, q.IsPath ∧ q.support.toFinset = S j :=
    fun j => hF.2.2.2 (S j) (hS_mem j)
  let u : Fin m → V := fun j => Classical.choose (hpath j)
  let w : Fin m → V := fun j => Classical.choose (Classical.choose_spec (hpath j))
  let q : ∀ j : Fin m, G.Walk (u j) (w j) :=
    fun j => Classical.choose (Classical.choose_spec (Classical.choose_spec (hpath j)))
  have hq : ∀ j : Fin m, (q j).IsPath :=
    fun j => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpath j)))).1
  have hq_supp : ∀ j : Fin m, (q j).support.toFinset = S j :=
    fun j => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpath j)))).2
  have hu_mem : ∀ j : Fin m, u j ∈ S j := fun j => by
    rw [← hq_supp j]; exact List.mem_toFinset.mpr (q j).start_mem_support
  have hu_inj : Function.Injective u := fun i j hij => by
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
    have hF'_cov : IsFullPathCover G F' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T hT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT
        rcases hT with rfl | ⟨_, _, hTF⟩
        · exact (hF.1 (S i) (hS_mem i)).mono Finset.subset_union_left
        · exact hF.1 T hTF
      · intro T1 hT1 T2 hT2 hneT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT1 hT2
        rcases hT1 with rfl | ⟨hnj1, hni1, hTF1⟩ <;> rcases hT2 with rfl | ⟨hnj2, hni2, hTF2⟩
        · exact absurd rfl hneT
        · exact Finset.disjoint_union_left.mpr
            ⟨hF.2.1 (S i) (hS_mem i) T2 hTF2 (Ne.symm hni2),
             hF.2.1 (S j) (hS_mem j) T2 hTF2 (Ne.symm hnj2)⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hF.2.1 T1 hTF1 (S i) (hS_mem i) hni1,
             hF.2.1 T1 hTF1 (S j) (hS_mem j) hnj1⟩
        · exact hF.2.1 T1 hTF1 T2 hTF2 hneT
      · intro v
        obtain ⟨T, hTF, hvT⟩ := hF.2.2.1 v
        by_cases h1 : T = S i
        · subst h1; exact ⟨U, Finset.mem_insert_self _ _, Finset.mem_union_left _ hvT⟩
        · by_cases h2 : T = S j
          · subst h2; exact ⟨U, Finset.mem_insert_self _ _, Finset.mem_union_right _ hvT⟩
          · exact ⟨T, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hTF⟩⟩), hvT⟩
      · intro T hT
        simp only [F', Finset.mem_insert, Finset.mem_erase] at hT
        rcases hT with rfl | ⟨_, _, hTF⟩
        · exact ⟨w i, w j, r, hr, hrs_U⟩
        · exact hF.2.2.2 T hTF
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
    have hlt_m : F'.card < m := by
      have : F.card = m := hFcard
      omega
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (hmin F' hF'_cov) hlt_m)
  let I : Finset V := Finset.univ.image u
  have hI_ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb hadj
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    by_cases hij : i = j
    · subst hij; exact G.loopless.irrefl _ hadj
    · exact hind_u i j hij hadj
  have hI_card : I.card = m := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin]
  have hm_le : m ≤ k := hI_card ▸ hind I hI_ind
  refine ⟨m, u, w, q, hm_le, hq, ?_, ?_, hind_u⟩
  · intro i j hne; rw [hq_supp i, hq_supp j]; exact hS_disj i j hne
  · intro v
    obtain ⟨T, hTF, hvT⟩ := hF.2.2.1 v
    refine ⟨eF.symm ⟨T, hTF⟩, ?_⟩
    rw [hq_supp]
    have heq : S (eF.symm ⟨T, hTF⟩) = T := congrArg Subtype.val (eF.apply_symm_apply ⟨T, hTF⟩)
    rwa [heq]

theorem forestCoverBipartite_of_b_le_f [Nontrivial V] (hconn : G.Connected)
    {fmax b : ℕ}
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ fmax)
    (hb : b ≤ fmax) :
    ∃ (m : ℕ) (u w : Fin m → V) (q : ∀ j : Fin m, G.Walk (u j) (w j)),
      (∀ j : Fin m, (q j).IsPath) ∧
      (∀ i j : Fin m, i ≠ j → Disjoint (q i).support.toFinset (q j).support.toFinset) ∧
      (∀ v : V, ∃ j : Fin m, v ∈ (q j).support.toFinset) ∧
      m + b + 1 ≤ 2 * fmax := by
  have hind : ∀ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ fmax - 1 := by
    intro I hI
    obtain ⟨F, hFa, hFc⟩ := indep_add_one_le_forest G hconn hI
    have := hf F hFa
    omega
  obtain ⟨m, u, w, q, hm_le, hq, hdisj, hcov, _⟩ :=
    exists_indep_full_pathCover_of_indep_le G hind
  refine ⟨m, u, w, q, hq, hdisj, hcov, ?_⟩
  have hf_pos : 1 ≤ fmax := by
    obtain ⟨v0⟩ := (inferInstance : Nonempty V)
    have := hf {v0} (isAcyclic_induce_of_indep G (by simp [G.loopless.irrefl]))
    simpa using this
  omega

end PathCover

end ForestCoverBipartiteHalfClosure
