-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. Unconditional closure lemmas and f <= 5 theorem.
import ForestCover.Bounds
import ForestCover.Cycle
import ForestCover.F5Ext
import ForestCover.K44F5HamCycle
import ForestCover.R1Close
import ForestCover.KkkPath

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCover

open SimpleGraph

section GraphClosure

variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma pathCoverSet_nonempty :
    {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}.Nonempty := by
  let F0 : Finset (Finset V) := Finset.univ.image (fun v : V => ({v} : Finset V))
  refine ⟨F0.card, F0, rfl, ?_, ?_, ?_⟩
  · intro S hS T hT hne
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
  · intro v
    exact ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
  · intro S hS
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨v, v, Walk.nil, Walk.IsPath.nil, by simp⟩

private lemma f_bddAbove :
    BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
  ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩

private lemma b_bddAbove :
    BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).Colorable 2} :=
  ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩

private lemma b_nonempty :
    {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).Colorable 2}.Nonempty :=
  ⟨0, ∅, rfl, ⟨Coloring.mk (fun v => False.elim (by simpa using v.2))
    (fun {a} => False.elim (by simpa using a.2))⟩⟩

private lemma f_bound_of_le {k : ℕ} (hf : f G ≤ k) :
    ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k := fun F hF =>
  (le_csSup (f_bddAbove G) ⟨F, rfl, hF⟩).trans hf

private lemma exists_fullPathCover_of_p_eq {m : ℕ} (hm : p G = m) :
    ∃ C : ForestCoverBipartiteR1Reduction.FullPathCover G m,
      ¬ ∃ _C' : ForestCoverBipartiteR1Reduction.FullPathCover G (m - 1), True := by
  have hmem := Nat.sInf_mem (pathCoverSet_nonempty G)
  change ∃ F : Finset (Finset V), F.card = p G ∧ _ at hmem
  rw [hm] at hmem
  obtain ⟨F, hFcard, hFdisj, hFcov, hFpath⟩ := hmem
  let eF : Fin m ≃ {S : Finset V // S ∈ F} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hFcard])).symm
  let S : Fin m → Finset V := fun i => (eF i).val
  have hS_mem : ∀ i : Fin m, S i ∈ F := fun i => (eF i).property
  have hS_inj : Function.Injective S := fun i j h => eF.injective (Subtype.ext h)
  choose u w q hq hq_supp using fun i : Fin m => hFpath (S i) (hS_mem i)
  refine ⟨⟨u, w, q, hq, ?_, ?_⟩, ?_⟩
  · intro i j hne
    rw [hq_supp i, hq_supp j]
    exact hFdisj (S i) (hS_mem i) (S j) (hS_mem j) (fun h => hne (hS_inj h))
  · intro v
    obtain ⟨T, hTF, hvT⟩ := hFcov v
    refine ⟨eF.symm ⟨T, hTF⟩, ?_⟩
    rw [hq_supp]
    have heq : S (eF.symm ⟨T, hTF⟩) = T := congrArg Subtype.val (eF.apply_symm_apply ⟨T, hTF⟩)
    rwa [heq]
  · rintro ⟨C', _⟩
    have hm_pos : 1 ≤ m := by
      obtain ⟨v0⟩ := (inferInstance : Nonempty V)
      obtain ⟨T, hTF, _⟩ := hFcov v0
      have : 0 < F.card := Finset.card_pos.mpr ⟨T, hTF⟩
      omega
    let F' : Finset (Finset V) := Finset.univ.image (fun i : Fin (m - 1) => (C'.p i).support.toFinset)
    have hF'_mem : F'.card ∈ {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} := by
      refine ⟨F', rfl, ?_, ?_, ?_⟩
      · intro S1 hS1 S2 hS2 hne
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS2
        exact C'.disj i j (fun hij => hne (by subst hij; rfl))
      · intro v
        obtain ⟨i, hi⟩ := C'.cover v
        exact ⟨(C'.p i).support.toFinset, Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
      · intro T hT
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
        exact ⟨C'.u i, C'.w i, C'.p i, C'.hp i, rfl⟩
    have hle : p G ≤ F'.card := Nat.sInf_le hF'_mem
    have hcard : F'.card ≤ m - 1 := by
      calc F'.card ≤ (Finset.univ : Finset (Fin (m - 1))).card := Finset.card_image_le
        _ = m - 1 := Fintype.card_fin _
    omega

private lemma colorable_two_split {S : Finset V} (hcol : (G.induce (S : Set V)).Colorable 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧
      G.IsIndepSet (A : Set V) ∧ G.IsIndepSet (B : Set V) := by
  obtain ⟨col⟩ := hcol
  let A : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 0)
  let B : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp hvA
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvB
    exact absurd (h0.symm.trans h1) (by decide)
  have hunion : A ∪ B = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases (show col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 by have := col ⟨v, hv⟩; omega) with h0 | h1
      · exact Or.inl ⟨hv, hv, h0⟩
      · exact Or.inr ⟨hv, hv, h1⟩
  have hA : G.IsIndepSet (A : Set V) := by
    intro u hu v hv _ hadj
    obtain ⟨_, huS, hu0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    obtain ⟨_, hvS, hv0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu0.trans hv0.symm)
  have hB : G.IsIndepSet (B : Set V) := by
    intro u hu v hv _ hadj
    obtain ⟨_, huS, hu1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    obtain ⟨_, hvS, hv1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hv)
    exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu1.trans hv1.symm)
  exact ⟨A, B, hdisj, hunion, hA, hB⟩

theorem near_equality_conjecture40 (hc : G.Connected) (hp : 2 ≤ p G) (hf : f G ≤ p G + 2) :
    b G ≤ p G + 3 ∧ p G + b G + 1 ≤ 2 * f G := by
  obtain ⟨C, hmin⟩ := exists_fullPathCover_of_p_eq G rfl
  have hf' : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ p G + 2 :=
    f_bound_of_le G hf
  have hb : b G ≤ p G + 3 := by
    refine csSup_le (b_nonempty G) ?_
    rintro k ⟨S, rfl, hcol⟩
    obtain ⟨A, B, _, hunion, iA, iB⟩ := colorable_two_split G hcol
    rw [← hunion]
    exact near_equality G hc hp C hmin hf' iA iB
  have hgap := cover_gap G hc hp
  exact ⟨hb, by omega⟩

theorem failure_gap_three (hc : G.Connected) (bad : 2 * f G < p G + b G + 1) :
    2 ≤ p G ∧ p G + 3 ≤ f G := by
  have hp2 : 2 ≤ p G := by
    by_contra hlt
    have := ForestCoverBipartiteReduction.forestCoverBipartite_of_p_le_one G (p := p G) (by omega)
    dsimp only at this
    change p G + b G + 1 ≤ 2 * f G at this
    omega
  refine ⟨hp2, ?_⟩
  by_contra hlt
  have hok := (near_equality_conjecture40 G hc hp2 (by omega)).2
  omega

theorem hamiltonian_path_of_k44_forest_le_five (hc : G.Connected) (hf : f G ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  have hf' := f_bound_of_le G hf
  obtain ⟨c, hc_inj, hc_mem, _, hc_adj⟩ :=
    ForestCoverBipartiteK44F5HamCycle.k44_f_le_five_has_ham_cycle G
      hA hB hdisj hindA hindB (fun S _ hS => hf' S hS)
  have hstep : ∀ i : Fin 8, G.Adj (c i) (c (i + 1)) := by
    intro i
    have h := hc_adj i
    have hidx : (⟨(i.val + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i + 1 := by
      fin_cases i <;> rfl
    rwa [hidx] at h
  have halt : ∀ (i : Fin 8), (c i ∈ A → c (i + 1) ∈ B) ∧ (c i ∈ B → c (i + 1) ∈ A) := by
    intro i
    constructor
    · intro hiA
      exact (Finset.mem_union.mp (hc_mem (i + 1))).resolve_left (fun h => hindA _ hiA _ h (hstep i))
    · intro hiB
      exact (Finset.mem_union.mp (hc_mem (i + 1))).resolve_right (fun h => hindB _ hiB _ h (hstep i))
  have hpar : (∀ i ∈ EvenIdx, c i ∈ A) ∧
              (∀ i ∈ OddIdx, c i ∈ B) ∨
              (∀ i ∈ EvenIdx, c i ∈ B) ∧
              (∀ i ∈ OddIdx, c i ∈ A) := by
    rcases Finset.mem_union.mp (hc_mem 0) with h0A | h0B
    · left
      have h1 : c 1 ∈ B := (halt 0).1 h0A
      have h2 : c 2 ∈ A := (halt 1).2 h1
      have h3 : c 3 ∈ B := (halt 2).1 h2
      have h4 : c 4 ∈ A := (halt 3).2 h3
      have h5 : c 5 ∈ B := (halt 4).1 h4
      have h6 : c 6 ∈ A := (halt 5).2 h5
      have h7 : c 7 ∈ B := (halt 6).1 h6
      constructor <;> intro i hi <;> fin_cases i <;>
        simp [EvenIdx, OddIdx] at hi <;> assumption
    · right
      have h1 : c 1 ∈ A := (halt 0).2 h0B
      have h2 : c 2 ∈ B := (halt 1).1 h1
      have h3 : c 3 ∈ A := (halt 2).2 h2
      have h4 : c 4 ∈ B := (halt 3).1 h3
      have h5 : c 5 ∈ A := (halt 4).2 h4
      have h6 : c 6 ∈ B := (halt 5).1 h5
      have h7 : c 7 ∈ A := (halt 6).2 h6
      constructor <;> intro i hi <;> fin_cases i <;>
        simp [EvenIdx, OddIdx] at hi <;> assumption
  have hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx,
      ¬ G.Adj (c i) (c j) := by
    rcases hpar with ⟨hE, _⟩ | ⟨hE, _⟩
    · intro i hi j hj; exact hindA _ (hE i hi) _ (hE j hj)
    · intro i hi j hj; exact hindB _ (hE i hi) _ (hE j hj)
  have hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx,
      ¬ G.Adj (c i) (c j) := by
    rcases hpar with ⟨_, hO⟩ | ⟨_, hO⟩
    · intro i hi j hj; exact hindB _ (hO i hi) _ (hO j hj)
    · intro i hi j hj; exact hindA _ (hO i hi) _ (hO j hj)
  have hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) := by
    intro I hI hindI
    have hle := ForestCoverBipartiteF5.indep_le_four_of_connected_forest_le_five G hc hf hindI
    omega
  have hno6 : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic := by
    intro S hS hacyc
    have hle := hf' S hacyc
    omega
  let X : Finset V := Finset.univ \ (A ∪ B)
  obtain ⟨m, u, w, q, hm, hq, hdisj_q, hsub_q, hcov_q, hind_u⟩ :=
    ForestCoverBipartiteF5Ext.exists_indep_pathCover_of_indep_le G X 4
      (fun I _ hindI => ForestCoverBipartiteF5.indep_le_four_of_connected_forest_le_five G hc hf hindI)
  have hout_q : ∀ j : Fin m, ∀ i : Fin 8, c i ∉ (q j).support.toFinset := by
    intro j i hmem
    exact (Finset.mem_sdiff.mp (hsub_q j hmem)).2 (hc_mem i)
  have hcov : ∀ v : V, (∀ i : Fin 8, v ≠ c i) → ∃ j : Fin m, v ∈ (q j).support.toFinset := by
    intro v hv
    refine hcov_q v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvAB => ?_⟩)
    have hsurj : ∀ z ∈ A ∪ B, ∃ i, c i = z := by
      have himg : Finset.univ.image c = A ∪ B :=
        Finset.eq_of_subset_of_card_le
          (fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hc_mem i)
          (by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin,
                Finset.card_union_of_disjoint hdisj, hA, hB])
      intro z hz
      exact Finset.mem_image.mp (himg.symm ▸ hz) |>.imp fun i h => h.2
    obtain ⟨i, hi⟩ := hsurj v hvAB
    exact hv i hi.symm
  exact cycle8_absorption G hc_inj hstep hc_even hc_odd hno5_ind hno6 hm u w q hq hdisj_q hout_q hcov hind_u

theorem forest_le_five (hc : G.Connected) (hf : f G ≤ 5) :
    p G + b G + 1 ≤ 2 * f G := by
  by_cases hf4 : f G ≤ 4
  · exact ForestCoverBipartiteF4.forestCoverBipartite_of_forest_le_four G hc hf4
  · have hf5 : f G = 5 := by omega
    by_contra hnot
    have bad : 2 * f G < p G + b G + 1 := by omega
    have hgap := failure_gap_three G hc bad
    have htight := tight_five G hc hf5 bad
    have hpair : p G = 2 ∧ b G = 8 := by rcases htight with h | h | h <;> omega
    have hb_mem := Nat.sSup_mem (b_nonempty G) (b_bddAbove G)
    change ∃ S : Finset V, S.card = b G ∧ (G.induce (S : Set V)).Colorable 2 at hb_mem
    rw [hpair.2] at hb_mem
    obtain ⟨S, hS8, hcol⟩ := hb_mem
    obtain ⟨A, B, hdisj, _, hA4, hB4, hindA, hindB⟩ :=
      ForestCoverBipartiteF5.bipartite_eq_eight_parts_four_four G hc hf hS8 hcol
    obtain ⟨a, b', r, hr, hrs⟩ := hamiltonian_path_of_k44_forest_le_five G hc hf hdisj hA4 hB4 hindA hindB
    have h1_mem : 1 ∈ {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} := by
      refine ⟨{Finset.univ}, Finset.card_singleton _, ?_, ?_, ?_⟩
      · intro T1 hT1 T2 hT2 hne
        rw [Finset.mem_singleton.mp hT1, Finset.mem_singleton.mp hT2] at hne
        exact False.elim (hne rfl)
      · intro v
        exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩
      · intro T hT
        rw [Finset.mem_singleton.mp hT]
        exact ⟨a, b', r, hr, hrs⟩
    have hple1 : p G ≤ 1 := Nat.sInf_le h1_mem
    omega

theorem two_path_obstruction_five (hc : G.Connected) (hp : p G = 2)
    (bad : 2 * f G < p G + b G + 1) :
    ∃ k : ℕ, 5 ≤ k ∧ b G = 2 * k ∧ f G = k + 1 := by
  obtain ⟨k, _, hb, hf⟩ := two_path_obstruction G hc hp bad
  refine ⟨k, ?_, hb, hf⟩
  by_contra! hk
  have hs := forest_le_five G hc (show f G ≤ 5 by omega)
  omega

theorem tight_six (hc : G.Connected) (hf : f G = 6) (bad : 2 * f G < p G + b G + 1) :
    (p G = 2 ∧ b G = 10) ∨ (p G = 3 ∧ b G = 9) ∨ (p G = 3 ∧ b G = 10) := by
  have hb : b G + 2 ≤ 2 * f G := ForestCoverBipartiteF4.bipartite_add_two_le_two_mul_forest G hc
  have ⟨hp2, hp3⟩ := failure_gap_three G hc bad
  omega

end GraphClosure

section CompleteBipartiteCore

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem exists_indep_both_ends_pathCover_of_indep_le (X : Finset V) (k : ℕ)
    (hind : ∀ I : Finset V, I ⊆ X → (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ k) :
    ∃ (m : ℕ) (u w : Fin m → V) (q : ∀ j : Fin m, G.Walk (u j) (w j)),
      m ≤ k ∧
      Function.Injective u ∧ Function.Injective w ∧
      (∀ j : Fin m, (q j).IsPath) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint (q j₁).support.toFinset (q j₂).support.toFinset) ∧
      (∀ j : Fin m, (q j).support.toFinset ⊆ X) ∧
      (∀ v ∈ X, ∃ j : Fin m, v ∈ (q j).support.toFinset) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) ∧
      (∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → ¬ G.Adj (w j₁) (w j₂)) := by
  classical
  have hex : ∃ m : ℕ, ∃ F : Finset (Finset V),
      ForestCoverBipartiteF5Ext.IsPathCoverOf G X F ∧ F.card = m := by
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
  have hmin : ∀ F' : Finset (Finset V),
      ForestCoverBipartiteF5Ext.IsPathCoverOf G X F' → F.card ≤ F'.card := by
    intro F' hF'; rw [hFcard]; exact Nat.find_min' hex ⟨F', hF', rfl⟩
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
  have hw_mem : ∀ j : Fin m, w j ∈ S j := fun j =>
    hq_supp j ▸ List.mem_toFinset.mpr (q j).end_mem_support
  have hu_inj : Function.Injective u := fun i j hij => by
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj i j hne) (hu_mem i) (hij ▸ hu_mem j)
  have hw_inj : Function.Injective w := fun i j hij => by
    by_contra hne
    exact Finset.disjoint_left.mp (hS_disj i j hne) (hw_mem i) (hij ▸ hw_mem j)
  have hno_merge : ∀ (i j : Fin m), i ≠ j →
      (∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = S i ∪ S j) → False := by
    intro i j hne ⟨a, b, r, hr, hrs_U⟩
    let U : Finset V := S i ∪ S j
    let F' : Finset (Finset V) := insert U ((F.erase (S i)).erase (S j))
    have hF'_cov : ForestCoverBipartiteF5Ext.IsPathCoverOf G X F' := by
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
        · exact ⟨a, b, r, hr, hrs_U⟩
        · exact hF.2.2.2.2 T hTF
    have hcard_lt : F'.card < F.card := by
      have h1 : S i ∈ F := hS_mem i
      have h2 : S j ∈ F.erase (S i) := Finset.mem_erase.mpr ⟨fun h => hne (hS_inj h).symm, hS_mem j⟩
      have hce1 : (F.erase (S i)).card = F.card - 1 := Finset.card_erase_of_mem h1
      have hce2 : ((F.erase (S i)).erase (S j)).card = (F.erase (S i)).card - 1 := Finset.card_erase_of_mem h2
      have hge2 : 2 ≤ F.card := by
        rw [hFcard]
        have := Finset.card_le_univ ({i, j} : Finset (Fin m))
        simp [Finset.card_pair hne] at this; exact this
      calc F'.card ≤ ((F.erase (S i)).erase (S j)).card + 1 := Finset.card_insert_le _ _
        _ = F.card - 1 := by omega
        _ < F.card := by omega
    exact Nat.lt_irrefl _ (lt_of_le_of_lt (hmin F' hF'_cov) hcard_lt)
  have hind_u : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (u i) (u j) := by
    intro i j hne hadj
    have hdisj_ij : Disjoint (q i).support.toFinset (q j).support.toFinset := by
      rw [hq_supp i, hq_supp j]; exact hS_disj i j hne
    obtain ⟨r, hr, hrs⟩ := ForestCoverBipartiteF5Ext.path_merge_of_adj_starts G (q i) (hq i) (q j) (hq j) hdisj_ij hadj
    exact hno_merge i j hne ⟨w i, w j, r, hr, by rw [hrs, hq_supp i, hq_supp j]⟩
  have hind_w : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (w i) (w j) := by
    intro i j hne hadj
    have ⟨hri, hsi⟩ := ForestCoverBipartiteF5Ext.isPath_reverse_toFinset G (hq i)
    have ⟨hrj, hsj⟩ := ForestCoverBipartiteF5Ext.isPath_reverse_toFinset G (hq j)
    have hdisj_ij : Disjoint (q i).reverse.support.toFinset (q j).reverse.support.toFinset := by
      rw [hsi, hsj, hq_supp i, hq_supp j]; exact hS_disj i j hne
    obtain ⟨r, hr, hrs⟩ := ForestCoverBipartiteF5Ext.path_merge_of_adj_starts G
      (q i).reverse hri (q j).reverse hrj hdisj_ij hadj
    exact hno_merge i j hne ⟨u i, u j, r, hr, by rw [hrs, hsi, hsj, hq_supp i, hq_supp j]⟩
  have hm_le : m ≤ k := by
    have hcard := hind (Finset.univ.image u)
      (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact hS_sub j (hu_mem j))
      (fun a ha b hb hadj => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _ hadj
        · exact hind_u i j hij hadj)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  refine ⟨m, u, w, q, hm_le, hu_inj, hw_inj, hq, ?_, ?_, ?_, hind_u, hind_w⟩
  · intro i j hne; rw [hq_supp i, hq_supp j]; exact hS_disj i j hne
  · intro j; rw [hq_supp j]; exact hS_sub j
  · intro v hv
    obtain ⟨T, hTF, hvT⟩ := hF.2.2.2.1 v hv
    refine ⟨eF.symm ⟨T, hTF⟩, ?_⟩
    rw [hq_supp]
    have heq : S (eF.symm ⟨T, hTF⟩) = T := congrArg Subtype.val (eF.apply_symm_apply ⟨T, hTF⟩)
    rwa [heq]

theorem kkk_hamiltonian_of_indep_le {k : ℕ} (hk : 1 ≤ k)
    (hno_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k)
    {A B : Finset V} (hcardA : A.card = k) (hcardB : B.card = k)
    (hdisj : Disjoint A B)
    (hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hindB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hkk : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y) :
    ∃ s t : V, ∃ r : G.Walk s t, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  let X : Finset V := Finset.univ \ (A ∪ B)
  obtain ⟨m, u, w, q, _, hu_inj, hw_inj, hq, hq_disj, hq_sub, hq_cov, hind_u, hind_w⟩ :=
    exists_indep_both_ends_pathCover_of_indep_le G X k (fun I _ hI => hno_ind I hI)
  refine ForestCoverBipartiteKkkPath.kkk_indep_ends_hamiltonian G hk hno_ind
    hcardA hcardB hdisj hindA hindB hkk hu_inj hw_inj hind_u hind_w q hq ?_ ?_ hq_disj ?_
  · intro j x hx hA
    exact (Finset.mem_sdiff.mp (hq_sub j hx)).2 (Finset.mem_union_left B hA)
  · intro j x hx hB
    exact (Finset.mem_sdiff.mp (hq_sub j hx)).2 (Finset.mem_union_right A hB)
  · intro x hxA hxB
    exact hq_cov x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxA, hxB]⟩)

end CompleteBipartiteCore

end ForestCover
