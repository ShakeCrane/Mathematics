-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

open Classical
open scoped Classical

namespace ForestCoverBipartiteR3Base

variable {V : Type*} [Fintype V] [DecidableEq V]

structure FullPathCover (G : SimpleGraph V) (m : ℕ) where
  u : Fin m → V
  w : Fin m → V
  p : ∀ i : Fin m, G.Walk (u i) (w i)
  isPath : ∀ i : Fin m, (p i).IsPath
  disj : ∀ i j : Fin m, i ≠ j → Disjoint (p i).support.toFinset (p j).support.toFinset
  cover : ∀ v : V, ∃ i : Fin m, v ∈ (p i).support.toFinset

def singletonIdx {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => (C.p i).length = 0)

def nonTrivIdx {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) : Finset (Fin m) :=
  Finset.univ.filter (fun i : Fin m => (C.p i).length ≠ 0)

def singletonVerts {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) : Finset V :=
  (singletonIdx C).image C.u

private lemma walk_support_of_length_zero {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (h : p.length = 0) : p.support = [a] := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at h

omit [Fintype V] in
lemma singletonIdx_card_add_nonTrivIdx_card {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) :
    (singletonIdx C).card + (nonTrivIdx C).card = m := by
  have hunion : singletonIdx C ∪ nonTrivIdx C = Finset.univ := by
    ext i; simp [singletonIdx, nonTrivIdx]; tauto
  have hdisj : Disjoint (singletonIdx C) (nonTrivIdx C) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_fin]

omit [Fintype V] in
lemma cover_u_injective {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) :
    Function.Injective C.u := by
  intro i j hij; by_contra hne
  have h1 : C.u i ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (C.p i).start_mem_support
  have h2 : C.u i ∈ (C.p j).support.toFinset := by
    rw [hij]; exact List.mem_toFinset.mpr (C.p j).start_mem_support
  exact Finset.disjoint_left.mp (C.disj i j hne) h1 h2

lemma singletonVerts_card {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m) :
    (singletonVerts C).card = (singletonIdx C).card :=
  Finset.card_image_of_injective _ (cover_u_injective C)

theorem r3_non_singleton_bip_card {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m)
    {B : Finset V} (hBcard : m + 6 ≤ B.card) :
    (nonTrivIdx C).card + 6 ≤ (B \ singletonVerts C).card ∧ 1 ≤ (nonTrivIdx C).card := by
  have hpart := singletonIdx_card_add_nonTrivIdx_card C
  have hScard := singletonVerts_card C
  have hsdiff : (B \ singletonVerts C).card + (B ∩ singletonVerts C).card = B.card :=
    Finset.card_sdiff_add_card_inter B (singletonVerts C)
  have hinter : (B ∩ singletonVerts C).card ≤ (singletonVerts C).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hge : (nonTrivIdx C).card + 6 ≤ (B \ singletonVerts C).card := by omega
  refine ⟨hge, ?_⟩
  by_contra h0
  have hK0 : (nonTrivIdx C).card = 0 := by omega
  have hS_eq_m : (singletonIdx C).card = m := by omega
  have hcov_S : ∀ v : V, v ∈ singletonVerts C := by
    intro v
    obtain ⟨i, hi⟩ := C.cover v
    have hi_len : (C.p i).length = 0 := by
      by_contra hne
      have : i ∈ nonTrivIdx C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have := Finset.card_pos.mpr ⟨i, this⟩
      omega
    have hv_eq : v = C.u i := by
      have hp := List.mem_toFinset.mp hi
      rw [walk_support_of_length_zero (C.p i) hi_len] at hp
      exact List.mem_singleton.mp hp
    exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_len⟩, hv_eq.symm⟩
  have hB_le : B.card ≤ m := by
    calc B.card ≤ (singletonVerts C).card := Finset.card_le_card (fun v _ => hcov_S v)
      _ = m := by omega
  omega

theorem r3_indep_part_le_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℕ} (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ f)
    {C0 : Finset V} {v : V} (hind : G.IsIndepSet (C0 : Set V)) (hv_not : v ∉ C0)
    (hle1 : ∀ a1 ∈ C0, ∀ a2 ∈ C0, G.Adj v a1 → G.Adj v a2 → a1 = a2) :
    C0.card + 1 ≤ f := by
  have hacyc : (G.induce ((insert v C0 : Finset V) : Set V)).IsAcyclic := by
    intro w0 c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hls : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htl : c.support.tail.length = c.length := by simp [hls]
    have hget : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ c.length),
        c.support.tail[k - 1]'(by omega) = c.getVert k := by
      intro k hk1 hk2
      rw [List.getElem_tail]
      have := SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : k ≤ c.length)
      simp only [Nat.sub_add_cancel hk1]; exact this.symm
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
    have hmem : ∀ i : ℕ, (c.getVert i).val = v ∨ (c.getVert i).val ∈ C0 := fun i =>
      Finset.mem_insert.mp (c.getVert i).property
    have hno_v : ∀ i : ℕ, 1 ≤ i → i ≤ c.length → (c.getVert i).val ≠ v := by
      intro i hi1 hi2 hiv
      have hadj1 : G.Adj (c.getVert (i - 1)).val (c.getVert i).val := by
        have h := c.adj_getVert_succ (i := i - 1) (by omega)
        have hsub : i - 1 + 1 = i := by omega
        rwa [hsub] at h
      by_cases hlt : i < c.length
      · have hadj2 : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := c.adj_getVert_succ hlt
        have hp : (c.getVert (i - 1)).val ∈ C0 :=
          (hmem (i - 1)).resolve_left (fun h => G.loopless.irrefl v (by rwa [hiv, h] at hadj1))
        have hn : (c.getVert (i + 1)).val ∈ C0 :=
          (hmem (i + 1)).resolve_left (fun h => G.loopless.irrefl v (by rwa [hiv, h] at hadj2))
        have heq : c.getVert (i - 1) = c.getVert (i + 1) :=
          Subtype.ext (hle1 _ hp _ hn (by rw [hiv] at hadj1; exact hadj1.symm)
            (by rwa [hiv] at hadj2))
        by_cases hi2' : 2 ≤ i
        · have := hinj (a₁ := ⟨i - 1 - 1, by omega⟩) (a₂ := ⟨i + 1 - 1, by omega⟩)
            (by
              have g1 := hget (i - 1) (by omega) (by omega)
              have g2 := hget (i + 1) (by omega) (by omega)
              dsimp at g1 g2 ⊢; rw [g1, g2]; exact heq)
          have := congrArg Fin.val this; dsimp at this; omega
        · have hi_eq : i = 1 := by omega
          subst hi_eq
          have heq' : c.getVert c.length = c.getVert 2 := by
            simpa [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using heq
          have := hinj (a₁ := ⟨c.length - 1, by omega⟩) (a₂ := ⟨2 - 1, by omega⟩)
            (by dsimp; rw [hget c.length (by omega) (by omega), hget 2 (by omega) (by omega)]; exact heq')
          have := congrArg Fin.val this; dsimp at this; omega
      · have hieq : i = c.length := by omega
        subst hieq
        have hadj2 : G.Adj (c.getVert c.length).val (c.getVert 1).val := by
          have := c.adj_getVert_succ (i := 0) (by omega)
          simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using this
        have hp : (c.getVert (c.length - 1)).val ∈ C0 :=
          (hmem (c.length - 1)).resolve_left (fun h => G.loopless.irrefl v (by rwa [hiv, h] at hadj1))
        have hn : (c.getVert 1).val ∈ C0 :=
          (hmem 1).resolve_left (fun h => G.loopless.irrefl v (by rwa [hiv, h] at hadj2))
        have heq : c.getVert (c.length - 1) = c.getVert 1 :=
          Subtype.ext (hle1 _ hp _ hn (by rw [hiv] at hadj1; exact hadj1.symm)
            (by rwa [hiv] at hadj2))
        have := hinj (a₁ := ⟨c.length - 1 - 1, by omega⟩) (a₂ := ⟨1 - 1, by omega⟩)
          (by dsimp; rw [hget (c.length - 1) (by omega) (by omega), hget 1 (by omega) (by omega)]; exact heq)
        have := congrArg Fin.val this; dsimp at this; omega
    have h1 : (c.getVert 1).val ∈ C0 := (hmem 1).resolve_left (hno_v 1 (by omega) (by omega))
    have h2 : (c.getVert 2).val ∈ C0 := (hmem 2).resolve_left (hno_v 2 (by omega) (by omega))
    have hadj : G.Adj (c.getVert 1).val (c.getVert 2).val := c.adj_getVert_succ (by omega)
    exact hind h1 h2 (G.ne_of_adj hadj) hadj
  have := hf (insert v C0) hacyc
  rwa [Finset.card_insert_of_notMem hv_not] at this

theorem r3_k1_bip_split_on_path {G : SimpleGraph V} {m : ℕ} (C : FullPathCover G m)
    {i₀ : Fin m} (hothers : ∀ i : Fin m, i ≠ i₀ → (C.p i).length = 0)
    (hi₀_ne : (C.p i₀).length ≠ 0)
    {B C0 C1 : Finset V} (hB : B = C0 ∪ C1) (hBcard : m + 6 ≤ B.card) :
    7 ≤ (B ∩ (C.p i₀).support.toFinset).card ∧
      (4 ≤ (C0 ∩ (C.p i₀).support.toFinset).card ∨
       4 ≤ (C1 ∩ (C.p i₀).support.toFinset).card) := by
  have hK_eq : nonTrivIdx C = {i₀} := by
    ext i; simp only [nonTrivIdx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hne; by_contra h; exact hne (hothers i h)
    · rintro rfl; exact hi₀_ne
  have hK_card : (nonTrivIdx C).card = 1 := by rw [hK_eq, Finset.card_singleton]
  have hge := (r3_non_singleton_bip_card C hBcard).1
  have hsub : B \ singletonVerts C ⊆ B ∩ (C.p i₀).support.toFinset := by
    intro v hv
    have hvB : v ∈ B := (Finset.mem_sdiff.mp hv).1
    have hvnotS : v ∉ singletonVerts C := (Finset.mem_sdiff.mp hv).2
    obtain ⟨i, hi⟩ := C.cover v
    by_cases heq : i = i₀
    · subst heq; exact Finset.mem_inter.mpr ⟨hvB, hi⟩
    · have hlen := hothers i heq
      have hveq : v = C.u i := List.mem_singleton.mp
        (by rw [← walk_support_of_length_zero (C.p i) hlen]; exact List.mem_toFinset.mp hi)
      exact absurd (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlen⟩, hveq.symm⟩) hvnotS
  have h7 : 7 ≤ (B ∩ (C.p i₀).support.toFinset).card :=
    (by omega : 7 ≤ (B \ singletonVerts C).card).trans (Finset.card_le_card hsub)
  refine ⟨h7, ?_⟩
  have hunion : B ∩ (C.p i₀).support.toFinset =
      (C0 ∩ (C.p i₀).support.toFinset) ∪ (C1 ∩ (C.p i₀).support.toFinset) := by
    rw [hB, Finset.union_inter_distrib_right]
  have hle : (B ∩ (C.p i₀).support.toFinset).card ≤
      (C0 ∩ (C.p i₀).support.toFinset).card + (C1 ∩ (C.p i₀).support.toFinset).card := by
    rw [hunion]; exact Finset.card_union_le _ _
  omega

end ForestCoverBipartiteR3Base
