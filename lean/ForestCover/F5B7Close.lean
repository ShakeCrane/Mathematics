-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.F5B7
import Mathlib.Algebra.BigOperators.Fin

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5B7Close

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open SimpleGraph

section PathSplicing

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

private lemma path_append_edge {a b c d : V}
    (p1 : G.Walk a b) (hp1 : p1.IsPath)
    (p2 : G.Walk c d) (hp2 : p2.IsPath)
    (hbc : G.Adj b c)
    (hdisj : Disjoint p1.support.toFinset p2.support.toFinset) :
    ∃ r : G.Walk a d, r.IsPath ∧
      r.support.toFinset = p1.support.toFinset ∪ p2.support.toFinset := by
  let q : G.Walk b d := Walk.cons hbc p2
  have hq_path : q.IsPath := by
    refine Walk.IsPath.cons hp2 ?_
    intro hmem
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr p1.end_mem_support)
      (List.mem_toFinset.mpr hmem)
  let r : G.Walk a d := p1.append q
  refine ⟨r, ?_, ?_⟩
  · refine Walk.IsPath.mk' ?_
    rw [Walk.support_append]
    have hnd1 : p1.support.Nodup := hp1.support_nodup
    have hnd2 : p2.support.Nodup := hp2.support_nodup
    have htail : q.support.tail = p2.support := rfl
    rw [htail]
    refine List.Nodup.append hnd1 hnd2 ?_
    intro x hx1 hx2
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hx2)
  · ext v
    simp only [r, q, Walk.support_append, List.mem_toFinset, List.mem_append,
      Finset.mem_union, Walk.support_cons, List.tail_cons]

def EdgeGadget (x y : V) (S : Finset V) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.support.toFinset = insert x (insert y S)

def LeftEndGadget (x : V) (S : Finset V) : Prop :=
  ∃ a : V, ∃ p : G.Walk a x, p.IsPath ∧ p.support.toFinset = insert x S

def RightEndGadget (y : V) (S : Finset V) : Prop :=
  ∃ b : V, ∃ p : G.Walk y b, p.IsPath ∧ p.support.toFinset = insert y S

lemma edgeGadget_direct {x y : V} (hxy : G.Adj x y) : EdgeGadget G x y ∅ := by
  refine ⟨Walk.cons hxy Walk.nil, Walk.IsPath.cons Walk.IsPath.nil ?_, ?_⟩
  · simp [hxy.ne]
  · ext v; simp [Walk.support_cons, Walk.support_nil]

lemma leftEndGadget_empty (x : V) : LeftEndGadget G x ∅ := by
  refine ⟨x, Walk.nil, Walk.IsPath.nil, ?_⟩
  ext v; simp [Walk.support_nil]

lemma rightEndGadget_empty (y : V) : RightEndGadget G y ∅ := by
  refine ⟨y, Walk.nil, Walk.IsPath.nil, ?_⟩
  ext v; simp [Walk.support_nil]

lemma edgeGadget_splice {x y u v : V}
    (q : G.Walk u v) (hq : q.IsPath)
    (hx : x ∉ q.support.toFinset) (hy : y ∉ q.support.toFinset) (hxy : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) :
    EdgeGadget G x y q.support.toFinset := by
  have h1 : Disjoint ({x} : Finset V) q.support.toFinset :=
    Finset.disjoint_singleton_left.mpr hx
  have hnil_x : (Walk.nil : G.Walk x x).support.toFinset = {x} := by ext z; simp
  obtain ⟨r1, hr1, hr1s⟩ := path_append_edge G Walk.nil Walk.IsPath.nil q hq hxu (hnil_x.symm ▸ h1)
  have h2 : Disjoint r1.support.toFinset ({y} : Finset V) := by
    rw [hr1s, hnil_x, Finset.disjoint_singleton_right]
    simp [hxy.symm, hy]
  have hnil_y : (Walk.nil : G.Walk y y).support.toFinset = {y} := by ext z; simp
  obtain ⟨r2, hr2, hr2s⟩ := path_append_edge G r1 hr1 Walk.nil Walk.IsPath.nil hvy (hnil_y.symm ▸ h2)
  refine ⟨r2, hr2, ?_⟩
  rw [hr2s, hr1s, hnil_x, hnil_y]
  ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto

lemma leftEndGadget_splice {x u v : V}
    (q : G.Walk u v) (hq : q.IsPath)
    (hx : x ∉ q.support.toFinset) (hvx : G.Adj v x) :
    LeftEndGadget G x q.support.toFinset := by
  have hnil_x : (Walk.nil : G.Walk x x).support.toFinset = {x} := by ext z; simp
  have hdisj : Disjoint q.support.toFinset (Walk.nil : G.Walk x x).support.toFinset := by
    rw [hnil_x, Finset.disjoint_singleton_right]; exact hx
  obtain ⟨r, hr, hrs⟩ := path_append_edge G q hq Walk.nil Walk.IsPath.nil hvx hdisj
  refine ⟨u, r, hr, ?_⟩
  rw [hrs, hnil_x]; ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto

lemma rightEndGadget_splice {y u v : V}
    (q : G.Walk u v) (hq : q.IsPath)
    (hy : y ∉ q.support.toFinset) (hyu : G.Adj y u) :
    RightEndGadget G y q.support.toFinset := by
  have hnil_y : (Walk.nil : G.Walk y y).support.toFinset = {y} := by ext z; simp
  have hdisj : Disjoint (Walk.nil : G.Walk y y).support.toFinset q.support.toFinset := by
    rw [hnil_y, Finset.disjoint_singleton_left]; exact hy
  obtain ⟨r, hr, hrs⟩ := path_append_edge G Walk.nil Walk.IsPath.nil q hq hyu hdisj
  refine ⟨v, r, hr, ?_⟩
  rw [hrs, hnil_y]; ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]

lemma chain_edgeGadget {a x y : V} {S T : Finset V}
    (p1 : G.Walk a x) (hp1 : p1.IsPath) (hs1 : p1.support.toFinset = insert x S)
    (hg : EdgeGadget G x y T)
    (hyS : y ∉ S) (hyx : y ≠ x) (hST : Disjoint S T) (hxT : x ∉ T) :
    ∃ r : G.Walk a y, r.IsPath ∧ r.support.toFinset = insert y (insert x (S ∪ T)) := by
  obtain ⟨p2, hp2, hs2⟩ := hg
  cases p2 with
  | nil => exact absurd rfl hyx
  | @cons _ z _ hxz q =>
    have hq_path : q.IsPath := hp2.of_cons
    have hx_notin_q : x ∉ q.support := by
      have hnd := hp2.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_supp : q.support.toFinset = insert y T := by
      ext v
      have hmem2 : v ∈ (Walk.cons hxz q).support.toFinset ↔ v = x ∨ v ∈ q.support.toFinset := by
        simp [Walk.support_cons]
      rw [hs2] at hmem2
      by_cases hvx : v = x
      · subst hvx
        simp [List.mem_toFinset, hx_notin_q, hyx.symm, hxT]
      · simp only [Finset.mem_insert, hvx, false_or] at hmem2
        simpa [Finset.mem_insert] using hmem2.symm
    have hdisj : Disjoint p1.support.toFinset q.support.toFinset := by
      rw [hs1, hq_supp]
      refine Finset.disjoint_left.mpr ?_
      intro v hv1 hv2
      simp only [Finset.mem_insert] at hv1 hv2
      rcases hv1 with rfl | hvS
      · rcases hv2 with hxy' | hvT
        · exact hyx hxy'.symm
        · exact hxT hvT
      · rcases hv2 with rfl | hvT
        · exact hyS hvS
        · exact Finset.disjoint_left.mp hST hvS hvT
    obtain ⟨r, hr, hrs⟩ := path_append_edge G p1 hp1 q hq_path hxz hdisj
    refine ⟨r, hr, ?_⟩
    rw [hrs, hs1, hq_supp]
    ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto

lemma chain_rightEndGadget {a y : V} {S T : Finset V}
    (p1 : G.Walk a y) (hp1 : p1.IsPath) (hs1 : p1.support.toFinset = insert y S)
    (hg : RightEndGadget G y T)
    (hST : Disjoint S T) (hyT : y ∉ T) :
    ∃ b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = insert y (S ∪ T) := by
  obtain ⟨b, p2, hp2, hs2⟩ := hg
  cases p2 with
  | nil =>
    have hT : T = ∅ := by
      ext v
      have := congrArg (fun X => v ∈ X) hs2
      simp only [Walk.support_nil, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_singleton, Finset.mem_insert] at this
      constructor
      · intro hvT
        have hvy : v = y := this.mpr (Or.inr hvT)
        exact absurd (hvy ▸ hvT) hyT
      · intro hv; exact absurd hv (Finset.notMem_empty _)
    refine ⟨y, p1, hp1, ?_⟩
    rw [hs1, hT, Finset.union_empty]
  | @cons _ z _ hyz q =>
    have hq_path : q.IsPath := hp2.of_cons
    have hy_notin_q : y ∉ q.support := by
      have hnd := hp2.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hq_supp : q.support.toFinset = T := by
      ext v
      have hmem2 : v ∈ (Walk.cons hyz q).support.toFinset ↔ v = y ∨ v ∈ q.support.toFinset := by
        simp [Walk.support_cons]
      rw [hs2] at hmem2
      by_cases hvy : v = y
      · subst hvy; simp [List.mem_toFinset, hy_notin_q, hyT]
      · simp only [Finset.mem_insert, hvy, false_or] at hmem2
        exact hmem2.symm
    have hdisj : Disjoint p1.support.toFinset q.support.toFinset := by
      rw [hs1, hq_supp, Finset.disjoint_insert_left]
      exact ⟨hyT, hST⟩
    obtain ⟨r, hr, hrs⟩ := path_append_edge G p1 hp1 q hq_path hyz hdisj
    refine ⟨b, r, hr, ?_⟩
    rw [hrs, hs1, hq_supp]
    ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto

theorem splice_seven_path_gadgets {c : Fin 7 → V} (hc_inj : Function.Injective c)
    (T : Fin 8 → Finset V)
    (hL : LeftEndGadget G (c 0) (T 0))
    (hE : ∀ i : Fin 6, EdgeGadget G (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) (T ⟨i.val + 1, by omega⟩))
    (hR : RightEndGadget G (c 6) (T 7))
    (hdisj_c : ∀ s : Fin 8, ∀ l : Fin 7, c l ∉ T s)
    (hdisj_T : ∀ s₁ s₂ : Fin 8, s₁ ≠ s₂ → Disjoint (T s₁) (T s₂)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧
      r.support.toFinset = (Finset.univ.image c) ∪ (Finset.univ.biUnion T) := by
  have hne : ∀ i j : Fin 7, i ≠ j → c i ≠ c j := fun i j h => hc_inj.ne h
  obtain ⟨a, p0, hp0, hs0⟩ := hL
  obtain ⟨p1, hp1, hs1⟩ := chain_edgeGadget G p0 hp0 hs0 (hE 0)
    (hdisj_c 0 1) (hne 1 0 (by decide)) (hdisj_T 0 1 (by decide)) (hdisj_c 1 0)
  obtain ⟨p2, hp2, hs2⟩ := chain_edgeGadget G p1 hp1 hs1 (hE 1)
    (by simp [hne 2 0 (by decide), hdisj_c 0 2, hdisj_c 1 2])
    (hne 2 1 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 2 0, hdisj_T 0 2 (by decide), hdisj_T 1 2 (by decide)⟩)
    (hdisj_c 2 1)
  obtain ⟨p3, hp3, hs3⟩ := chain_edgeGadget G p2 hp2 hs2 (hE 2)
    (by simp [hne 3 0 (by decide), hne 3 1 (by decide), hdisj_c 0 3, hdisj_c 1 3, hdisj_c 2 3])
    (hne 3 2 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 3 1, ⟨hdisj_c 3 0, hdisj_T 0 3 (by decide), hdisj_T 1 3 (by decide)⟩, hdisj_T 2 3 (by decide)⟩)
    (hdisj_c 3 2)
  obtain ⟨p4, hp4, hs4⟩ := chain_edgeGadget G p3 hp3 hs3 (hE 3)
    (by simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide),
      hdisj_c 0 4, hdisj_c 1 4, hdisj_c 2 4, hdisj_c 3 4])
    (hne 4 3 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 4 2, ⟨hdisj_c 4 1, ⟨hdisj_c 4 0, hdisj_T 0 4 (by decide), hdisj_T 1 4 (by decide)⟩,
          hdisj_T 2 4 (by decide)⟩, hdisj_T 3 4 (by decide)⟩)
    (hdisj_c 4 3)
  obtain ⟨p5, hp5, hs5⟩ := chain_edgeGadget G p4 hp4 hs4 (hE 4)
    (by simp [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
      hdisj_c 0 5, hdisj_c 1 5, hdisj_c 2 5, hdisj_c 3 5, hdisj_c 4 5])
    (hne 5 4 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 5 3, ⟨hdisj_c 5 2, ⟨hdisj_c 5 1, ⟨hdisj_c 5 0, hdisj_T 0 5 (by decide), hdisj_T 1 5 (by decide)⟩,
          hdisj_T 2 5 (by decide)⟩, hdisj_T 3 5 (by decide)⟩, hdisj_T 4 5 (by decide)⟩)
    (hdisj_c 5 4)
  obtain ⟨p6, hp6, hs6⟩ := chain_edgeGadget G p5 hp5 hs5 (hE 5)
    (by simp [hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide),
      hne 6 4 (by decide), hdisj_c 0 6, hdisj_c 1 6, hdisj_c 2 6, hdisj_c 3 6, hdisj_c 4 6, hdisj_c 5 6])
    (hne 6 5 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 6 4, ⟨hdisj_c 6 3, ⟨hdisj_c 6 2, ⟨hdisj_c 6 1, ⟨hdisj_c 6 0, hdisj_T 0 6 (by decide),
          hdisj_T 1 6 (by decide)⟩, hdisj_T 2 6 (by decide)⟩, hdisj_T 3 6 (by decide)⟩,
          hdisj_T 4 6 (by decide)⟩, hdisj_T 5 6 (by decide)⟩)
    (hdisj_c 6 5)
  obtain ⟨b, p7, hp7, hs7⟩ := chain_rightEndGadget G p6 hp6 hs6 hR
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 7 5, ⟨hdisj_c 7 4, ⟨hdisj_c 7 3, ⟨hdisj_c 7 2, ⟨hdisj_c 7 1, ⟨hdisj_c 7 0,
          hdisj_T 0 7 (by decide), hdisj_T 1 7 (by decide)⟩, hdisj_T 2 7 (by decide)⟩,
          hdisj_T 3 7 (by decide)⟩, hdisj_T 4 7 (by decide)⟩, hdisj_T 5 7 (by decide)⟩, hdisj_T 6 7 (by decide)⟩)
    (hdisj_c 7 6)
  refine ⟨a, b, p7, hp7, ?_⟩
  rw [hs7]
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro (rfl | ((rfl | ((rfl | ((rfl | ((rfl | ((rfl | ((rfl | (h0 | h1)) | h2)) | h3)) | h4)) | h5)) | h6)) | h7))
    · exact Or.inl ⟨6, rfl⟩
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, h0⟩
    · exact Or.inr ⟨1, h1⟩
    · exact Or.inr ⟨2, h2⟩
    · exact Or.inr ⟨3, h3⟩
    · exact Or.inr ⟨4, h4⟩
    · exact Or.inr ⟨5, h5⟩
    · exact Or.inr ⟨6, h6⟩
    · exact Or.inr ⟨7, h7⟩
  · rintro (⟨i, rfl⟩ | ⟨s, hs⟩)
    · fin_cases i <;> simp
    · fin_cases s <;> (dsimp at hs; simp [hs])

theorem splice_six_path_gadgets {c : Fin 6 → V} (hc_inj : Function.Injective c)
    (T : Fin 7 → Finset V)
    (hL : LeftEndGadget G (c 0) (T 0))
    (hE : ∀ i : Fin 5, EdgeGadget G (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) (T ⟨i.val + 1, by omega⟩))
    (hR : RightEndGadget G (c 5) (T 6))
    (hdisj_c : ∀ s : Fin 7, ∀ l : Fin 6, c l ∉ T s)
    (hdisj_T : ∀ s₁ s₂ : Fin 7, s₁ ≠ s₂ → Disjoint (T s₁) (T s₂)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧
      r.support.toFinset = (Finset.univ.image c) ∪ (Finset.univ.biUnion T) := by
  have hne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j h => hc_inj.ne h
  obtain ⟨a, p0, hp0, hs0⟩ := hL
  obtain ⟨p1, hp1, hs1⟩ := chain_edgeGadget G p0 hp0 hs0 (hE 0)
    (hdisj_c 0 1) (hne 1 0 (by decide)) (hdisj_T 0 1 (by decide)) (hdisj_c 1 0)
  obtain ⟨p2, hp2, hs2⟩ := chain_edgeGadget G p1 hp1 hs1 (hE 1)
    (by simp [hne 2 0 (by decide), hdisj_c 0 2, hdisj_c 1 2])
    (hne 2 1 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 2 0, hdisj_T 0 2 (by decide), hdisj_T 1 2 (by decide)⟩)
    (hdisj_c 2 1)
  obtain ⟨p3, hp3, hs3⟩ := chain_edgeGadget G p2 hp2 hs2 (hE 2)
    (by simp [hne 3 0 (by decide), hne 3 1 (by decide), hdisj_c 0 3, hdisj_c 1 3, hdisj_c 2 3])
    (hne 3 2 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 3 1, ⟨hdisj_c 3 0, hdisj_T 0 3 (by decide), hdisj_T 1 3 (by decide)⟩, hdisj_T 2 3 (by decide)⟩)
    (hdisj_c 3 2)
  obtain ⟨p4, hp4, hs4⟩ := chain_edgeGadget G p3 hp3 hs3 (hE 3)
    (by simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide),
      hdisj_c 0 4, hdisj_c 1 4, hdisj_c 2 4, hdisj_c 3 4])
    (hne 4 3 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 4 2, ⟨hdisj_c 4 1, ⟨hdisj_c 4 0, hdisj_T 0 4 (by decide), hdisj_T 1 4 (by decide)⟩,
          hdisj_T 2 4 (by decide)⟩, hdisj_T 3 4 (by decide)⟩)
    (hdisj_c 4 3)
  obtain ⟨p5, hp5, hs5⟩ := chain_edgeGadget G p4 hp4 hs4 (hE 4)
    (by simp [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
      hdisj_c 0 5, hdisj_c 1 5, hdisj_c 2 5, hdisj_c 3 5, hdisj_c 4 5])
    (hne 5 4 (by decide))
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 5 3, ⟨hdisj_c 5 2, ⟨hdisj_c 5 1, ⟨hdisj_c 5 0, hdisj_T 0 5 (by decide), hdisj_T 1 5 (by decide)⟩,
          hdisj_T 2 5 (by decide)⟩, hdisj_T 3 5 (by decide)⟩, hdisj_T 4 5 (by decide)⟩)
    (hdisj_c 5 4)
  obtain ⟨b, p6, hp6, hs6⟩ := chain_rightEndGadget G p5 hp5 hs5 hR
    (by simp only [Finset.disjoint_insert_left, Finset.disjoint_union_left]
        exact ⟨hdisj_c 6 4, ⟨hdisj_c 6 3, ⟨hdisj_c 6 2, ⟨hdisj_c 6 1, ⟨hdisj_c 6 0, hdisj_T 0 6 (by decide),
          hdisj_T 1 6 (by decide)⟩, hdisj_T 2 6 (by decide)⟩, hdisj_T 3 6 (by decide)⟩,
          hdisj_T 4 6 (by decide)⟩, hdisj_T 5 6 (by decide)⟩)
    (hdisj_c 6 5)
  refine ⟨a, b, p6, hp6, ?_⟩
  rw [hs6]
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro (rfl | ((rfl | ((rfl | ((rfl | ((rfl | ((rfl | (h0 | h1)) | h2)) | h3)) | h4)) | h5)) | h6))
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨0, h0⟩
    · exact Or.inr ⟨1, h1⟩
    · exact Or.inr ⟨2, h2⟩
    · exact Or.inr ⟨3, h3⟩
    · exact Or.inr ⟨4, h4⟩
    · exact Or.inr ⟨5, h5⟩
    · exact Or.inr ⟨6, h6⟩
  · rintro (⟨i, rfl⟩ | ⟨s, hs⟩)
    · fin_cases i <;> simp
    · fin_cases s <;> (dsimp at hs; simp [hs])

end PathSplicing

section MatchingAndForest

theorem exists_inj_greedy_le_three {α : Type*} [DecidableEq α] :
    ∀ {m : ℕ} (_hm : m ≤ 3) (S : Fin m → Finset α) (_h3 : ∀ j : Fin m, 3 ≤ (S j).card),
    ∃ σ : Fin m → α, Function.Injective σ ∧ ∀ j : Fin m, σ j ∈ S j := by
  have pick_ne : ∀ (A F : Finset α), F.card < A.card → ∃ x ∈ A, x ∉ F := by
    intro A F hlt
    by_contra h
    push Not at h
    exact absurd (Finset.card_le_card h) (by omega)
  intro m hm S h3
  match m with
  | 0 => exact ⟨Fin.elim0, fun j => j.elim0, fun j => j.elim0⟩
  | 1 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have h := h3 0; exact lt_of_lt_of_le (by omega) h)
    exact ⟨fun _ => a, fun i j _ => Subsingleton.elim i j, fun j => by fin_cases j; exact ha⟩
  | 2 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have h := h3 0; exact lt_of_lt_of_le (by omega) h)
    obtain ⟨b, hb, hba⟩ := pick_ne (S 1) {a} (by have := h3 1; simp; omega)
    have hne : a ≠ b := fun h => hba (by simp [h])
    refine ⟨fun j => if j = 0 then a else b, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro j; fin_cases j <;> simp [ha, hb]
  | 3 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have h := h3 0; exact lt_of_lt_of_le (by omega) h)
    obtain ⟨b, hb, hba⟩ := pick_ne (S 1) {a} (by have := h3 1; simp; omega)
    have hab : a ≠ b := fun h => hba (by simp [h])
    obtain ⟨c, hc, hcab⟩ := pick_ne (S 2) {a, b} (by
      have := h3 2
      have hcard : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
      omega)
    have hac : a ≠ c := fun h => hcab (by simp [h])
    have hbc : b ≠ c := fun h => hcab (by simp [h])
    refine ⟨fun j => match j.val with | 0 => a | 1 => b | _ => c, ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    · intro j; fin_cases j <;> simp [ha, hb, hc]
  | _ + 4 => omega

theorem exists_inj_deficiency_one_le_four {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (_hk1 : 1 ≤ k) (_hk4 : k ≤ 4) (S : Fin k → Finset α)
    (_h1 : ∀ j : Fin k, 1 ≤ (S j).card)
    (_h2 : ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      2 ≤ (S j1 ∪ S j2 ∪ S j3).card)
    (_h3 : ∀ j1 j2 j3 j4 : Fin k,
      j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
      3 ≤ (S j1 ∪ S j2 ∪ S j3 ∪ S j4).card),
    ∃ drop : Fin k, ∃ σ : {j : Fin k // j ≠ drop} → α,
      Function.Injective σ ∧ ∀ j : {j : Fin k // j ≠ drop}, σ j ∈ S j.1 := by
  have pick_ne : ∀ (A F : Finset α), F.card < A.card → ∃ x ∈ A, x ∉ F := by
    intro A F hlt
    by_contra h; push Not at h
    exact absurd (Finset.card_le_card h) (by omega)
  intro k hk1 hk4 S h1 h2 h3
  match k with
  | 0 => omega
  | 1 =>
    refine ⟨0, fun j => False.elim (j.2 (Subsingleton.elim j.1 0)), ?_, ?_⟩
    · intro j; exact False.elim (j.2 (Subsingleton.elim j.1 0))
    · intro j; exact False.elim (j.2 (Subsingleton.elim j.1 0))
  | 2 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have h := h1 0; exact lt_of_lt_of_le (by omega) h)
    refine ⟨1, fun _ => a, ?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ _; apply Subtype.ext
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl hi | exact absurd rfl hj
    · intro ⟨j, hj⟩; fin_cases j
      · exact ha
      · exact absurd rfl hj
  | 3 =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by have h := h1 0; exact lt_of_lt_of_le (by omega) h)
    have hu : 2 ≤ (S 0 ∪ S 1 ∪ S 2).card := h2 0 1 2 (by decide) (by decide) (by decide)
    obtain ⟨b, hb, hba⟩ := pick_ne (S 0 ∪ S 1 ∪ S 2) {a} (by rw [Finset.card_singleton]; omega)
    have hab : a ≠ b := fun h => hba (by simp [h])
    simp only [Finset.mem_union] at hb
    rcases hb with (hb0 | hb1) | hb2
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have h := h1 1; exact lt_of_lt_of_le (by omega) h)
      by_cases hca : c = a
      · have hbc : b ≠ c := by rw [hca]; exact hab.symm
        refine ⟨2, fun j => if j.1 = 0 then b else c, ?_, ?_⟩
        · intro ⟨i, hi⟩ ⟨j, hj⟩ hij; apply Subtype.ext
          fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.reduceEq] at hij ⊢
          all_goals first | rfl | exact absurd rfl hi | exact absurd rfl hj | exact absurd hij hbc | exact absurd hij.symm hbc
        · intro ⟨j, hj⟩; fin_cases j
          · simpa using hb0
          · simpa using hc
          · exact absurd rfl hj
      · have hac : a ≠ c := Ne.symm hca
        refine ⟨2, fun j => if j.1 = 0 then a else c, ?_, ?_⟩
        · intro ⟨i, hi⟩ ⟨j, hj⟩ hij; apply Subtype.ext
          fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.reduceEq] at hij ⊢
          all_goals first | rfl | exact absurd rfl hi | exact absurd rfl hj | exact absurd hij hac | exact absurd hij.symm hac
        · intro ⟨j, hj⟩; fin_cases j
          · simpa using ha
          · simpa using hc
          · exact absurd rfl hj
    · refine ⟨2, fun j => if j.1 = 0 then a else b, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij; apply Subtype.ext
        fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.reduceEq] at hij ⊢
        all_goals first | rfl | exact absurd rfl hi | exact absurd rfl hj | exact absurd hij hab | exact absurd hij.symm hab
      · intro ⟨j, hj⟩; fin_cases j
        · simpa using ha
        · simpa using hb1
        · exact absurd rfl hj
    · refine ⟨1, fun j => if j.1 = 0 then a else b, ?_, ?_⟩
      · intro ⟨i, hi⟩ ⟨j, hj⟩ hij; apply Subtype.ext
        fin_cases i <;> fin_cases j <;> simp only [↓reduceIte, Fin.reduceEq] at hij ⊢
        all_goals first | rfl | exact absurd rfl hi | exact absurd rfl hj | exact absurd hij hab | exact absurd hij.symm hab
      · intro ⟨j, hj⟩; fin_cases j
        · simpa using ha
        · exact absurd rfl hj
        · simpa using hb2
  | 4 =>
    have match3 : ∀ (d i1 i2 i3 : Fin 4),
        i1 ≠ d → i2 ≠ d → i3 ≠ d → i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
        2 ≤ (S i1 ∪ S i2).card → 2 ≤ (S i1 ∪ S i3).card → 2 ≤ (S i2 ∪ S i3).card →
        3 ≤ (S i1 ∪ S i2 ∪ S i3).card →
        ∃ σ : {j : Fin 4 // j ≠ d} → α,
          Function.Injective σ ∧ ∀ j : {j : Fin 4 // j ≠ d}, σ j ∈ S j.1 := by
      intro d i1 i2 i3 hd1 hd2 hd3 h12 h13 h23 hp12 hp13 hp23 hu3
      have hcov : ∀ j : Fin 4, j ≠ d → j = i1 ∨ j = i2 ∨ j = i3 := by
        intro j hj
        have hcard : ({d, i1, i2, i3} : Finset (Fin 4)).card = 4 := by
          simp [Finset.card_insert_of_notMem, hd1.symm, hd2.symm, hd3.symm, h12, h13, h23]
        have huniv : ({d, i1, i2, i3} : Finset (Fin 4)) = Finset.univ :=
          Finset.eq_univ_of_card _ (by simpa using hcard)
        have hmem : j ∈ ({d, i1, i2, i3} : Finset (Fin 4)) := by rw [huniv]; exact Finset.mem_univ j
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd rfl hj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have build : ∀ (a b c : α), a ∈ S i1 → b ∈ S i2 → c ∈ S i3 →
          a ≠ b → a ≠ c → b ≠ c →
          ∃ σ : {j : Fin 4 // j ≠ d} → α,
            Function.Injective σ ∧ ∀ j : {j : Fin 4 // j ≠ d}, σ j ∈ S j.1 := by
        intro a b c ha hb hc hab hac hbc
        refine ⟨fun j => if j.1 = i1 then a else if j.1 = i2 then b else c, ?_, ?_⟩
        · intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
          apply Subtype.ext
          rcases hcov x hx with rfl | rfl | rfl <;> rcases hcov y hy with rfl | rfl | rfl <;>
            simp_all [h12.symm, h13.symm, h23.symm, hab.symm, hac.symm, hbc.symm]
        · intro ⟨x, hx⟩
          rcases hcov x hx with rfl | rfl | rfl <;> simp [h12.symm, h13.symm, h23.symm, ha, hb, hc]
      obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by have h := h1 i1; exact lt_of_lt_of_le (by omega) h)
      obtain ⟨b0, hb0, hb0a⟩ := pick_ne (S i1 ∪ S i2) {a0} (by rw [Finset.card_singleton]; omega)
      have ha0b0 : a0 ≠ b0 := fun h => hb0a (by simp [h])
      have hpair12 : ∃ a ∈ S i1, ∃ b ∈ S i2, a ≠ b := by
        rcases Finset.mem_union.mp hb0 with hb01 | hb02
        · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have h := h1 i2; exact lt_of_lt_of_le (by omega) h)
          by_cases hxa : x = a0
          · exact ⟨b0, hb01, x, hx, by rw [hxa]; exact ha0b0.symm⟩
          · exact ⟨a0, ha0, x, hx, Ne.symm hxa⟩
        · exact ⟨a0, ha0, b0, hb02, ha0b0⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hpair12
      obtain ⟨c, hc, hcab⟩ := pick_ne (S i1 ∪ S i2 ∪ S i3) {a, b} (by
        have hle : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two; omega)
      have hac : a ≠ c := fun h => hcab (by simp [h])
      have hbc : b ≠ c := fun h => hcab (by simp [h])
      simp only [Finset.mem_union] at hc
      rcases hc with (hc1 | hc2) | hc3
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have h := h1 i3; exact lt_of_lt_of_le (by omega) h)
        by_cases hxa : x = a
        · exact build c b x hc1 hb hx hbc.symm (by rw [hxa]; exact hac.symm) (by rw [hxa]; exact hab.symm)
        · by_cases hxb : x = b
          · obtain ⟨y, hy, hyb⟩ := pick_ne (S i2 ∪ S i3) {b} (by rw [Finset.card_singleton]; omega)
            have hby : b ≠ y := fun h => hyb (by simp [h])
            rcases Finset.mem_union.mp hy with hy2 | hy3
            · by_cases hya : y = a
              · exact build c y x hc1 hy2 hx (by rw [hya]; exact hac.symm) (by rw [hxb]; exact hbc.symm) (by rw [hya, hxb]; exact hab)
              · exact build a y x ha hy2 hx (Ne.symm hya) (by rw [hxb]; exact hab) (by rw [hxb]; exact hby.symm)
            · by_cases hya : y = a
              · exact build c b y hc1 hb hy3 hbc.symm (by rw [hya]; exact hac.symm) (by rw [hya]; exact hab.symm)
              · exact build a b y ha hb hy3 hab (Ne.symm hya) hby
          · exact build a b x ha hb hx hab (Ne.symm hxa) (Ne.symm hxb)
      · obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have h := h1 i3; exact lt_of_lt_of_le (by omega) h)
        by_cases hxb : x = b
        · exact build a c x ha hc2 hx hac (by rw [hxb]; exact hab) (by rw [hxb]; exact hbc.symm)
        · by_cases hxa : x = a
          · obtain ⟨y, hy, hya⟩ := pick_ne (S i1 ∪ S i3) {a} (by rw [Finset.card_singleton]; omega)
            have hay : a ≠ y := fun h => hya (by simp [h])
            rcases Finset.mem_union.mp hy with hy1 | hy3
            · by_cases hyb : y = b
              · exact build y c x hy1 hc2 hx (by rw [hyb]; exact hbc) (by rw [hyb, hxa]; exact hab.symm) (by rw [hxa]; exact hac.symm)
              · exact build y b x hy1 hb hx hyb (by rw [hxa]; exact hay.symm) (by rw [hxa]; exact hab.symm)
            · by_cases hyb : y = b
              · exact build a c y ha hc2 hy3 hac (by rw [hyb]; exact hab) (by rw [hyb]; exact hbc.symm)
              · exact build a b y ha hb hy3 hab hay (Ne.symm hyb)
          · exact build a b x ha hb hx hab (Ne.symm hxa) (Ne.symm hxb)
      · exact build a b c ha hb hc3 hab hac hbc
    by_cases hp : ∃ i j : Fin 4, i ≠ j ∧ (S i ∪ S j).card ≤ 1
    · obtain ⟨i, j, hij, hcard⟩ := hp
      have hSij_eq : S i = S j := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have h := h1 i; exact lt_of_lt_of_le (by omega) h)
        have h1' : (S i ∪ S j).card = 1 := by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := S i) (s₂ := S j))
          have := h1 i; omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1'
        have hxy : x = y := Finset.mem_singleton.mp (hy ▸ Finset.mem_union_left _ hx)
        have hsub : S i ∪ S j = {x} := hxy ▸ hy
        have hSi : S i = {x} := Finset.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨⟨x, hx⟩, fun z hz => Finset.mem_singleton.mp (hsub ▸ Finset.mem_union_left _ hz)⟩
        have hSj : S j = {x} := by
          obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have h := h1 j; exact lt_of_lt_of_le (by omega) h)
          have hwx : w = x := Finset.mem_singleton.mp (hsub ▸ Finset.mem_union_right _ hw)
          exact Finset.eq_singleton_iff_nonempty_unique_mem.mpr
            ⟨⟨x, hwx ▸ hw⟩, fun z hz => Finset.mem_singleton.mp (hsub ▸ Finset.mem_union_right _ hz)⟩
        rw [hSi, hSj]
      have hex_rs : ∃ r s : Fin 4, r ≠ i ∧ r ≠ j ∧ s ≠ i ∧ s ≠ j ∧ r ≠ s := by
        clear * - hij; revert i j hij; decide
      obtain ⟨r, s, hri, hrj, hsi, hsj, hrs⟩ := hex_rs
      have hu4 : 3 ≤ (S i ∪ S j ∪ S r ∪ S s).card :=
        h3 i j r s hij hri.symm hsi.symm hrj.symm hsj.symm hrs
      have hu3 : 3 ≤ (S i ∪ S r ∪ S s).card := by
        have heq : S i ∪ S j ∪ S r ∪ S s = S i ∪ S r ∪ S s := by
          rw [hSij_eq, Finset.union_idempotent]
        rwa [← heq]
      have hir : 2 ≤ (S i ∪ S r).card := by
        have := h2 i j r hij hri.symm hrj.symm
        rwa [← hSij_eq, Finset.union_idempotent] at this
      have his : 2 ≤ (S i ∪ S s).card := by
        have := h2 i j s hij hsi.symm hsj.symm
        rwa [← hSij_eq, Finset.union_idempotent] at this
      have hrs2 : 2 ≤ (S r ∪ S s).card := by
        have hSi1 : (S i).card ≤ 1 := by
          have := Finset.card_le_card (Finset.subset_union_left (s₁ := S i) (s₂ := S j)); omega
        have hle : (S i ∪ S r ∪ S s).card ≤ (S i).card + (S r ∪ S s).card := by
          rw [Finset.union_assoc]; exact Finset.card_union_le _ _
        omega
      exact ⟨j, match3 j i r s hij hrj hsj hri.symm hsi.symm hrs hir his hrs2 hu3⟩
    · push Not at hp
      have hp2 : ∀ a b : Fin 4, a ≠ b → 2 ≤ (S a ∪ S b).card := fun a b hab => by
        have := hp a b hab; omega
      have hu4 : 3 ≤ (S 0 ∪ S 1 ∪ S 2 ∪ S 3).card :=
        h3 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      by_cases h012 : 3 ≤ (S 0 ∪ S 1 ∪ S 2).card
      · exact ⟨3, match3 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hp2 0 1 (by decide)) (hp2 0 2 (by decide)) (hp2 1 2 (by decide)) h012⟩
      · have hsub : S 2 ⊆ S 0 ∪ S 1 := by
          have h12 : 2 ≤ (S 0 ∪ S 1).card := hp2 0 1 (by decide)
          have hle : (S 0 ∪ S 1 ∪ S 2).card ≤ 2 := by omega
          have heq : S 0 ∪ S 1 = S 0 ∪ S 1 ∪ S 2 :=
            Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
          intro x hx; rw [heq]; exact Finset.mem_union_right _ hx
        have h013 : 3 ≤ (S 0 ∪ S 1 ∪ S 3).card := by
          have heq : S 0 ∪ S 1 ∪ S 2 ∪ S 3 = S 0 ∪ S 1 ∪ S 3 := by
            ext x; simp only [Finset.mem_union]; constructor
            · rintro (((h | h) | h) | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inl (Finset.mem_union.mp (hsub h))
              · exact Or.inr h
            · rintro ((h | h) | h)
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr h))
              · exact Or.inr h
          rwa [← heq]
        exact ⟨2, match3 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (hp2 0 1 (by decide)) (hp2 0 3 (by decide)) (hp2 1 3 (by decide)) h013⟩
  | _ + 5 => omega

theorem isAcyclic_double_star_six {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {U : Finset V} {c1 c2 : V}
    (hU_ind : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y)
    (hc12 : ¬ G.Adj c1 c2)
    (hno_both : ∀ u ∈ U, ¬ (G.Adj u c1 ∧ G.Adj u c2)) :
    (G.induce ((insert c1 (insert c2 U) : Finset V) : Set V)).IsAcyclic := by
  let S : Set V := ((insert c1 (insert c2 U) : Finset V) : Set V)
  let H : SimpleGraph S := G.induce S
  have hdegU : ∀ (u a b : S), u.1 ∈ U → H.Adj u a → H.Adj u b → a = b := by
    intro u a b hu hua hub
    have hmem : ∀ (z : S), H.Adj u z → z.1 = c1 ∨ z.1 = c2 := by
      intro z huz
      have hz : z.1 ∈ insert c1 (insert c2 U) := z.2
      simp only [Finset.mem_insert] at hz
      rcases hz with h1 | h2 | hzU
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim (hU_ind u.1 hu z.1 hzU huz)
    rcases hmem a hua with ha1 | ha2 <;> rcases hmem b hub with hb1 | hb2
    · exact Subtype.ext (ha1.trans hb1.symm)
    · exact False.elim (hno_both u.1 hu ⟨ha1 ▸ hua, hb2 ▸ hub⟩)
    · exact False.elim (hno_both u.1 hu ⟨hb1 ▸ hub, ha2 ▸ hua⟩)
    · exact Subtype.ext (ha2.trans hb2.symm)
  intro v w hw
  have hlen : 3 ≤ w.length := hw.three_le_length
  have hexU : ∃ i < w.length, (w.getVert i).1 ∈ U := by
    let v0 := w.getVert 0
    let v1 := w.getVert 1
    have h01 : G.Adj v0.1 v1.1 := w.adj_getVert_succ (by omega : 0 < w.length)
    by_cases hv0 : v0.1 ∈ U
    · exact ⟨0, by omega, hv0⟩
    · refine ⟨1, by omega, ?_⟩
      have h0m : v0.1 ∈ insert c1 (insert c2 U) := v0.2
      have h1m : v1.1 ∈ insert c1 (insert c2 U) := v1.2
      simp only [Finset.mem_insert] at h0m h1m
      rcases h0m with h0c1 | h0c2 | h0U
      · rcases h1m with h1c1 | h1c2 | h1U
        · rw [h0c1, h1c1] at h01; exact False.elim (G.loopless.irrefl c1 h01)
        · rw [h0c1, h1c2] at h01; exact False.elim (hc12 h01)
        · exact h1U
      · rcases h1m with h1c1 | h1c2 | h1U
        · rw [h0c2, h1c1] at h01; exact False.elim (hc12 h01.symm)
        · rw [h0c2, h1c2] at h01; exact False.elim (G.loopless.irrefl c2 h01)
        · exact h1U
      · exact False.elim (hv0 h0U)
  obtain ⟨i, hi, hiU⟩ := hexU
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hlen_s : w.support.length = w.length + 1 := Walk.length_support w
  have htail_len : w.support.tail.length = w.length := by rw [List.length_tail, hlen_s]; omega
  by_cases hi0 : i = 0
  · subst hi0
    have h1 : H.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
    have hprev : H.Adj (w.getVert (w.length - 1)) (w.getVert w.length) := by
      have h := w.adj_getVert_succ (i := w.length - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h
    have hwrap : w.getVert w.length = w.getVert 0 := by
      rw [Walk.getVert_length, Walk.getVert_zero]
    have h2 : H.Adj (w.getVert 0) (w.getVert (w.length - 1)) := (hwrap ▸ hprev).symm
    have heq : w.getVert 1 = w.getVert (w.length - 1) := hdegU _ _ _ hiU h1 h2
    have hA : w.support.tail[0]'(by omega) = w.getVert 1 := by
      rw [List.getElem_tail]; exact (Walk.getVert_eq_support_getElem w (by omega)).symm
    have hB : w.support.tail[w.length - 2]'(by omega) = w.getVert (w.length - 1) := by
      rw [List.getElem_tail]
      have hidx : w.length - 2 + 1 = w.length - 1 := by omega
      simp only [hidx]
      exact (Walk.getVert_eq_support_getElem w (by omega)).symm
    have hfin : (⟨0, by omega⟩ : Fin w.support.tail.length) = ⟨w.length - 2, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA, hB, heq])
    have hv : 0 = w.length - 2 := congrArg Fin.val hfin
    omega
  · have h1 : H.Adj (w.getVert i) (w.getVert (i + 1)) := w.adj_getVert_succ hi
    have hprev : H.Adj (w.getVert (i - 1)) (w.getVert i) := by
      have h := w.adj_getVert_succ (i := i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at h
    have heq : w.getVert (i - 1) = w.getVert (i + 1) := hdegU _ _ _ hiU hprev.symm h1
    by_cases hi1 : i = 1
    · subst hi1
      have hwrap : w.getVert w.length = w.getVert 0 := by rw [Walk.getVert_length, Walk.getVert_zero]
      have hA : w.support.tail[1]'(by omega) = w.getVert 2 := by
        rw [List.getElem_tail]; exact (Walk.getVert_eq_support_getElem w (by omega)).symm
      have hB : w.support.tail[w.length - 1]'(by omega) = w.getVert 0 := by
        rw [List.getElem_tail]
        have hidx : w.length - 1 + 1 = w.length := by omega
        simp only [hidx]
        exact (Walk.getVert_eq_support_getElem w (by omega)).symm.trans hwrap
      have hfin : (⟨1, by omega⟩ : Fin w.support.tail.length) = ⟨w.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA, hB, heq])
      have hv : 1 = w.length - 1 := congrArg Fin.val hfin
      omega
    · have hA : w.support.tail[i - 2]'(by omega) = w.getVert (i - 1) := by
        rw [List.getElem_tail]
        have hidx : i - 2 + 1 = i - 1 := by omega
        simp only [hidx]
        exact (Walk.getVert_eq_support_getElem w (by omega)).symm
      have hB : w.support.tail[i]'(by omega) = w.getVert (i + 1) := by
        rw [List.getElem_tail]
        exact (Walk.getVert_eq_support_getElem w (by omega)).symm
      have hfin : (⟨i - 2, by omega⟩ : Fin w.support.tail.length) = ⟨i, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA, hB, heq])
      have hv : i - 2 = i := congrArg Fin.val hfin
      omega

end MatchingAndForest

section B7GraphClosure

def hasBit7 (m : Nat) (x : Fin 7) : Bool := ((m >>> x.val) &&& 1) == 1

def hasBit8 (m : Nat) (x : Fin 8) : Bool := ((m >>> x.val) &&& 1) == 1

def pop8 (m : Nat) : Nat :=
  (if hasBit8 m 0 then 1 else 0) + (if hasBit8 m 1 then 1 else 0) +
  (if hasBit8 m 2 then 1 else 0) + (if hasBit8 m 3 then 1 else 0) +
  (if hasBit8 m 4 then 1 else 0) + (if hasBit8 m 5 then 1 else 0) +
  (if hasBit8 m 6 then 1 else 0) + (if hasBit8 m 7 then 1 else 0)

def maskSub (g e : Nat) : Bool := (g &&& e) == g

def samePart7 (x y : Fin 7) : Bool := (x.val < 4 && y.val < 4) || (4 ≤ x.val && 4 ≤ y.val)

def p7 (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | _ => 3

def p6 (i : Fin 6) : Fin 7 :=
  match i.val with
  | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 3 | _ => 6

def k43Slot (m1 m2 : Nat) (s : Fin 8) : Bool :=
  match s.val with
  | 0 => hasBit7 m1 0 || hasBit7 m2 0
  | 1 => (hasBit7 m1 0 && hasBit7 m2 4) || (hasBit7 m1 4 && hasBit7 m2 0)
  | 2 => (hasBit7 m1 4 && hasBit7 m2 1) || (hasBit7 m1 1 && hasBit7 m2 4)
  | 3 => (hasBit7 m1 1 && hasBit7 m2 5) || (hasBit7 m1 5 && hasBit7 m2 1)
  | 4 => (hasBit7 m1 5 && hasBit7 m2 2) || (hasBit7 m1 2 && hasBit7 m2 5)
  | 5 => (hasBit7 m1 2 && hasBit7 m2 6) || (hasBit7 m1 6 && hasBit7 m2 2)
  | 6 => (hasBit7 m1 6 && hasBit7 m2 3) || (hasBit7 m1 3 && hasBit7 m2 6)
  | _ => hasBit7 m1 3 || hasBit7 m2 3

def k43SlotMask (m1 m2 : Nat) : Nat :=
  (if k43Slot m1 m2 0 then 1 else 0) + (if k43Slot m1 m2 1 then 2 else 0) +
  (if k43Slot m1 m2 2 then 4 else 0) + (if k43Slot m1 m2 3 then 8 else 0) +
  (if k43Slot m1 m2 4 then 16 else 0) + (if k43Slot m1 m2 5 then 32 else 0) +
  (if k43Slot m1 m2 6 then 64 else 0) + (if k43Slot m1 m2 7 then 128 else 0)

def k13aSlot (m1 m2 : Nat) (s : Fin 7) : Bool :=
  match s.val with
  | 0 => hasBit7 m1 1 || hasBit7 m2 1
  | 1 => (hasBit7 m1 1 && hasBit7 m2 4) || (hasBit7 m1 4 && hasBit7 m2 1)
  | 2 => (hasBit7 m1 4 && hasBit7 m2 2) || (hasBit7 m1 2 && hasBit7 m2 4)
  | 3 => (hasBit7 m1 2 && hasBit7 m2 5) || (hasBit7 m1 5 && hasBit7 m2 2)
  | 4 => (hasBit7 m1 5 && hasBit7 m2 3) || (hasBit7 m1 3 && hasBit7 m2 5)
  | 5 => (hasBit7 m1 3 && hasBit7 m2 6) || (hasBit7 m1 6 && hasBit7 m2 3)
  | _ => hasBit7 m1 6 || hasBit7 m2 6

def k13aSlotCount (m1 m2 : Nat) : Nat :=
  (if k13aSlot m1 m2 0 then 1 else 0) + (if k13aSlot m1 m2 1 then 1 else 0) +
  (if k13aSlot m1 m2 2 then 1 else 0) + (if k13aSlot m1 m2 3 then 1 else 0) +
  (if k13aSlot m1 m2 4 then 1 else 0) + (if k13aSlot m1 m2 5 then 1 else 0) +
  (if k13aSlot m1 m2 6 then 1 else 0)

def mask7 {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin 7 → V) (v : V) : Nat :=
  (if G.Adj v (f 0) then 1 else 0) + (if G.Adj v (f 1) then 2 else 0) +
  (if G.Adj v (f 2) then 4 else 0) + (if G.Adj v (f 3) then 8 else 0) +
  (if G.Adj v (f 4) then 16 else 0) + (if G.Adj v (f 5) then 32 else 0) +
  (if G.Adj v (f 6) then 64 else 0)

def mask8 (E : Finset (Fin 8)) : Nat :=
  (if (0 : Fin 8) ∈ E then 1 else 0) + (if (1 : Fin 8) ∈ E then 2 else 0) +
  (if (2 : Fin 8) ∈ E then 4 else 0) + (if (3 : Fin 8) ∈ E then 8 else 0) +
  (if (4 : Fin 8) ∈ E then 16 else 0) + (if (5 : Fin 8) ∈ E then 32 else 0) +
  (if (6 : Fin 8) ∈ E then 64 else 0) + (if (7 : Fin 8) ∈ E then 128 else 0)

private lemma bit7_unpack (b0 b1 b2 b3 b4 b5 b6 : Bool) (x : Fin 7) :
    hasBit7 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0)) x =
    match x.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;>
    fin_cases x <;> decide

private lemma bit8_unpack (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (x : Fin 8) :
    hasBit8 ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
      (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
      (if b6 then 64 else 0) + (if b7 then 128 else 0)) x =
    match x.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    fin_cases x <;> decide

lemma mask7_lt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (f : Fin 7 → V) (v : V) :
    mask7 G f v < 128 := by
  unfold mask7
  have h0 : (if G.Adj v (f 0) then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have h1 : (if G.Adj v (f 1) then 2 else 0) ≤ 2 := by split_ifs <;> omega
  have h2 : (if G.Adj v (f 2) then 4 else 0) ≤ 4 := by split_ifs <;> omega
  have h3 : (if G.Adj v (f 3) then 8 else 0) ≤ 8 := by split_ifs <;> omega
  have h4 : (if G.Adj v (f 4) then 16 else 0) ≤ 16 := by split_ifs <;> omega
  have h5 : (if G.Adj v (f 5) then 32 else 0) ≤ 32 := by split_ifs <;> omega
  have h6 : (if G.Adj v (f 6) then 64 else 0) ≤ 64 := by split_ifs <;> omega
  omega

lemma hasBit7_mask7_iff {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 7 → V) (v : V) (x : Fin 7) :
    hasBit7 (mask7 G f v) x = true ↔ G.Adj v (f x) := by
  have h := bit7_unpack (decide (G.Adj v (f 0))) (decide (G.Adj v (f 1)))
    (decide (G.Adj v (f 2))) (decide (G.Adj v (f 3))) (decide (G.Adj v (f 4)))
    (decide (G.Adj v (f 5))) (decide (G.Adj v (f 6))) x
  have hcast : mask7 G f v =
      (if decide (G.Adj v (f 0)) then 1 else 0) + (if decide (G.Adj v (f 1)) then 2 else 0) +
      (if decide (G.Adj v (f 2)) then 4 else 0) + (if decide (G.Adj v (f 3)) then 8 else 0) +
      (if decide (G.Adj v (f 4)) then 16 else 0) + (if decide (G.Adj v (f 5)) then 32 else 0) +
      (if decide (G.Adj v (f 6)) then 64 else 0) := by
    unfold mask7; simp
  rw [hcast, h]
  fin_cases x <;> simp

lemma hasBit8_k43SlotMask (m1 m2 : Nat) (s : Fin 8) :
    hasBit8 (k43SlotMask m1 m2) s = k43Slot m1 m2 s := by
  have h := bit8_unpack (k43Slot m1 m2 0) (k43Slot m1 m2 1) (k43Slot m1 m2 2) (k43Slot m1 m2 3)
    (k43Slot m1 m2 4) (k43Slot m1 m2 5) (k43Slot m1 m2 6) (k43Slot m1 m2 7) s
  unfold k43SlotMask
  rw [h]; fin_cases s <;> rfl

lemma hasBit8_mask8 (E : Finset (Fin 8)) (s : Fin 8) :
    hasBit8 (mask8 E) s = decide (s ∈ E) := by
  have h := bit8_unpack (decide ((0 : Fin 8) ∈ E)) (decide ((1 : Fin 8) ∈ E))
    (decide ((2 : Fin 8) ∈ E)) (decide ((3 : Fin 8) ∈ E)) (decide ((4 : Fin 8) ∈ E))
    (decide ((5 : Fin 8) ∈ E)) (decide ((6 : Fin 8) ∈ E)) (decide ((7 : Fin 8) ∈ E)) s
  have hcast : mask8 E =
      (if decide ((0 : Fin 8) ∈ E) then 1 else 0) + (if decide ((1 : Fin 8) ∈ E) then 2 else 0) +
      (if decide ((2 : Fin 8) ∈ E) then 4 else 0) + (if decide ((3 : Fin 8) ∈ E) then 8 else 0) +
      (if decide ((4 : Fin 8) ∈ E) then 16 else 0) + (if decide ((5 : Fin 8) ∈ E) then 32 else 0) +
      (if decide ((6 : Fin 8) ∈ E) then 64 else 0) + (if decide ((7 : Fin 8) ∈ E) then 128 else 0) := by
    unfold mask8; simp
  rw [hcast, h]; fin_cases s <;> rfl

lemma card_filter_fin8 (p : Fin 8 → Bool) :
    (Finset.univ.filter (fun s : Fin 8 => p s = true)).card =
    (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
    (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
    (if p 6 then 1 else 0) + (if p 7 then 1 else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_eight]

lemma card_filter_fin7 (p : Fin 7 → Bool) :
    (Finset.univ.filter (fun s : Fin 7 => p s = true)).card =
    (if p 0 then 1 else 0) + (if p 1 then 1 else 0) + (if p 2 then 1 else 0) +
    (if p 3 then 1 else 0) + (if p 4 then 1 else 0) + (if p 5 then 1 else 0) +
    (if p 6 then 1 else 0) := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_seven]

lemma pop8_mask8 (E : Finset (Fin 8)) : pop8 (mask8 E) = E.card := by
  unfold pop8
  simp only [hasBit8_mask8]
  have h := card_filter_fin8 (fun s : Fin 8 => decide (s ∈ E))
  have hfilt : Finset.univ.filter (fun s : Fin 8 => decide (s ∈ E) = true) = E := by
    ext s; simp
  rw [hfilt] at h
  exact h.symm

lemma maskSub_of_subset_fin8 {m1 m2 : Nat} {E : Finset (Fin 8)}
    (hsub : Finset.univ.filter (fun s : Fin 8 => k43Slot m1 m2 s = true) ⊆ E) :
    maskSub (k43SlotMask m1 m2) (mask8 E) = true := by
  have hg_lt : k43SlotMask m1 m2 < 256 := by
    unfold k43SlotMask
    have h0 : (if k43Slot m1 m2 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have h1 : (if k43Slot m1 m2 1 then 2 else 0) ≤ 2 := by split_ifs <;> omega
    have h2 : (if k43Slot m1 m2 2 then 4 else 0) ≤ 4 := by split_ifs <;> omega
    have h3 : (if k43Slot m1 m2 3 then 8 else 0) ≤ 8 := by split_ifs <;> omega
    have h4 : (if k43Slot m1 m2 4 then 16 else 0) ≤ 16 := by split_ifs <;> omega
    have h5 : (if k43Slot m1 m2 5 then 32 else 0) ≤ 32 := by split_ifs <;> omega
    have h6 : (if k43Slot m1 m2 6 then 64 else 0) ≤ 64 := by split_ifs <;> omega
    have h7 : (if k43Slot m1 m2 7 then 128 else 0) ≤ 128 := by split_ifs <;> omega
    omega
  simp only [maskSub, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 8
  · have hb : ∀ (n : Nat), n.testBit i = hasBit8 n ⟨i, hi⟩ := fun n => by
      simp only [hasBit8, Nat.testBit, Nat.and_one_is_mod]
      cases h : (n >>> i) % 2 == 1 <;> simp_all
    rw [hb (k43SlotMask m1 m2), hb (mask8 E), hasBit8_k43SlotMask, hasBit8_mask8]
    cases hs : k43Slot m1 m2 ⟨i, hi⟩
    · simp
    · have hmem : (⟨i, hi⟩ : Fin 8) ∈ E := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      simp [hmem]
  · have hzero : (k43SlotMask m1 m2).testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt (show (256 : Nat) ≤ 2 ^ i by exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
    simp [hzero]

theorem k43_ham_p_le_two_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : Fin 7 → V} (hf_inj : Function.Injective f)
    (hf_p7 : ∀ i : Fin 6, G.Adj (f (p7 ⟨i.val, by omega⟩)) (f (p7 ⟨i.val + 1, by omega⟩)))
    (hf_A : ∀ i j : Fin 7, i.val < 4 → j.val < 4 → ¬ G.Adj (f i) (f j))
    (hf_B : ∀ i j : Fin 7, 4 ≤ i.val → 4 ≤ j.val → ¬ G.Adj (f i) (f j))
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hno6_forest : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic)
    (hvalid : ∀ v : V, (∀ i : Fin 7, v ≠ f i) → ForestCoverBipartiteF5B7.k43Valid (mask7 G f v) = true)
    {k : ℕ} (hk : k ≤ 4)
    (u w : Fin k → V) (q : ∀ j : Fin k, G.Walk (u j) (w j))
    (hq : ∀ j : Fin k, (q j).IsPath)
    (hdisj_q : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (q j₁).support.toFinset (q j₂).support.toFinset)
    (hout_q : ∀ j : Fin k, ∀ i : Fin 7, f i ∉ (q j).support.toFinset)
    (hcov : ∀ v : V, (∀ i : Fin 7, v ≠ f i) → ∃ j : Fin k, v ∈ (q j).support.toFinset)
    (hind_u : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) :
    ∃ F : Finset (Finset V), F.card ≤ 2 ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = S := by
  classical
  have hp7_inj : Function.Injective (f ∘ p7) := hf_inj.comp (by decide : Function.Injective p7)
  have hp7_img : Finset.univ.image (f ∘ p7) = Finset.univ.image f := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨p7 i, rfl⟩
    · rintro ⟨x, rfl⟩
      fin_cases x
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨5, rfl⟩
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨a, b, r, hr, hrs⟩ := splice_seven_path_gadgets G hp7_inj (fun _ => ∅)
      (leftEndGadget_empty G _) (fun i => edgeGadget_direct G (hf_p7 i))
      (rightEndGadget_empty G _) (fun _ _ => Finset.notMem_empty _)
      (fun _ _ _ => Finset.disjoint_empty_left _)
    have huniv : r.support.toFinset = Finset.univ := by
      rw [hrs, hp7_img]; ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
        true_and, Finset.biUnion_empty, Finset.notMem_empty, or_false, iff_true]
      by_contra h
      push Not at h
      obtain ⟨j, _⟩ := hcov v (fun i heq => h.1 i heq.symm)
      exact j.elim0
    refine ⟨{Finset.univ}, by simp, ?_, ?_, ?_⟩
    · intro S hS T hT hne; simp at hS hT; exact absurd (hS.trans hT.symm) hne
    · intro v; exact ⟨Finset.univ, by simp, Finset.mem_univ v⟩
    · intro S hS; simp at hS; exact ⟨a, b, r, hr, by rw [huniv, hS]⟩
  · have hk1 : 1 ≤ k := by omega
    have hu_mem : ∀ j : Fin k, u j ∈ (q j).support.toFinset := fun j =>
      List.mem_toFinset.mpr (q j).start_mem_support
    have hw_mem : ∀ j : Fin k, w j ∈ (q j).support.toFinset := fun j =>
      List.mem_toFinset.mpr (q j).end_mem_support
    have hu_out : ∀ j : Fin k, ∀ i : Fin 7, u j ≠ f i := fun j i heq =>
      hout_q j i (heq ▸ hu_mem j)
    have hw_out : ∀ j : Fin k, ∀ i : Fin 7, w j ≠ f i := fun j i heq =>
      hout_q j i (heq ▸ hw_mem j)
    have hu_ne : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → u j₁ ≠ u j₂ := fun j₁ j₂ hne heq =>
      Finset.disjoint_left.mp (hdisj_q j₁ j₂ hne) (hu_mem j₁) (by rw [heq]; exact hu_mem j₂)
    have hU : ∀ j : Fin k, ForestCoverBipartiteF5B7.k43Valid (mask7 G f (u j)) = true := fun j => hvalid (u j) (hu_out j)
    have hW : ∀ j : Fin k, ForestCoverBipartiteF5B7.k43Valid (mask7 G f (w j)) = true := fun j => hvalid (w j) (hw_out j)
    let E : Fin k → Finset (Fin 8) := fun j =>
      Finset.univ.filter (fun s : Fin 8 => k43Slot (mask7 G f (u j)) (mask7 G f (w j)) s = true)
    have hE1 : ∀ j : Fin k, 1 ≤ (E j).card := fun j => by
      have hcard : (E j).card = pop8 (k43SlotMask (mask7 G f (u j)) (mask7 G f (w j))) := by
        unfold pop8; simp only [hasBit8_k43SlotMask]; exact card_filter_fin8 _
      rw [hcard]
      exact ForestCoverBipartiteF5B7.k43_slots_ge_one (mask7_lt G f (u j)) (mask7_lt G f (w j)) (hU j) (hW j)
    have hnot_adj : ∀ (v : V) (x : Fin 7), hasBit7 (mask7 G f v) x = false → ¬ G.Adj v (f x) :=
      fun v x hx hadj => by
        have := (hasBit7_mask7_iff G f v x).mpr hadj
        rw [hx] at this; exact Bool.false_ne_true this
    have hE2 : ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
        2 ≤ (E j1 ∪ E j2 ∪ E j3).card := by
      intro j1 j2 j3 h12 h13 h23
      by_contra hlt
      let Uset := E j1 ∪ E j2 ∪ E j3
      have hle1 : pop8 (mask8 Uset) ≤ 1 := by rw [pop8_mask8]; dsimp only [Uset]; omega
      obtain ⟨x, y, hxy, hsp, hx1, hy1, hx2, hy2, hx3, hy3⟩ :=
        ForestCoverBipartiteF5B7.k43_hall1_common_two_misses (mask7_lt G f (u j1)) (mask7_lt G f (w j1)) (hU j1) (hW j1)
               (mask7_lt G f (u j2)) (mask7_lt G f (w j2)) (hU j2) (hW j2)
               (mask7_lt G f (u j3)) (mask7_lt G f (w j3)) (hU j3) (hW j3)
               hle1
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_right _ ht))
      have hfxy : ¬ G.Adj (f x) (f y) := by
        unfold ForestCoverBipartiteF5B7.samePart7 at hsp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsp
        rcases hsp with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
        · exact hf_A x y hxA hyA
        · exact hf_B x y hxB hyB
      refine hno5_ind {u j1, u j2, u j3, f x, f y} ?_ ?_
      · simp [Finset.card_insert_of_notMem, hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j2 j3 h23,
          hu_out j1 x, hu_out j2 x, hu_out j3 x, hu_out j1 y, hu_out j2 y, hu_out j3 y, hf_inj.ne hxy]
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact G.loopless.irrefl _ hab
        · exact hind_u j1 j2 h12 hab
        · exact hind_u j1 j3 h13 hab
        · exact hnot_adj _ _ hx1 hab
        · exact hnot_adj _ _ hy1 hab
        · exact hind_u j1 j2 h12 hab.symm
        · exact G.loopless.irrefl _ hab
        · exact hind_u j2 j3 h23 hab
        · exact hnot_adj _ _ hx2 hab
        · exact hnot_adj _ _ hy2 hab
        · exact hind_u j1 j3 h13 hab.symm
        · exact hind_u j2 j3 h23 hab.symm
        · exact G.loopless.irrefl _ hab
        · exact hnot_adj _ _ hx3 hab
        · exact hnot_adj _ _ hy3 hab
        · exact hnot_adj _ _ hx1 hab.symm
        · exact hnot_adj _ _ hx2 hab.symm
        · exact hnot_adj _ _ hx3 hab.symm
        · exact G.loopless.irrefl _ hab
        · exact hfxy hab
        · exact hnot_adj _ _ hy1 hab.symm
        · exact hnot_adj _ _ hy2 hab.symm
        · exact hnot_adj _ _ hy3 hab.symm
        · exact hfxy hab.symm
        · exact G.loopless.irrefl _ hab
    have hE3 : ∀ j1 j2 j3 j4 : Fin k,
        j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
        3 ≤ (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card := by
      intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
      by_contra hlt
      let Uset := E j1 ∪ E j2 ∪ E j3 ∪ E j4
      have hle2 : pop8 (mask8 Uset) ≤ 2 := by rw [pop8_mask8]; dsimp only [Uset]; omega
      have hres :=
        ForestCoverBipartiteF5B7.k43_hall2_miss_or_double_star (mask7_lt G f (u j1)) (mask7_lt G f (w j1)) (hU j1) (hW j1)
               (mask7_lt G f (u j2)) (mask7_lt G f (w j2)) (hU j2) (hW j2)
               (mask7_lt G f (u j3)) (mask7_lt G f (w j3)) (hU j3) (hW j3)
               (mask7_lt G f (u j4)) (mask7_lt G f (w j4)) (hU j4) (hW j4)
               hle2
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht))))
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht))))
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
               (maskSub_of_subset_fin8 (fun t ht => Finset.mem_union_right _ ht))
      rcases hres with ⟨x, hx1, hx2, hx3, hx4⟩ | ⟨hb1, hb2, hb3, hb4⟩
      · refine hno5_ind {u j1, u j2, u j3, u j4, f x} ?_ ?_
        · simp [Finset.card_insert_of_notMem, hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j1 j4 h14,
            hu_ne j2 j3 h23, hu_ne j2 j4 h24, hu_ne j3 j4 h34,
            hu_out j1 x, hu_out j2 x, hu_out j3 x, hu_out j4 x]
        · intro a ha b hb hab
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
          · exact G.loopless.irrefl _ hab
          · exact hind_u j1 j2 h12 hab
          · exact hind_u j1 j3 h13 hab
          · exact hind_u j1 j4 h14 hab
          · exact hnot_adj _ _ hx1 hab
          · exact hind_u j1 j2 h12 hab.symm
          · exact G.loopless.irrefl _ hab
          · exact hind_u j2 j3 h23 hab
          · exact hind_u j2 j4 h24 hab
          · exact hnot_adj _ _ hx2 hab
          · exact hind_u j1 j3 h13 hab.symm
          · exact hind_u j2 j3 h23 hab.symm
          · exact G.loopless.irrefl _ hab
          · exact hind_u j3 j4 h34 hab
          · exact hnot_adj _ _ hx3 hab
          · exact hind_u j1 j4 h14 hab.symm
          · exact hind_u j2 j4 h24 hab.symm
          · exact hind_u j3 j4 h34 hab.symm
          · exact G.loopless.irrefl _ hab
          · exact hnot_adj _ _ hx4 hab
          · exact hnot_adj _ _ hx1 hab.symm
          · exact hnot_adj _ _ hx2 hab.symm
          · exact hnot_adj _ _ hx3 hab.symm
          · exact hnot_adj _ _ hx4 hab.symm
          · exact G.loopless.irrefl _ hab
      · let U4 : Finset V := {u j1, u j2, u j3, u j4}
        have hnb : ∀ (v : V), (!(hasBit7 (mask7 G f v) 1 && hasBit7 (mask7 G f v) 2) = true) →
            ¬ (G.Adj v (f 1) ∧ G.Adj v (f 2)) := fun v hv ⟨h1, h2⟩ => by
          rw [(hasBit7_mask7_iff G f v 1).mpr h1, (hasBit7_mask7_iff G f v 2).mpr h2] at hv
          simp at hv
        refine hno6_forest (insert (f 1) (insert (f 2) U4)) ?_ ?_
        · simp [U4, Finset.card_insert_of_notMem, hf_inj.ne (by decide : (1 : Fin 7) ≠ 2),
            (hu_out j1 1).symm, (hu_out j2 1).symm, (hu_out j3 1).symm, (hu_out j4 1).symm,
            (hu_out j1 2).symm, (hu_out j2 2).symm, (hu_out j3 2).symm, (hu_out j4 2).symm,
            hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j1 j4 h14,
            hu_ne j2 j3 h23, hu_ne j2 j4 h24, hu_ne j3 j4 h34]
        · refine isAcyclic_double_star_six G ?_ (hf_A 1 2 (by decide) (by decide)) ?_
          · intro a ha b hb hab
            simp only [U4, Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
            · exact G.loopless.irrefl _ hab
            · exact hind_u j1 j2 h12 hab
            · exact hind_u j1 j3 h13 hab
            · exact hind_u j1 j4 h14 hab
            · exact hind_u j1 j2 h12 hab.symm
            · exact G.loopless.irrefl _ hab
            · exact hind_u j2 j3 h23 hab
            · exact hind_u j2 j4 h24 hab
            · exact hind_u j1 j3 h13 hab.symm
            · exact hind_u j2 j3 h23 hab.symm
            · exact G.loopless.irrefl _ hab
            · exact hind_u j3 j4 h34 hab
            · exact hind_u j1 j4 h14 hab.symm
            · exact hind_u j2 j4 h24 hab.symm
            · exact hind_u j3 j4 h34 hab.symm
            · exact G.loopless.irrefl _ hab
          · intro a ha
            simp only [U4, Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with rfl | rfl | rfl | rfl
            · exact hnb _ hb1
            · exact hnb _ hb2
            · exact hnb _ hb3
            · exact hnb _ hb4
    obtain ⟨drop, σ, hσ_inj, hσ_mem⟩ := exists_inj_deficiency_one_le_four hk1 hk E hE1 hE2 hE3
    let T : Fin 8 → Finset V := fun s =>
      if h : ∃ j : {j : Fin k // j ≠ drop}, σ j = s then (q (Classical.choose h).1).support.toFinset else ∅
    have hT_eq : ∀ j : {j : Fin k // j ≠ drop}, T (σ j) = (q j.1).support.toFinset := fun j => by
      have h : ∃ j' : {j : Fin k // j ≠ drop}, σ j' = σ j := ⟨j, rfl⟩
      change (if h' : ∃ j' : {j : Fin k // j ≠ drop}, σ j' = σ j then (q (Classical.choose h').1).support.toFinset else ∅) = _
      rw [dif_pos h, hσ_inj (Classical.choose_spec h)]
    have hL : LeftEndGadget G ((f ∘ p7) 0) (T 0) := by
      by_cases h : ∃ j : {j : Fin k // j ≠ drop}, σ j = 0
      · simp only [T, dif_pos h, Function.comp_apply, p7]
        set j := Classical.choose h
        have hslot : k43Slot (mask7 G f (u j.1)) (mask7 G f (w j.1)) 0 = true := by
          have hm := hσ_mem j; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
        change (hasBit7 (mask7 G f (u j.1)) 0 || hasBit7 (mask7 G f (w j.1)) 0) = true at hslot
        simp only [Bool.or_eq_true, hasBit7_mask7_iff] at hslot
        rcases hslot with hu0 | hw0
        · have hrev : (q j.1).reverse.support.toFinset = (q j.1).support.toFinset := by
            ext z; simp [Walk.support_reverse]
          rw [← hrev]
          exact leftEndGadget_splice G (q j.1).reverse (hq j.1).reverse (hrev.symm ▸ hout_q j.1 0) hu0
        · exact leftEndGadget_splice G (q j.1) (hq j.1) (hout_q j.1 0) hw0
      · simp only [T, dif_neg h]; exact leftEndGadget_empty G _
    have hR : RightEndGadget G ((f ∘ p7) 6) (T 7) := by
      by_cases h : ∃ j : {j : Fin k // j ≠ drop}, σ j = 7
      · simp only [T, dif_pos h, Function.comp_apply, p7]
        set j := Classical.choose h
        have hslot : k43Slot (mask7 G f (u j.1)) (mask7 G f (w j.1)) 7 = true := by
          have hm := hσ_mem j; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
        change (hasBit7 (mask7 G f (u j.1)) 3 || hasBit7 (mask7 G f (w j.1)) 3) = true at hslot
        simp only [Bool.or_eq_true, hasBit7_mask7_iff] at hslot
        rcases hslot with hu3 | hw3
        · exact rightEndGadget_splice G (q j.1) (hq j.1) (hout_q j.1 3) hu3.symm
        · have hrev : (q j.1).reverse.support.toFinset = (q j.1).support.toFinset := by
            ext z; simp [Walk.support_reverse]
          rw [← hrev]
          exact rightEndGadget_splice G (q j.1).reverse (hq j.1).reverse (hrev.symm ▸ hout_q j.1 3) hw3.symm
      · simp only [T, dif_neg h]; exact rightEndGadget_empty G _
    have hE_gad : ∀ i : Fin 6,
        EdgeGadget G ((f ∘ p7) ⟨i.val, by omega⟩) ((f ∘ p7) ⟨i.val + 1, by omega⟩) (T ⟨i.val + 1, by omega⟩) := fun i => by
      by_cases h : ∃ j : {j : Fin k // j ≠ drop}, σ j = ⟨i.val + 1, by omega⟩
      · simp only [T, dif_pos h]
        set j := Classical.choose h
        have hslot : k43Slot (mask7 G f (u j.1)) (mask7 G f (w j.1)) ⟨i.val + 1, by omega⟩ = true := by
          have hm := hσ_mem j; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
        have hne_c : (f ∘ p7) ⟨i.val, by omega⟩ ≠ (f ∘ p7) ⟨i.val + 1, by omega⟩ := (hf_p7 i).ne
        have hadj_or :
            (G.Adj (u j.1) ((f ∘ p7) ⟨i.val, by omega⟩) ∧ G.Adj (w j.1) ((f ∘ p7) ⟨i.val + 1, by omega⟩)) ∨
            (G.Adj (u j.1) ((f ∘ p7) ⟨i.val + 1, by omega⟩) ∧ G.Adj (w j.1) ((f ∘ p7) ⟨i.val, by omega⟩)) := by
          fin_cases i <;>
            simpa only [k43Slot, p7, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true,
              hasBit7_mask7_iff] using hslot
        rcases hadj_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact edgeGadget_splice G (q j.1) (hq j.1) (hout_q j.1 _) (hout_q j.1 _) hne_c h1.symm h2
        · have hrev : (q j.1).reverse.support.toFinset = (q j.1).support.toFinset := by
            ext z; simp [Walk.support_reverse]
          rw [← hrev]
          exact edgeGadget_splice G (q j.1).reverse (hq j.1).reverse
            (hrev.symm ▸ hout_q j.1 _) (hrev.symm ▸ hout_q j.1 _) hne_c h2.symm h1
      · simp only [T, dif_neg h]; exact edgeGadget_direct G (hf_p7 i)
    have hdisj_c : ∀ s : Fin 8, ∀ l : Fin 7, (f ∘ p7) l ∉ T s := fun s l => by
      by_cases h : ∃ j : {j : Fin k // j ≠ drop}, σ j = s
      · simp only [T, dif_pos h]; exact hout_q _ _
      · simp only [T, dif_neg h]; exact Finset.notMem_empty _
    have hdisj_T : ∀ s₁ s₂ : Fin 8, s₁ ≠ s₂ → Disjoint (T s₁) (T s₂) := fun s₁ s₂ hne => by
      by_cases h1 : ∃ j : {j : Fin k // j ≠ drop}, σ j = s₁ <;>
        by_cases h2 : ∃ j : {j : Fin k // j ≠ drop}, σ j = s₂
      · simp only [T, dif_pos h1, dif_pos h2]
        have hjne : (Classical.choose h1).1 ≠ (Classical.choose h2).1 := fun heq => by
          have : Classical.choose h1 = Classical.choose h2 := Subtype.ext heq
          exact hne ((Classical.choose_spec h1).symm.trans (by rw [this]; exact Classical.choose_spec h2))
        exact hdisj_q _ _ hjne
      · simp only [T, dif_pos h1, dif_neg h2, Finset.disjoint_empty_right]
      · simp only [T, dif_neg h1, dif_pos h2, Finset.disjoint_empty_left]
      · simp only [T, dif_neg h1, dif_neg h2, Finset.disjoint_empty_left]
    obtain ⟨a, b, r, hr, hrs⟩ := splice_seven_path_gadgets G hp7_inj T hL hE_gad hR hdisj_c hdisj_T
    have hdisj_drop : Disjoint r.support.toFinset (q drop).support.toFinset := by
      rw [hrs, hp7_img, Finset.disjoint_union_left]
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hv1 hv2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
        exact hout_q drop i hv2
      · rw [Finset.disjoint_biUnion_left]
        intro s _
        by_cases h : ∃ j : {j : Fin k // j ≠ drop}, σ j = s
        · simp only [T, dif_pos h]
          exact hdisj_q (Classical.choose h).1 drop (Classical.choose h).2
        · simp only [T, dif_neg h]; exact Finset.disjoint_empty_left _
    refine ⟨{r.support.toFinset, (q drop).support.toFinset}, Finset.card_le_two, ?_, ?_, ?_⟩
    · intro S hS T' hT' hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT'
      rcases hS with rfl | rfl <;> rcases hT' with rfl | rfl
      · exact absurd rfl hne
      · exact hdisj_drop
      · exact hdisj_drop.symm
      · exact absurd rfl hne
    · intro v
      by_cases hv : ∃ i : Fin 7, v = f i
      · obtain ⟨i, rfl⟩ := hv
        refine ⟨r.support.toFinset, by simp, ?_⟩
        rw [hrs, hp7_img]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      · push Not at hv
        obtain ⟨j, hj⟩ := hcov v hv
        by_cases hjd : j = drop
        · rw [hjd] at hj; exact ⟨(q drop).support.toFinset, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hj⟩
        · refine ⟨r.support.toFinset, by simp, ?_⟩
          rw [hrs]; exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨σ ⟨j, hjd⟩, Finset.mem_univ _, by rwa [hT_eq ⟨j, hjd⟩]⟩)
    · intro S hS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl
      · exact ⟨a, b, r, hr, rfl⟩
      · exact ⟨u drop, w drop, q drop, hq drop, rfl⟩

theorem k43_k13a_p_le_two_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : Fin 7 → V} (hf_inj : Function.Injective f)
    (hf_p6 : ∀ i : Fin 5, G.Adj (f (p6 ⟨i.val, by omega⟩)) (f (p6 ⟨i.val + 1, by omega⟩)))
    (hvalid : ∀ v : V, (∀ i : Fin 7, v ≠ f i) → ForestCoverBipartiteF5B7.k13aValid (mask7 G f v) = true)
    {k : ℕ} (hk : k ≤ 4)
    (u w : Fin k → V) (q : ∀ j : Fin k, G.Walk (u j) (w j))
    (hq : ∀ j : Fin k, (q j).IsPath)
    (hdisj_q : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (q j₁).support.toFinset (q j₂).support.toFinset)
    (hout_q : ∀ j : Fin k, ∀ i : Fin 6, f (p6 i) ∉ (q j).support.toFinset)
    (hcov : ∀ v : V, (∀ i : Fin 6, v ≠ f (p6 i)) → ∃ j : Fin k, v ∈ (q j).support.toFinset) :
    ∃ F : Finset (Finset V), F.card ≤ 2 ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = S := by
  classical
  have hp6_inj : Function.Injective (f ∘ p6) := hf_inj.comp (by decide : Function.Injective p6)
  have hf0_not_p6 : ∀ i : Fin 6, f 0 ≠ f (p6 i) := fun i heq => by
    have h0 := hf_inj heq
    fin_cases i <;> simp [p6] at h0
  obtain ⟨drop, hdrop⟩ := hcov (f 0) hf0_not_p6
  have hk_pos : 1 ≤ k := by have := drop.isLt; omega

  have hk_eq : k = (k - 1) + 1 := by omega
  let ι : Fin (k - 1) → {j : Fin k // j ≠ drop} := fun t =>
    ⟨(drop.cast hk_eq).succAbove t |>.cast hk_eq.symm, by
      intro heq
      have h1 : (drop.cast hk_eq).succAbove t = drop.cast hk_eq := by
        apply Fin.ext; simpa using congrArg Fin.val heq
      exact Fin.succAbove_ne (drop.cast hk_eq) t h1⟩
  have hι_inj : Function.Injective ι := by
    intro a b hab
    have hval : ((drop.cast hk_eq).succAbove a).val = ((drop.cast hk_eq).succAbove b).val :=
      congrArg (fun x => x.1.val) hab
    exact Fin.succAbove_right_injective (Fin.ext hval)
  have hι_surj : ∀ j : {j : Fin k // j ≠ drop}, ∃ t : Fin (k - 1), ι t = j := by
    intro ⟨j, hj⟩
    have hj' : j.cast hk_eq ≠ drop.cast hk_eq := fun h =>
      hj (Fin.ext (by simpa using congrArg Fin.val h))
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hj'
    refine ⟨t, Subtype.ext (Fin.ext ?_)⟩
    simpa [ι] using congrArg Fin.val ht
  have hout_other : ∀ j : Fin k, j ≠ drop → ∀ i : Fin 7, f i ∉ (q j).support.toFinset := by
    intro j hjd i hmem
    fin_cases i
    · exact Finset.disjoint_left.mp (hdisj_q j drop hjd) hmem hdrop
    · exact hout_q j 0 hmem
    · exact hout_q j 2 hmem
    · exact hout_q j 4 hmem
    · exact hout_q j 1 hmem
    · exact hout_q j 3 hmem
    · exact hout_q j 5 hmem
  let E : Fin (k - 1) → Finset (Fin 7) := fun t =>
    Finset.univ.filter (fun s : Fin 7 =>
      k13aSlot (mask7 G f (u (ι t).1)) (mask7 G f (w (ι t).1)) s = true)
  have hE3 : ∀ t : Fin (k - 1), 3 ≤ (E t).card := fun t => by
    have hu_out : ∀ i : Fin 7, u (ι t).1 ≠ f i := fun i heq =>
      hout_other (ι t).1 (ι t).2 i (heq ▸ List.mem_toFinset.mpr (q (ι t).1).start_mem_support)
    have hw_out : ∀ i : Fin 7, w (ι t).1 ≠ f i := fun i heq =>
      hout_other (ι t).1 (ι t).2 i (heq ▸ List.mem_toFinset.mpr (q (ι t).1).end_mem_support)
    have hcard : (E t).card = k13aSlotCount (mask7 G f (u (ι t).1)) (mask7 G f (w (ι t).1)) :=
      card_filter_fin7 _
    rw [hcard]
    exact ForestCoverBipartiteF5B7.k13a_slots_ge_three (mask7_lt G f _) (mask7_lt G f _) (hvalid _ hu_out) (hvalid _ hw_out)
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := exists_inj_greedy_le_three (by omega : k - 1 ≤ 3) E hE3
  let T : Fin 7 → Finset V := fun s =>
    if h : ∃ t : Fin (k - 1), σ t = s then (q (ι (Classical.choose h)).1).support.toFinset else ∅
  have hT_eq : ∀ t : Fin (k - 1), T (σ t) = (q (ι t).1).support.toFinset := fun t => by
    have h : ∃ t' : Fin (k - 1), σ t' = σ t := ⟨t, rfl⟩
    change (if h' : ∃ t' : Fin (k - 1), σ t' = σ t then (q (ι (Classical.choose h')).1).support.toFinset else ∅) = _
    rw [dif_pos h, hσ_inj (Classical.choose_spec h)]
  have hL : LeftEndGadget G ((f ∘ p6) 0) (T 0) := by
    by_cases h : ∃ t : Fin (k - 1), σ t = 0
    · simp only [T, dif_pos h, Function.comp_apply, p6]
      set t := Classical.choose h
      have hslot : k13aSlot (mask7 G f (u (ι t).1)) (mask7 G f (w (ι t).1)) 0 = true := by
        have hm := hσ_mem t; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
      change (hasBit7 (mask7 G f (u (ι t).1)) 1 || hasBit7 (mask7 G f (w (ι t).1)) 1) = true at hslot
      simp only [Bool.or_eq_true, hasBit7_mask7_iff] at hslot
      rcases hslot with hu1 | hw1
      · have hrev : (q (ι t).1).reverse.support.toFinset = (q (ι t).1).support.toFinset := by
          ext z; simp [Walk.support_reverse]
        rw [← hrev]
        exact leftEndGadget_splice G (q (ι t).1).reverse (hq (ι t).1).reverse
          (hrev.symm ▸ hout_q (ι t).1 0) hu1
      · exact leftEndGadget_splice G (q (ι t).1) (hq (ι t).1) (hout_q (ι t).1 0) hw1
    · simp only [T, dif_neg h]; exact leftEndGadget_empty G _
  have hR : RightEndGadget G ((f ∘ p6) 5) (T 6) := by
    by_cases h : ∃ t : Fin (k - 1), σ t = 6
    · simp only [T, dif_pos h, Function.comp_apply, p6]
      set t := Classical.choose h
      have hslot : k13aSlot (mask7 G f (u (ι t).1)) (mask7 G f (w (ι t).1)) 6 = true := by
        have hm := hσ_mem t; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
      change (hasBit7 (mask7 G f (u (ι t).1)) 6 || hasBit7 (mask7 G f (w (ι t).1)) 6) = true at hslot
      simp only [Bool.or_eq_true, hasBit7_mask7_iff] at hslot
      rcases hslot with hu6 | hw6
      · exact rightEndGadget_splice G (q (ι t).1) (hq (ι t).1) (hout_q (ι t).1 5) hu6.symm
      · have hrev : (q (ι t).1).reverse.support.toFinset = (q (ι t).1).support.toFinset := by
          ext z; simp [Walk.support_reverse]
        rw [← hrev]
        exact rightEndGadget_splice G (q (ι t).1).reverse (hq (ι t).1).reverse
          (hrev.symm ▸ hout_q (ι t).1 5) hw6.symm
    · simp only [T, dif_neg h]; exact rightEndGadget_empty G _
  have hE_gad : ∀ i : Fin 5,
      EdgeGadget G ((f ∘ p6) ⟨i.val, by omega⟩) ((f ∘ p6) ⟨i.val + 1, by omega⟩) (T ⟨i.val + 1, by omega⟩) := fun i => by
    by_cases h : ∃ t : Fin (k - 1), σ t = ⟨i.val + 1, by omega⟩
    · simp only [T, dif_pos h]
      set t := Classical.choose h
      have hslot : k13aSlot (mask7 G f (u (ι t).1)) (mask7 G f (w (ι t).1)) ⟨i.val + 1, by omega⟩ = true := by
        have hm := hσ_mem t; rw [Classical.choose_spec h] at hm; exact (Finset.mem_filter.mp hm).2
      have hne_c : (f ∘ p6) ⟨i.val, by omega⟩ ≠ (f ∘ p6) ⟨i.val + 1, by omega⟩ := (hf_p6 i).ne
      have hadj_or :
          (G.Adj (u (ι t).1) ((f ∘ p6) ⟨i.val, by omega⟩) ∧ G.Adj (w (ι t).1) ((f ∘ p6) ⟨i.val + 1, by omega⟩)) ∨
          (G.Adj (u (ι t).1) ((f ∘ p6) ⟨i.val + 1, by omega⟩) ∧ G.Adj (w (ι t).1) ((f ∘ p6) ⟨i.val, by omega⟩)) := by
        fin_cases i <;>
          simpa only [k13aSlot, p6, Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true,
            hasBit7_mask7_iff] using hslot
      rcases hadj_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact edgeGadget_splice G (q (ι t).1) (hq (ι t).1) (hout_q (ι t).1 _) (hout_q (ι t).1 _) hne_c h1.symm h2
      · have hrev : (q (ι t).1).reverse.support.toFinset = (q (ι t).1).support.toFinset := by
          ext z; simp [Walk.support_reverse]
        rw [← hrev]
        exact edgeGadget_splice G (q (ι t).1).reverse (hq (ι t).1).reverse
          (hrev.symm ▸ hout_q (ι t).1 _) (hrev.symm ▸ hout_q (ι t).1 _) hne_c h2.symm h1
    · simp only [T, dif_neg h]; exact edgeGadget_direct G (hf_p6 i)
  have hdisj_c : ∀ s : Fin 7, ∀ l : Fin 6, (f ∘ p6) l ∉ T s := fun s l => by
    by_cases h : ∃ t : Fin (k - 1), σ t = s
    · simp only [T, dif_pos h]; exact hout_q _ _
    · simp only [T, dif_neg h]; exact Finset.notMem_empty _
  have hdisj_T : ∀ s₁ s₂ : Fin 7, s₁ ≠ s₂ → Disjoint (T s₁) (T s₂) := fun s₁ s₂ hne => by
    by_cases h1 : ∃ t : Fin (k - 1), σ t = s₁ <;> by_cases h2 : ∃ t : Fin (k - 1), σ t = s₂
    · simp only [T, dif_pos h1, dif_pos h2]
      have hjne : (ι (Classical.choose h1)).1 ≠ (ι (Classical.choose h2)).1 := fun heq => by
        have ht : Classical.choose h1 = Classical.choose h2 := hι_inj (Subtype.ext heq)
        exact hne ((Classical.choose_spec h1).symm.trans (by rw [ht]; exact Classical.choose_spec h2))
      exact hdisj_q _ _ hjne
    · simp only [T, dif_pos h1, dif_neg h2, Finset.disjoint_empty_right]
    · simp only [T, dif_neg h1, dif_pos h2, Finset.disjoint_empty_left]
    · simp only [T, dif_neg h1, dif_neg h2, Finset.disjoint_empty_left]
  obtain ⟨a, b, r, hr, hrs⟩ := splice_six_path_gadgets G hp6_inj T hL hE_gad hR hdisj_c hdisj_T
  have hdisj_drop : Disjoint r.support.toFinset (q drop).support.toFinset := by
    rw [hrs, Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv1
      exact hout_q drop i hv2
    · rw [Finset.disjoint_biUnion_left]
      intro s _
      by_cases h : ∃ t : Fin (k - 1), σ t = s
      · simp only [T, dif_pos h]
        exact hdisj_q (ι (Classical.choose h)).1 drop (ι (Classical.choose h)).2
      · simp only [T, dif_neg h]; exact Finset.disjoint_empty_left _
  refine ⟨{r.support.toFinset, (q drop).support.toFinset}, Finset.card_le_two, ?_, ?_, ?_⟩
  · intro S hS T' hT' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS hT'
    rcases hS with rfl | rfl <;> rcases hT' with rfl | rfl
    · exact absurd rfl hne
    · exact hdisj_drop
    · exact hdisj_drop.symm
    · exact absurd rfl hne
  · intro v
    by_cases hv : ∃ i : Fin 6, v = f (p6 i)
    · obtain ⟨i, rfl⟩ := hv
      refine ⟨r.support.toFinset, by simp, ?_⟩
      rw [hrs]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · push Not at hv
      obtain ⟨j, hj⟩ := hcov v hv
      by_cases hjd : j = drop
      · rw [hjd] at hj; exact ⟨(q drop).support.toFinset, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hj⟩
      · obtain ⟨t, ht⟩ := hι_surj ⟨j, hjd⟩
        refine ⟨r.support.toFinset, by simp, ?_⟩
        rw [hrs]; refine Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨σ t, Finset.mem_univ _, ?_⟩)
        rw [hT_eq t, ht]; exact hj
  · intro S hS
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · exact ⟨a, b, r, hr, rfl⟩
    · exact ⟨u drop, w drop, q drop, hq drop, rfl⟩

end B7GraphClosure

end ForestCoverBipartiteF5B7Close
