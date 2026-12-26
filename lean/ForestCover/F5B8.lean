-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5B8

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma path_append_edge {a b c d : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath)
    (hdisj : Disjoint p.support.toFinset q.support.toFinset)
    (hbc : G.Adj b c) :
    ∃ r : G.Walk a d, r.IsPath ∧
      r.support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
  refine ⟨p.append (SimpleGraph.Walk.cons hbc q), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    exact List.Nodup.append hp.support_nodup hq.support_nodup (by
      intro x hxp hxq
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxp) (List.mem_toFinset.mpr hxq))
  · ext x
    simp only [List.mem_toFinset, Finset.mem_union, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append]

lemma singleton_path (v : V) :
    ∃ r : G.Walk v v, r.IsPath ∧ r.support.toFinset = {v} :=
  ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

def EdgeGadget (x y : V) (S : Finset V) : Prop :=
  ∃ r : G.Walk x y, r.IsPath ∧ r.support.toFinset = {x, y} ∪ S

lemma edgeGadget_direct {x y : V} (hxy : G.Adj x y) :
    EdgeGadget G x y ∅ := by
  refine ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [SimpleGraph.Adj.ne hxy]
  · ext z; simp

lemma edgeGadget_splice {x y u v : V}
    (q : G.Walk u v) (hq : q.IsPath)
    (hxq : x ∉ q.support.toFinset) (hyq : y ∉ q.support.toFinset)
    (hxy : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) :
    EdgeGadget G x y q.support.toFinset := by
  have h1 : ∃ r1 : G.Walk x v, r1.IsPath ∧ r1.support.toFinset = {x} ∪ q.support.toFinset := by
    refine ⟨SimpleGraph.Walk.cons hxu q, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      exact ⟨fun h => hxq (List.mem_toFinset.mpr h), hq.support_nodup⟩
    · ext z; simp [SimpleGraph.Walk.support_cons]
  obtain ⟨r1, hr1, hr1s⟩ := h1
  have hdisj : Disjoint r1.support.toFinset ({y} : Finset V) := by
    rw [hr1s, Finset.disjoint_left]
    intro z hz hzy
    simp only [Finset.mem_singleton] at hzy; subst hzy
    simp only [Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | hmem
    · exact hxy rfl
    · exact hyq hmem
  obtain ⟨r2, hr2, hr2s⟩ := path_append_edge G r1 hr1 SimpleGraph.Walk.nil
    SimpleGraph.Walk.IsPath.nil (by simpa using hdisj) hvy
  refine ⟨r2, hr2, ?_⟩
  rw [hr2s, hr1s]; ext z; simp

lemma chain_edgeGadget {a x y : V} {S T : Finset V}
    (p : G.Walk a x) (hp : p.IsPath) (hps : p.support.toFinset = S)
    (hg : EdgeGadget G x y T)
    (hyS : y ∉ S)
    (hST : Disjoint S T) :
    ∃ r : G.Walk a y, r.IsPath ∧ r.support.toFinset = S ∪ {y} ∪ T := by
  obtain ⟨q, hq, hqs⟩ := hg
  have hxS : x ∈ S := hps ▸ List.mem_toFinset.mpr p.end_mem_support
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)

  cases q with
  | nil => exact absurd rfl hxy
  | @cons _ w _ hxw q' =>
    have hq'_nodup : q'.support.Nodup := by
      have := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
      exact this.2
    have hq'_path : q'.IsPath := (SimpleGraph.Walk.isPath_def _).mpr hq'_nodup
    have hx_not_q' : x ∉ q'.support.toFinset := by
      have := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
      intro h; exact this.1 (List.mem_toFinset.mp h)
    have hq'_sub : q'.support.toFinset ⊆ {y} ∪ T := by
      intro z hz
      have hzq : z ∈ (SimpleGraph.Walk.cons hxw q').support.toFinset := by
        rw [List.mem_toFinset, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem x (List.mem_toFinset.mp hz)
      rw [hqs] at hzq
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hzq ⊢
      rcases hzq with (rfl | rfl) | hT
      · exact absurd hz hx_not_q'
      · exact Or.inl rfl
      · exact Or.inr hT
    have hdisj : Disjoint p.support.toFinset q'.support.toFinset := by
      rw [hps, Finset.disjoint_left]
      intro z hzS hzq'
      have h := hq'_sub hzq'
      simp only [Finset.mem_union, Finset.mem_singleton] at h
      rcases h with rfl | hzT
      · exact hyS hzS
      · exact Finset.disjoint_left.mp hST hzS hzT
    obtain ⟨r, hr, hrs⟩ := path_append_edge G p hp q' hq'_path hdisj hxw
    refine ⟨r, hr, ?_⟩
    rw [hrs, hps]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (hzS | hzq')
      · exact Or.inl (Or.inl hzS)
      · have h := hq'_sub hzq'
        simp only [Finset.mem_union, Finset.mem_singleton] at h
        rcases h with rfl | hzT
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hzT
    · rintro ((hzS | rfl) | hzT)
      · exact Or.inl hzS
      · exact Or.inr (List.mem_toFinset.mpr q'.end_mem_support)
      · have hzq : z ∈ (SimpleGraph.Walk.cons hxw q').support.toFinset := by
          rw [hqs]; exact Finset.mem_union_right _ hzT
        rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hzq
        rcases hzq with rfl | hzq'
        · exact Or.inl hxS
        · exact Or.inr (List.mem_toFinset.mpr hzq')

theorem splice_seven_edge_gadgets {c : Fin 8 → V}
    (hc : Function.Injective c)
    (T : Fin 7 → Finset V)
    (hg : ∀ i : Fin 7, EdgeGadget G (c i.castSucc) (c i.succ) (T i))
    (hdisj_c : ∀ i : Fin 7, ∀ j : Fin 8, c j ∉ T i)
    (hdisj_T : ∀ i j : Fin 7, i ≠ j → Disjoint (T i) (T j)) :
    ∃ r : G.Walk (c 0) (c 7), r.IsPath ∧
      r.support.toFinset = Finset.univ.image c ∪ (T 0 ∪ T 1 ∪ T 2 ∪ T 3 ∪ T 4 ∪ T 5 ∪ T 6) := by
  have hne : ∀ i j : Fin 8, i ≠ j → c i ≠ c j := fun i j h => fun heq => h (hc heq)
  have h0 := chain_edgeGadget G (SimpleGraph.Walk.nil : G.Walk (c 0) (c 0)) SimpleGraph.Walk.IsPath.nil
    (S := {c 0}) (by simp) (hg 0) (by simp [hne 1 0 (by decide)])
    (Finset.disjoint_left.mpr (fun z hz hT => by simp only [Finset.mem_singleton] at hz; exact hdisj_c 0 0 (hz ▸ hT)))
  obtain ⟨r1, hr1, hr1s⟩ := h0
  have h1 := chain_edgeGadget G r1 hr1 hr1s (hg 1)
    (by simp [hne 2 0 (by decide), hne 2 1 (by decide), hdisj_c 0 2])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hz0
      · exact hdisj_c 1 0 hT
      · exact hdisj_c 1 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 1 (by decide)) hz0 hT))
  obtain ⟨r2, hr2, hr2s⟩ := h1
  have h2 := chain_edgeGadget G r2 hr2 hr2s (hg 2)
    (by simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), hdisj_c 0 3, hdisj_c 1 3])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((rfl | rfl) | hz0) | rfl) | hz1
      · exact hdisj_c 2 0 hT
      · exact hdisj_c 2 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 2 (by decide)) hz0 hT
      · exact hdisj_c 2 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 2 (by decide)) hz1 hT))
  obtain ⟨r3, hr3, hr3s⟩ := h2
  have h3 := chain_edgeGadget G r3 hr3 hr3s (hg 3)
    (by simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
      hdisj_c 0 4, hdisj_c 1 4, hdisj_c 2 4])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2
      · exact hdisj_c 3 0 hT
      · exact hdisj_c 3 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 3 (by decide)) hz0 hT
      · exact hdisj_c 3 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 3 (by decide)) hz1 hT
      · exact hdisj_c 3 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 3 (by decide)) hz2 hT))
  obtain ⟨r4, hr4, hr4s⟩ := h3
  have h4 := chain_edgeGadget G r4 hr4 hr4s (hg 4)
    (by simp [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
      hne 5 4 (by decide), hdisj_c 0 5, hdisj_c 1 5, hdisj_c 2 5, hdisj_c 3 5])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3
      · exact hdisj_c 4 0 hT
      · exact hdisj_c 4 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 4 (by decide)) hz0 hT
      · exact hdisj_c 4 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 4 (by decide)) hz1 hT
      · exact hdisj_c 4 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 4 (by decide)) hz2 hT
      · exact hdisj_c 4 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 4 (by decide)) hz3 hT))
  obtain ⟨r5, hr5, hr5s⟩ := h4
  have h5 := chain_edgeGadget G r5 hr5 hr5s (hg 5)
    (by simp [hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide),
      hne 6 4 (by decide), hne 6 5 (by decide), hdisj_c 0 6, hdisj_c 1 6, hdisj_c 2 6, hdisj_c 3 6, hdisj_c 4 6])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3) | rfl) | hz4
      · exact hdisj_c 5 0 hT
      · exact hdisj_c 5 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 5 (by decide)) hz0 hT
      · exact hdisj_c 5 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 5 (by decide)) hz1 hT
      · exact hdisj_c 5 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 5 (by decide)) hz2 hT
      · exact hdisj_c 5 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 5 (by decide)) hz3 hT
      · exact hdisj_c 5 5 hT
      · exact Finset.disjoint_left.mp (hdisj_T 4 5 (by decide)) hz4 hT))
  obtain ⟨r6, hr6, hr6s⟩ := h5
  have h6 := chain_edgeGadget G r6 hr6 hr6s (hg 6)
    (by simp [hne 7 0 (by decide), hne 7 1 (by decide), hne 7 2 (by decide), hne 7 3 (by decide),
      hne 7 4 (by decide), hne 7 5 (by decide), hne 7 6 (by decide),
      hdisj_c 0 7, hdisj_c 1 7, hdisj_c 2 7, hdisj_c 3 7, hdisj_c 4 7, hdisj_c 5 7])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3) | rfl) | hz4) | rfl) | hz5
      · exact hdisj_c 6 0 hT
      · exact hdisj_c 6 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 6 (by decide)) hz0 hT
      · exact hdisj_c 6 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 6 (by decide)) hz1 hT
      · exact hdisj_c 6 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 6 (by decide)) hz2 hT
      · exact hdisj_c 6 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 6 (by decide)) hz3 hT
      · exact hdisj_c 6 5 hT
      · exact Finset.disjoint_left.mp (hdisj_T 4 6 (by decide)) hz4 hT
      · exact hdisj_c 6 6 hT
      · exact Finset.disjoint_left.mp (hdisj_T 5 6 (by decide)) hz5 hT))
  obtain ⟨r7, hr7, hr7s⟩ := h6
  refine ⟨r7, hr7, ?_⟩
  rw [hr7s]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with (((((((((((((rfl | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl ⟨6, rfl⟩
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl ⟨7, rfl⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨i, rfl⟩ | h)
    · fin_cases i <;> simp
    · simp only [or_assoc] at h ⊢
      tauto

theorem splice_eight_cycle_to_path {c : Fin 8 → V}
    (hc : Function.Injective c)
    (T : Fin 8 → Finset V)
    (hg : ∀ i : Fin 8, EdgeGadget G (c i) (c (i + 1)) (T i))
    (hdisj_c : ∀ i : Fin 8, ∀ j : Fin 8, c j ∉ T i)
    (hdisj_T : ∀ i j : Fin 8, i ≠ j → Disjoint (T i) (T j)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧
      r.support.toFinset = Finset.univ.image c ∪ Finset.univ.biUnion T := by
  have hg7 : ∀ i : Fin 7, EdgeGadget G (c i.castSucc) (c i.succ) (T i.castSucc) := fun i => by
    have : i.castSucc + 1 = i.succ := by fin_cases i <;> decide
    simpa [this] using hg i.castSucc
  obtain ⟨r, hr, hrs⟩ := splice_seven_edge_gadgets G hc (fun i => T i.castSucc) hg7
    (fun i j => hdisj_c i.castSucc j)
    (fun i j hij => hdisj_T i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
  have hS : r.support.toFinset ∪ T 7 = Finset.univ.image c ∪ Finset.univ.biUnion T := by
    rw [hrs]; ext z
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((hc' | ht) | h7)
      · exact Or.inl hc'
      · rcases ht with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inr ⟨0, h⟩
        · exact Or.inr ⟨1, h⟩
        · exact Or.inr ⟨2, h⟩
        · exact Or.inr ⟨3, h⟩
        · exact Or.inr ⟨4, h⟩
        · exact Or.inr ⟨5, h⟩
        · exact Or.inr ⟨6, h⟩
      · exact Or.inr ⟨7, h7⟩
    · rintro (hc' | ⟨i, hi⟩)
      · exact Or.inl (Or.inl hc')
      · fin_cases i <;> tauto
  by_cases hT7 : T 7 = ∅
  · refine ⟨c 0, c 7, r, hr, ?_⟩
    rw [← hS, hT7, Finset.union_empty]
  ·
    have hg7_eq : EdgeGadget G (c 7) (c 0) (T 7) := by
      have h7eq : (7 : Fin 8) + 1 = 0 := by decide
      simpa [h7eq] using hg 7
    obtain ⟨g7, hg7p, hg7s⟩ := hg7_eq
    have hc70 : c 7 ≠ c 0 := fun h => absurd (hc h) (by decide)
    have hpeel : ∀ {a b : V} (g : G.Walk a b), a ≠ b → a ∉ T 7 → b ∉ T 7 → g.IsPath → g.support.toFinset = {a, b} ∪ T 7 →
        (∃ u w : V, ∃ q : G.Walk u w, q.IsPath ∧ G.Adj a u ∧ q.support.toFinset = T 7) ∨ T 7 = ∅ := by
      intro a b g hab ha_not hb_not hgp hgs
      cases g with
      | nil => exact absurd rfl hab
      | @cons _ u _ hau rest =>
        cases hrev : rest.reverse with
        | nil =>
          right
          have hrest_nil : rest = SimpleGraph.Walk.nil := by
            have := congrArg SimpleGraph.Walk.reverse hrev; simpa using this
          subst hrest_nil
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz
          have : z ∈ ({a, b} : Finset V) := by
            have h1 : z ∈ (SimpleGraph.Walk.cons hau SimpleGraph.Walk.nil).support.toFinset := by
              rw [hgs]; exact Finset.mem_union_right _ hz
            simpa using h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ha_not hz
          · exact hb_not hz
        | @cons _ w _ hbw q_rev =>
          left
          let q := q_rev.reverse
          have hq_nodup : q.support.Nodup := by
            have hnod : (SimpleGraph.Walk.cons hbw q_rev).support.Nodup := by
              rw [← hrev, SimpleGraph.Walk.support_reverse]
              have := hgp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
              exact List.nodup_reverse.mpr this.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
            rw [SimpleGraph.Walk.support_reverse]
            exact List.nodup_reverse.mpr hnod.2
          refine ⟨u, w, q, (SimpleGraph.Walk.isPath_def _).mpr hq_nodup, hau, ?_⟩
          have hmem_rest : ∀ t, t ∈ rest.support ↔ t = b ∨ t ∈ q.support := by
            intro t
            have h1 : t ∈ rest.support ↔ t ∈ rest.reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            rw [h1, hrev, SimpleGraph.Walk.support_cons, List.mem_cons,
                SimpleGraph.Walk.support_reverse, List.mem_reverse]
          have hnod_all : (SimpleGraph.Walk.cons hau rest).support.Nodup := hgp.support_nodup
          have ha_not_q : a ∉ q.support := by
            intro hz; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod_all
            exact hnod_all.1 ((hmem_rest a).mpr (Or.inr hz))
          have hb_not_q : b ∉ q.support := by
            have hnod : (SimpleGraph.Walk.cons hbw q_rev).support.Nodup := by
              rw [← hrev, SimpleGraph.Walk.support_reverse]
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod_all
              exact List.nodup_reverse.mpr hnod_all.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
            intro hz; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
            exact hnod.1 hz
          ext z; rw [List.mem_toFinset]
          constructor
          · intro hz
            have h : z ∈ (SimpleGraph.Walk.cons hau rest).support.toFinset := by
              rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr ((hmem_rest z).mpr (Or.inr hz))
            rw [hgs] at h
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with (rfl | rfl) | hT
            · exact absurd hz ha_not_q
            · exact absurd hz hb_not_q
            · exact hT
          · intro hz
            have h : z ∈ (SimpleGraph.Walk.cons hau rest).support.toFinset := by
              rw [hgs]; exact Finset.mem_union_right _ hz
            rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons, hmem_rest] at h
            rcases h with rfl | rfl | hq'
            · exact absurd hz ha_not
            · exact absurd hz hb_not
            · exact hq'
    rcases hpeel g7 hc70 (hdisj_c 7 7) (hdisj_c 7 0) hg7p hg7s with ⟨u, w, q, hq_path, h7u, hq_eq⟩ | hempty
    · have hdisj_rq : Disjoint r.support.toFinset q.support.toFinset := by
        rw [hrs, hq_eq, Finset.disjoint_left]
        intro z hz hz7
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨j, rfl⟩ | ht
        · exact hdisj_c 7 j hz7
        · rcases ht with ((((((h | h) | h) | h) | h) | h) | h)
          · exact Finset.disjoint_left.mp (hdisj_T 0 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 1 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 2 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 3 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 4 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 5 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 6 7 (by decide)) h hz7
      obtain ⟨rf, hrf, hrfs⟩ := path_append_edge G r hr q hq_path hdisj_rq h7u
      refine ⟨c 0, w, rf, hrf, ?_⟩
      rw [hrfs, hq_eq, hS]
    · exact absurd hempty hT7

end ForestCoverBipartiteF5B8

theorem exists_inj_of_hall_le_four {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (_hk : k ≤ 4) (E : Fin k → Finset α)
      (_h2 : ∀ i : Fin k, 2 ≤ (E i).card)
      (_h3 : ∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l → 3 ≤ (E i ∪ E j ∪ E l).card)
      (_h4 : ∀ i j l m : Fin k, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
        4 ≤ (E i ∪ E j ∪ E l ∪ E m).card),
      ∃ f : Fin k → α, Function.Injective f ∧ ∀ i : Fin k, f i ∈ E i
  | 0, _, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | 1, _, E, h2, _, _ => by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by have := h2 0; omega : 0 < (E 0).card)
    refine ⟨fun _ => x0, fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
    fin_cases i; exact hx0
  | 2, _, E, h2, _, _ => by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by have := h2 0; omega : 0 < (E 0).card)
    have h1 : 0 < ((E 1).erase x0).card := by
      have := h2 1
      have hle : (E 1).card - 1 ≤ ((E 1).erase x0).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp h1
    refine ⟨![x0, x1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Finset.ne_of_mem_erase hx1, (Finset.ne_of_mem_erase hx1).symm]
    · intro i; fin_cases i
      · exact hx0
      · exact Finset.mem_of_mem_erase hx1
  | 3, _, E, h2, h3, _ => by
    have hhall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion E).card := by
      intro s
      have hsc : s.card ≤ 3 := by simpa using Finset.card_le_univ s
      by_cases h0 : s.card = 0
      · rw [h0]; exact Nat.zero_le _
      · by_cases h1 : s.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          simp only [Finset.card_singleton, Finset.singleton_biUnion]
          exact le_trans (by decide : 1 ≤ 2) (h2 i)
        · by_cases h2' : s.card = 2
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2'
            have hle : (E i).card ≤ (({i, j} : Finset (Fin 3)).biUnion E).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp))
            rw [Finset.card_pair hij]
            exact le_trans (h2 i) hle
          · have h3' : s.card = 3 := by omega
            have hs : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h3')
            rw [hs]
            have hsub : E 0 ∪ E 1 ∪ E 2 ⊆ Finset.univ.biUnion E := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (h | h) | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            exact le_trans (h3 0 1 2 (by decide) (by decide) (by decide)) (Finset.card_le_card hsub)
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hhall
  | 4, _, E, h2, h3, h4 => by
    have hhall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion E).card := by
      intro s
      have hsc : s.card ≤ 4 := by simpa using Finset.card_le_univ s
      by_cases h0 : s.card = 0
      · rw [h0]; exact Nat.zero_le _
      · by_cases h1 : s.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          simp only [Finset.card_singleton, Finset.singleton_biUnion]
          exact le_trans (by decide : 1 ≤ 2) (h2 i)
        · by_cases h2' : s.card = 2
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2'
            have hle : (E i).card ≤ (({i, j} : Finset (Fin 4)).biUnion E).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp))
            rw [Finset.card_pair hij]
            exact le_trans (h2 i) hle
          · by_cases h3' : s.card = 3
            ·
              obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
                (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, h3'] :
                  (Finset.univ \ s).card = 1)
              have hms : m ∉ s := (Finset.mem_sdiff.mp (hm ▸ Finset.mem_singleton_self m)).2
              have hmem : ∀ x : Fin 4, x ≠ m → x ∈ s := fun x hx => by
                by_contra hxs
                have : x ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxs⟩
                rw [hm, Finset.mem_singleton] at this; exact hx this
              rw [h3']
              fin_cases m
              · refine le_trans (h3 1 2 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 2 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 1 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 1 2 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
            · have h4' : s.card = 4 := by omega
              have hs : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h4')
              rw [hs]
              have hsub : E 0 ∪ E 1 ∪ E 2 ∪ E 3 ⊆ Finset.univ.biUnion E := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
                rcases hx with ((h | h) | h) | h
                · exact ⟨0, h⟩
                · exact ⟨1, h⟩
                · exact ⟨2, h⟩
                · exact ⟨3, h⟩
              exact le_trans (h4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (Finset.card_le_card hsub)
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hhall
  | _ + 5, hk, _, _, _, _ => by omega

section GoodCycleEdges

def EvenIdx : Finset (Fin 8) := {0, 2, 4, 6}
def OddIdx : Finset (Fin 8) := {1, 3, 5, 7}

def GoodEdge (U W : Finset (Fin 8)) (i : Fin 8) : Prop :=
  (i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)

instance (U W : Finset (Fin 8)) (i : Fin 8) : Decidable (GoodEdge U W i) := by
  unfold GoodEdge; infer_instance

def Q3Valid (U : Finset (Fin 8)) : Prop :=
  2 ≤ (U ∩ EvenIdx).card ∧ 2 ≤ (U ∩ OddIdx).card ∧ 5 ≤ U.card

lemma q3Valid_card_split {U : Finset (Fin 8)} :
    (U ∩ EvenIdx).card + (U ∩ OddIdx).card = U.card := by
  have hd : Disjoint (U ∩ EvenIdx) (U ∩ OddIdx) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := (Finset.mem_inter.mp hx1).2
    have h2 := (Finset.mem_inter.mp hx2).2
    fin_cases x <;> simp [EvenIdx, OddIdx] at h1 h2
  have hu : (U ∩ EvenIdx) ∪ (U ∩ OddIdx) = U := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; fin_cases x <;> simp [EvenIdx, OddIdx] <;> exact h
  rw [← Finset.card_union_of_disjoint hd, hu]

lemma q3Valid_misses_two_same_parity {U : Finset (Fin 8)} (hU : Q3Valid U) (hcard : U.card ≤ 5) :
    ∃ x y : Fin 8, x ≠ y ∧ x.val % 2 = y.val % 2 ∧ x ∉ U ∧ y ∉ U := by
  have hsp := q3Valid_card_split (U := U)
  have hE := hU.1; have hO := hU.2.1
  by_cases hE2 : (U ∩ EvenIdx).card = 2
  · have hdiff : (EvenIdx \ U).card = 2 := by
      have hsub : U ∩ EvenIdx ⊆ EvenIdx := Finset.inter_subset_right
      have : (EvenIdx \ U) = EvenIdx \ (U ∩ EvenIdx) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset hsub, hE2]
      decide
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hdiff
    have hx : x ∈ EvenIdx \ U := hEq ▸ by simp
    have hy : y ∈ EvenIdx \ U := hEq ▸ by simp
    have hxE : x ∈ EvenIdx := (Finset.mem_sdiff.mp hx).1
    have hyE : y ∈ EvenIdx := (Finset.mem_sdiff.mp hy).1
    refine ⟨x, y, hxy, ?_, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
    fin_cases x <;> fin_cases y <;> simp [EvenIdx] at hxE hyE ⊢
  · have hO2 : (U ∩ OddIdx).card = 2 := by omega
    have hdiff : (OddIdx \ U).card = 2 := by
      have : (OddIdx \ U) = OddIdx \ (U ∩ OddIdx) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, hO2]
      decide
    obtain ⟨x, y, hxy, hEq⟩ := Finset.card_eq_two.mp hdiff
    have hx : x ∈ OddIdx \ U := hEq ▸ by simp
    have hy : y ∈ OddIdx \ U := hEq ▸ by simp
    have hxO : x ∈ OddIdx := (Finset.mem_sdiff.mp hx).1
    have hyO : y ∈ OddIdx := (Finset.mem_sdiff.mp hy).1
    refine ⟨x, y, hxy, ?_, (Finset.mem_sdiff.mp hx).2, (Finset.mem_sdiff.mp hy).2⟩
    fin_cases x <;> fin_cases y <;> simp [OddIdx] at hxO hyO ⊢

theorem q3_good_edges_ge_two {U W : Finset (Fin 8)} (hU : Q3Valid U) (hW : Q3Valid W) :
    2 ≤ (Finset.univ.filter (GoodEdge U W)).card := by

  have count_dir : ∀ (P Q : Finset (Fin 8)),
      (P ⊆ EvenIdx ∧ Q ⊆ OddIdx) ∨ (P ⊆ OddIdx ∧ Q ⊆ EvenIdx) →
      3 ≤ P.card → 2 ≤ Q.card →
      2 ≤ (Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q))).card := by
    intro P Q hPQ hP hQ

    let SQ := Finset.univ.filter (fun i : Fin 8 => i ∈ Q ∨ i + 1 ∈ Q)
    have hSQ_card : 2 * Q.card ≤ SQ.card := by
      let f : Fin 8 → Finset (Fin 8) := fun q => {q, q - 1}
      have hf_sub : ∀ q ∈ Q, f q ⊆ SQ := by
        intro q hq i hi
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact Or.inl hq
        · exact Or.inr (by simpa using hq)
      have hf_card : ∀ q ∈ Q, (f q).card = 2 := fun q _ =>
        Finset.card_pair (by intro h; fin_cases q <;> simp at h)
      have hf_disj : (Q : Set (Fin 8)).PairwiseDisjoint f := by
        intro q1 hq1 q2 hq2 hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
        rcases hPQ with ⟨_, hQsub⟩ | ⟨_, hQsub⟩
        · have ho1 := hQsub hq1; have ho2 := hQsub hq2
          rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
          · exact hne (hi1.symm.trans hi2)
          · have h : q1 = q2 - 1 := hi1.symm.trans hi2
            fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [OddIdx] at ho1 ho2)
          · have h : q1 - 1 = q2 := hi1.symm.trans hi2
            fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [OddIdx] at ho1 ho2)
          · exact hne (by have h := hi1.symm.trans hi2; have := congrArg (· + 1) h; simpa using this)
        · have he1 := hQsub hq1; have he2 := hQsub hq2
          rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
          · exact hne (hi1.symm.trans hi2)
          · have h : q1 = q2 - 1 := hi1.symm.trans hi2
            fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [EvenIdx] at he1 he2)
          · have h : q1 - 1 = q2 := hi1.symm.trans hi2
            fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [EvenIdx] at he1 he2)
          · exact hne (by have h := hi1.symm.trans hi2; have := congrArg (· + 1) h; simpa using this)
      have hsub : Q.biUnion f ⊆ SQ := Finset.biUnion_subset.mpr hf_sub
      have hsum : (Q.biUnion f).card = ∑ q ∈ Q, (f q).card := Finset.card_biUnion hf_disj
      calc 2 * Q.card = ∑ _q ∈ Q, 2 := by simp [mul_comm]
        _ = ∑ q ∈ Q, (f q).card := Finset.sum_congr rfl (fun q hq => (hf_card q hq).symm)
        _ = (Q.biUnion f).card := hsum.symm
        _ ≤ SQ.card := Finset.card_le_card hsub

    let other : Finset (Fin 8) := if P ⊆ EvenIdx then EvenIdx else OddIdx
    have hother_eq1 : P ⊆ EvenIdx → other = EvenIdx := fun h => if_pos h
    have hother_eq2 : ¬ P ⊆ EvenIdx → other = OddIdx := fun h => if_neg h
    have hPQ_not : P ⊆ OddIdx → Q ⊆ EvenIdx → ¬ P ⊆ EvenIdx := fun hPo _ hPe => by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have h1 := hPo hp; have h2 := hPe hp
      fin_cases p <;> simp [EvenIdx, OddIdx] at h1 h2
    have hM_card : (other \ P).card ≤ 1 := by
      have hPs : P ⊆ other := by
        rcases hPQ with ⟨h, _⟩ | ⟨hPo, hQe⟩
        · rwa [hother_eq1 h]
        · rwa [hother_eq2 (hPQ_not hPo hQe)]
      have hOc : other.card = 4 := by
        rcases hPQ with ⟨h, _⟩ | ⟨hPo, hQe⟩
        · rw [hother_eq1 h]; decide
        · rw [hother_eq2 (hPQ_not hPo hQe)]; decide
      have : (other \ P).card = other.card - P.card := Finset.card_sdiff_of_subset hPs
      omega
    let bad := (other \ P).biUnion (fun m => ({m, m - 1} : Finset (Fin 8)))
    have hbad_card : bad.card ≤ 2 := by
      calc bad.card ≤ ∑ m ∈ other \ P, ({m, m - 1} : Finset (Fin 8)).card := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ other \ P, 2 := Finset.sum_le_sum (fun m _ => Finset.card_le_two)
        _ = 2 * (other \ P).card := by simp [mul_comm]
        _ ≤ 2 := by omega
    have hsub_good : SQ \ bad ⊆ Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q)) := by
      intro i hi
      have ⟨hiSQ, hinbad⟩ := Finset.mem_sdiff.mp hi
      have hQor : i ∈ Q ∨ i + 1 ∈ Q := (Finset.mem_filter.mp hiSQ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hQor with hiQ | hi1Q
      · right
        have hi1O : i + 1 ∈ other := by
          rcases hPQ with ⟨hPe, hQs⟩ | ⟨hPo, hQs⟩
          · rw [hother_eq1 hPe]; have h := hQs hiQ; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
          · rw [hother_eq2 (hPQ_not hPo hQs)]; have h := hQs hiQ; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
        have hi1P : i + 1 ∈ P := by
          by_contra hnot
          apply hinbad
          exact Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_sdiff.mpr ⟨hi1O, hnot⟩, by simp⟩
        exact ⟨hi1P, hiQ⟩
      · left
        have hiO : i ∈ other := by
          rcases hPQ with ⟨hPe, hQs⟩ | ⟨hPo, hQs⟩
          · rw [hother_eq1 hPe]; have h := hQs hi1Q; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
          · rw [hother_eq2 (hPQ_not hPo hQs)]; have h := hQs hi1Q; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
        have hiP : i ∈ P := by
          by_contra hnot
          apply hinbad
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiO, hnot⟩, by simp⟩
        exact ⟨hiP, hi1Q⟩
    have hsdiff : SQ.card - bad.card ≤ (SQ \ bad).card := Finset.le_card_sdiff bad SQ
    have hfin := Finset.card_le_card hsub_good
    omega
  have hspU := q3Valid_card_split (U := U)
  have hspW := q3Valid_card_split (U := W)
  by_cases hUE3 : 3 ≤ (U ∩ EvenIdx).card
  · refine le_trans (count_dir (U ∩ EvenIdx) (W ∩ OddIdx)
      (Or.inl ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) hUE3 hW.2.1) ?_
    refine Finset.card_le_card (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge] at hi ⊢
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
    · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
  · have hUO3 : 3 ≤ (U ∩ OddIdx).card := by have := hU.2.2; omega
    refine le_trans (count_dir (U ∩ OddIdx) (W ∩ EvenIdx)
      (Or.inr ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) hUO3 hW.1) ?_
    refine Finset.card_le_card (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge] at hi ⊢
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
    · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩

end GoodCycleEdges

section Q3Hall

private def q3PairPred (a' b1 b2 c1 c2 i : Fin 8) : Bool :=
  ((i == b1 || i == b2) && i + 1 != a') || ((i + 1 == b1 || i + 1 == b2) && i != a') ||
  ((i == c1 || i == c2) && i + 1 != 0) || ((i + 1 == c1 || i + 1 == c2) && i != 0)

private def q3PairCount (a' b1 b2 c1 c2 : Fin 8) : ℕ :=
  (if q3PairPred a' b1 b2 c1 c2 0 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 1 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 2 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 3 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 4 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 5 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 6 then 1 else 0) +
  (if q3PairPred a' b1 b2 c1 c2 7 then 1 else 0)

private lemma q3_core_144_bool (a' b1 b2 c1 c2 : Fin 8)
    (ha' : a' ∈ ([0, 2, 4, 6] : List (Fin 8)))
    (hp : (b1, b2) ∈ ([(1, 3), (1, 5), (1, 7), (3, 5), (3, 7), (5, 7)] : List (Fin 8 × Fin 8)))
    (hq : (c1, c2) ∈ ([(1, 3), (1, 5), (1, 7), (3, 5), (3, 7), (5, 7)] : List (Fin 8 × Fin 8)))
    (hcnt : q3PairCount a' b1 b2 c1 c2 ≤ 3) :
    a' = 0 ∧ b1 = c1 ∧ b2 = c2 := by
  have ha'cases : a' = 0 ∨ a' = 2 ∨ a' = 4 ∨ a' = 6 := by simpa using ha'
  have hpcases : (b1 = 1 ∧ b2 = 3) ∨ (b1 = 1 ∧ b2 = 5) ∨ (b1 = 1 ∧ b2 = 7) ∨
      (b1 = 3 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 7) ∨ (b1 = 5 ∧ b2 = 7) := by simpa using hp
  have hqcases : (c1 = 1 ∧ c2 = 3) ∨ (c1 = 1 ∧ c2 = 5) ∨ (c1 = 1 ∧ c2 = 7) ∨
      (c1 = 3 ∧ c2 = 5) ∨ (c1 = 3 ∧ c2 = 7) ∨ (c1 = 5 ∧ c2 = 7) := by simpa using hq
  rcases ha'cases with rfl | rfl | rfl | rfl <;>
    rcases hpcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hqcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    first | (exact ⟨rfl, rfl, rfl⟩) | (exfalso; revert hcnt; decide)

private lemma q3_shift_ev (a x : Fin 8) (ha : a ∈ EvenIdx) (hx : x ∈ EvenIdx) :
    x - a ∈ EvenIdx := by
  revert a x ha hx; decide

private lemma q3_shift_od (a x : Fin 8) (ha : a ∈ EvenIdx) (hx : x ∈ OddIdx) :
    x - a ∈ OddIdx := by
  revert a x ha hx; decide

private lemma q3_odd_next (x : Fin 8) (hx : x ∈ OddIdx) : x + 1 ∈ EvenIdx := by
  revert x hx; decide

private lemma q3_odd_prev (x : Fin 8) (hx : x ∈ OddIdx) : x - 1 ∈ EvenIdx := by
  revert x hx; decide

private lemma q3_even_next (x : Fin 8) (hx : x ∈ EvenIdx) : x + 1 ∈ OddIdx := by
  revert x hx; decide

private lemma q3_even_prev (x : Fin 8) (hx : x ∈ EvenIdx) : x - 1 ∈ OddIdx := by
  revert x hx; decide

private lemma q3_card4_odd (x y : Fin 8) (hne : x ≠ y) (hx : x ∈ OddIdx) (hy : y ∈ OddIdx) :
    ({x, x - 1, y, y - 1} : Finset (Fin 8)).card = 4 := by
  revert x y hne hx hy; decide

private lemma q3_card4_even (x y : Fin 8) (hne : x ≠ y) (hx : x ∈ EvenIdx) (hy : y ∈ EvenIdx) :
    ({x, x - 1, y, y - 1} : Finset (Fin 8)).card = 4 := by
  revert x y hne hx hy; decide

private lemma q3_ge4_of_full_even (U W : Finset (Fin 8))
    (hUE4 : (U ∩ EvenIdx).card = 4) (hWO2 : 2 ≤ (W ∩ OddIdx).card) :
    4 ≤ (Finset.univ.filter (GoodEdge U W)).card := by
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ OddIdx).card)
  have hUEeq : U ∩ EvenIdx = EvenIdx := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hUE4]; decide)
  have hs4 : ({q1, q1 - 1, q2, q2 - 1} : Finset (Fin 8)) ⊆ Finset.univ.filter (GoodEdge U W) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge]
    have hq1o := (Finset.mem_inter.mp hq1).2; have hq2o := (Finset.mem_inter.mp hq2).2
    have hq1W := (Finset.mem_inter.mp hq1).1; have hq2W := (Finset.mem_inter.mp hq2).1
    have hUmem : ∀ x ∈ EvenIdx, x ∈ U := fun x hx => (Finset.mem_inter.mp (hUEeq.symm ▸ hx)).1
    rcases hi with hi | hi | hi | hi
    · rw [hi]; exact Or.inr ⟨hUmem (q1 + 1) (q3_odd_next q1 hq1o), hq1W⟩
    · rw [hi]; exact Or.inl ⟨hUmem (q1 - 1) (q3_odd_prev q1 hq1o), by rwa [sub_add_cancel]⟩
    · rw [hi]; exact Or.inr ⟨hUmem (q2 + 1) (q3_odd_next q2 hq2o), hq2W⟩
    · rw [hi]; exact Or.inl ⟨hUmem (q2 - 1) (q3_odd_prev q2 hq2o), by rwa [sub_add_cancel]⟩
  exact le_trans (le_of_eq (q3_card4_odd q1 q2 hq12 (Finset.mem_inter.mp hq1).2 (Finset.mem_inter.mp hq2).2).symm)
    (Finset.card_le_card hs4)

private lemma q3_ge4_of_full_odd (U W : Finset (Fin 8))
    (hUO4 : (U ∩ OddIdx).card = 4) (hWE2 : 2 ≤ (W ∩ EvenIdx).card) :
    4 ≤ (Finset.univ.filter (GoodEdge U W)).card := by
  obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < (W ∩ EvenIdx).card)
  have hUOeq : U ∩ OddIdx = OddIdx := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hUO4]; decide)
  have hs4 : ({q1, q1 - 1, q2, q2 - 1} : Finset (Fin 8)) ⊆ Finset.univ.filter (GoodEdge U W) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge]
    have hq1e := (Finset.mem_inter.mp hq1).2; have hq2e := (Finset.mem_inter.mp hq2).2
    have hq1W := (Finset.mem_inter.mp hq1).1; have hq2W := (Finset.mem_inter.mp hq2).1
    have hUmem : ∀ x ∈ OddIdx, x ∈ U := fun x hx => (Finset.mem_inter.mp (hUOeq.symm ▸ hx)).1
    rcases hi with hi | hi | hi | hi
    · rw [hi]; exact Or.inr ⟨hUmem (q1 + 1) (q3_even_next q1 hq1e), hq1W⟩
    · rw [hi]; exact Or.inl ⟨hUmem (q1 - 1) (q3_even_prev q1 hq1e), by rwa [sub_add_cancel]⟩
    · rw [hi]; exact Or.inr ⟨hUmem (q2 + 1) (q3_even_next q2 hq2e), hq2W⟩
    · rw [hi]; exact Or.inl ⟨hUmem (q2 - 1) (q3_even_prev q2 hq2e), by rwa [sub_add_cancel]⟩
  exact le_trans (le_of_eq (q3_card4_even q1 q2 hq12 (Finset.mem_inter.mp hq1).2 (Finset.mem_inter.mp hq2).2).symm)
    (Finset.card_le_card hs4)

private lemma q3_core_filter (a a' b1 b2 c1 c2 : Fin 8)
    (haE' : a ∈ EvenIdx) (ha'E' : a' ∈ EvenIdx)
    (hb1O : b1 ∈ OddIdx) (hb2O : b2 ∈ OddIdx) (hbne : b1 ≠ b2)
    (hc1O : c1 ∈ OddIdx) (hc2O : c2 ∈ OddIdx) (hcne : c1 ≠ c2)
    (hfc : (Finset.univ.filter (fun i : Fin 8 =>
      ((i = b1 ∨ i = b2) ∧ i + 1 ≠ a') ∨ ((i + 1 = b1 ∨ i + 1 = b2) ∧ i ≠ a') ∨
      ((i = c1 ∨ i = c2) ∧ i + 1 ≠ a) ∨ ((i + 1 = c1 ∨ i + 1 = c2) ∧ i ≠ a))).card ≤ 3) :
    a = a' ∧ ({b1, b2} : Finset (Fin 8)) = {c1, c2} := by
  have hsh_fc : (Finset.univ.filter (fun i : Fin 8 =>
      ((i = b1 - a ∨ i = b2 - a) ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1 - a ∨ i + 1 = b2 - a) ∧ i ≠ a' - a) ∨
      ((i = c1 - a ∨ i = c2 - a) ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1 - a ∨ i + 1 = c2 - a) ∧ i ≠ 0))).card ≤ 3 := by
    have hsub : (Finset.univ.filter (fun i : Fin 8 =>
      ((i = b1 - a ∨ i = b2 - a) ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1 - a ∨ i + 1 = b2 - a) ∧ i ≠ a' - a) ∨
      ((i = c1 - a ∨ i = c2 - a) ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1 - a ∨ i + 1 = c2 - a) ∧ i ≠ 0))) =
      (Finset.univ.filter (fun i : Fin 8 =>
        ((i = b1 ∨ i = b2) ∧ i + 1 ≠ a') ∨ ((i + 1 = b1 ∨ i + 1 = b2) ∧ i ≠ a') ∨
        ((i = c1 ∨ i = c2) ∧ i + 1 ≠ a) ∨ ((i + 1 = c1 ∨ i + 1 = c2) ∧ i ≠ a))).image (fun x => x - a) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      have h_eq : ∀ x y : Fin 8, (x - a = y - a) ↔ (x = y) := fun x y => sub_left_inj
      have h_eq0 : ∀ x : Fin 8, (x - a = 0) ↔ (x = a) := fun x => sub_eq_zero
      have h_add : ∀ x y : Fin 8, (x - a + 1 = y - a) ↔ (x + 1 = y) := fun x y => by
        constructor
        · intro h; have := congrArg (· + a) h; convert this using 1 <;> abel
        · intro h; rw [← h]; abel
      have h_add0 : ∀ x : Fin 8, (x - a + 1 = 0) ↔ (x + 1 = a) := fun x => by
        simpa [sub_self] using h_add x a
      constructor
      · intro hj
        refine ⟨j + a, ?_, by abel⟩
        have h1 : ∀ y : Fin 8, (j = y - a) ↔ (j + a = y) := fun y => eq_sub_iff_add_eq
        have h2 : ∀ y : Fin 8, (j + 1 = y - a) ↔ (j + a + 1 = y) := fun y => by
          rw [← h_add (j + a) y]; simp [add_sub_cancel_right]
        have h3 : (j + 1 = 0) ↔ (j + a + 1 = a) := by
          simpa [sub_self] using h2 a
        have h4 : (j = 0) ↔ (j + a = a) := by
          simpa [sub_self] using h1 a
        simp only [ne_eq, h1, h2, h3, h4] at hj
        exact hj
      · rintro ⟨i, hi, rfl⟩
        simp only [ne_eq, h_eq, h_add, h_add0, h_eq0]
        exact hi
    rw [hsub, Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
    exact hfc
  have hord : ∀ (x y : Fin 8), x ∈ OddIdx → y ∈ OddIdx → x ≠ y →
      ∃ x' y' : Fin 8, x' ∈ OddIdx ∧ y' ∈ OddIdx ∧ x' < y' ∧
        (∀ i, (i = x ∨ i = y) ↔ (i = x' ∨ i = y')) ∧
        ({x, y} : Finset (Fin 8)) = {x', y'} := fun x y hx hy hne => by
    by_cases hlt : x < y
    · exact ⟨x, y, hx, hy, hlt, fun _ => Iff.rfl, rfl⟩
    · exact ⟨y, x, hy, hx, lt_of_le_of_ne (not_lt.mp hlt) hne.symm, fun _ => or_comm, Finset.pair_comm x y⟩
  obtain ⟨b1', b2', hb1', hb2', hblt, hbiff, hbeq⟩ :=
    hord (b1 - a) (b2 - a) (q3_shift_od a b1 haE' hb1O) (q3_shift_od a b2 haE' hb2O)
      (fun h => hbne (sub_left_inj.mp h))
  obtain ⟨c1', c2', hc1', hc2', hclt, hciff, hceq⟩ :=
    hord (c1 - a) (c2 - a) (q3_shift_od a c1 haE' hc1O) (q3_shift_od a c2 haE' hc2O)
      (fun h => hcne (sub_left_inj.mp h))
  have haL : a' - a ∈ ([0, 2, 4, 6] : List (Fin 8)) := by
    have := q3_shift_ev a a' haE' ha'E'
    revert this; generalize a' - a = z; intro hz; fin_cases z <;> simp [EvenIdx] at hz ⊢
  have hpairL : ∀ x y : Fin 8, x ∈ OddIdx → y ∈ OddIdx → x < y →
      (x, y) ∈ ([(1, 3), (1, 5), (1, 7), (3, 5), (3, 7), (5, 7)] : List (Fin 8 × Fin 8)) := by
    intro x y hx hy hlt; revert x y hx hy hlt; decide
  have hcnt : q3PairCount (a' - a) b1' b2' c1' c2' ≤ 3 := by
    have hsum : (Finset.univ.filter (fun i : Fin 8 =>
        ((i = b1' ∨ i = b2') ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1' ∨ i + 1 = b2') ∧ i ≠ a' - a) ∨
        ((i = c1' ∨ i = c2') ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1' ∨ i + 1 = c2') ∧ i ≠ 0))).card =
        q3PairCount (a' - a) b1' b2' c1' c2' := by
      unfold q3PairCount
      rw [Finset.card_filter, Fin.sum_univ_eight]
      have hterm : ∀ i : Fin 8,
          (if (((i = b1' ∨ i = b2') ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1' ∨ i + 1 = b2') ∧ i ≠ a' - a) ∨
              ((i = c1' ∨ i = c2') ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1' ∨ i + 1 = c2') ∧ i ≠ 0)) then 1 else 0) =
          (if q3PairPred (a' - a) b1' b2' c1' c2' i then 1 else 0) := fun i => by
        have hiff : (((i = b1' ∨ i = b2') ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1' ∨ i + 1 = b2') ∧ i ≠ a' - a) ∨
            ((i = c1' ∨ i = c2') ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1' ∨ i + 1 = c2') ∧ i ≠ 0)) ↔
            q3PairPred (a' - a) b1' b2' c1' c2' i = true := by
          unfold q3PairPred
          simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
          simp only [or_assoc]
        by_cases h : q3PairPred (a' - a) b1' b2' c1' c2' i = true
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun hp => h (hiff.mp hp)), if_neg h]
      simp_rw [hterm]
    rw [← hsum]
    have hfeq : (Finset.univ.filter (fun i : Fin 8 =>
        ((i = b1' ∨ i = b2') ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1' ∨ i + 1 = b2') ∧ i ≠ a' - a) ∨
        ((i = c1' ∨ i = c2') ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1' ∨ i + 1 = c2') ∧ i ≠ 0))) =
      Finset.univ.filter (fun i : Fin 8 =>
        ((i = b1 - a ∨ i = b2 - a) ∧ i + 1 ≠ a' - a) ∨ ((i + 1 = b1 - a ∨ i + 1 = b2 - a) ∧ i ≠ a' - a) ∨
        ((i = c1 - a ∨ i = c2 - a) ∧ i + 1 ≠ 0) ∨ ((i + 1 = c1 - a ∨ i + 1 = c2 - a) ∧ i ≠ 0)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hbiff, hciff]
    rw [hfeq]; exact hsh_fc
  have hres := q3_core_144_bool (a' - a) b1' b2' c1' c2' haL
    (hpairL b1' b2' hb1' hb2' hblt) (hpairL c1' c2' hc1' hc2' hclt) hcnt
  refine ⟨(sub_eq_zero.mp hres.1).symm, ?_⟩
  have himg : ({b1, b2} : Finset (Fin 8)).image (fun x => x - a) =
      ({c1, c2} : Finset (Fin 8)).image (fun x => x - a) := by
    simp only [Finset.image_insert, Finset.image_singleton, hbeq, hceq, hres.2.1, hres.2.2]
  exact Finset.image_injective (fun _ _ h => sub_left_inj.mp h) himg

lemma q3_card_le_three_forces_five_and_eq {U W : Finset (Fin 8)}
    (hU : Q3Valid U) (hW : Q3Valid W)
    (hle : (Finset.univ.filter (GoodEdge U W)).card ≤ 3) :
    U.card = 5 ∧ W.card = 5 ∧ U = W := by

  have ge_four_of_three_three : ∀ (P Q : Finset (Fin 8)),
      (P ⊆ EvenIdx ∧ Q ⊆ OddIdx) ∨ (P ⊆ OddIdx ∧ Q ⊆ EvenIdx) →
      3 ≤ P.card → 3 ≤ Q.card →
      4 ≤ (Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q))).card := by
    intro P Q hPQ hP hQ
    let SQ := Finset.univ.filter (fun i : Fin 8 => i ∈ Q ∨ i + 1 ∈ Q)
    have hSQ_card : 2 * Q.card ≤ SQ.card := by
      let f : Fin 8 → Finset (Fin 8) := fun q => {q, q - 1}
      have hf_sub : ∀ q ∈ Q, f q ⊆ SQ := by
        intro q hq i hi
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi
        simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hi with rfl | rfl
        · exact Or.inl hq
        · exact Or.inr (by simpa using hq)
      have hf_card : ∀ q ∈ Q, (f q).card = 2 := fun q _ =>
        Finset.card_pair (by intro h; fin_cases q <;> simp at h)
      have hf_disj : (Q : Set (Fin 8)).PairwiseDisjoint f := by
        intro q1 hq1 q2 hq2 hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hi1 hi2
        rcases hPQ with ⟨_, hQsub⟩ | ⟨_, hQsub⟩
        · have ho1 := hQsub hq1; have ho2 := hQsub hq2
          rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
          · exact hne (hi1.symm.trans hi2)
          · have h : q1 = q2 - 1 := hi1.symm.trans hi2; fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [OddIdx] at ho1 ho2)
          · have h : q1 - 1 = q2 := hi1.symm.trans hi2; fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [OddIdx] at ho1 ho2)
          · exact hne (by have h := hi1.symm.trans hi2; have := congrArg (· + 1) h; simpa using this)
        · have he1 := hQsub hq1; have he2 := hQsub hq2
          rcases hi1 with hi1 | hi1 <;> rcases hi2 with hi2 | hi2
          · exact hne (hi1.symm.trans hi2)
          · have h : q1 = q2 - 1 := hi1.symm.trans hi2; fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [EvenIdx] at he1 he2)
          · have h : q1 - 1 = q2 := hi1.symm.trans hi2; fin_cases q1 <;> fin_cases q2 <;> first | contradiction | (simp [EvenIdx] at he1 he2)
          · exact hne (by have h := hi1.symm.trans hi2; have := congrArg (· + 1) h; simpa using this)
      calc 2 * Q.card = ∑ _q ∈ Q, 2 := by simp [mul_comm]
        _ = ∑ q ∈ Q, (f q).card := Finset.sum_congr rfl (fun q hq => (hf_card q hq).symm)
        _ = (Q.biUnion f).card := (Finset.card_biUnion hf_disj).symm
        _ ≤ SQ.card := Finset.card_le_card (Finset.biUnion_subset.mpr hf_sub)
    let other : Finset (Fin 8) := if P ⊆ EvenIdx then EvenIdx else OddIdx
    have hother_eq1 : P ⊆ EvenIdx → other = EvenIdx := fun h => by simp [other, h]
    have hother_eq2 : ¬ P ⊆ EvenIdx → other = OddIdx := fun h => by simp [other, h]
    have hPQ_not : P ⊆ OddIdx → Q ⊆ EvenIdx → ¬ P ⊆ EvenIdx := fun hPo _ hPe => by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      have h1 := hPo hp; have h2 := hPe hp
      fin_cases p <;> simp [EvenIdx, OddIdx] at h1 h2
    have hM_card : (other \ P).card ≤ 1 := by
      have hPs : P ⊆ other := by
        rcases hPQ with ⟨h, _⟩ | ⟨hPo, hQe⟩
        · rwa [hother_eq1 h]
        · rwa [hother_eq2 (hPQ_not hPo hQe)]
      have hOc : other.card = 4 := by
        rcases hPQ with ⟨h, _⟩ | ⟨hPo, hQe⟩
        · rw [hother_eq1 h]; decide
        · rw [hother_eq2 (hPQ_not hPo hQe)]; decide
      rw [Finset.card_sdiff_of_subset hPs]; omega
    let bad := (other \ P).biUnion (fun m => ({m, m - 1} : Finset (Fin 8)))
    have hbad_card : bad.card ≤ 2 := by
      calc bad.card ≤ ∑ m ∈ other \ P, ({m, m - 1} : Finset (Fin 8)).card := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ other \ P, 2 := Finset.sum_le_sum (fun m _ => Finset.card_le_two)
        _ = 2 * (other \ P).card := by simp [mul_comm]
        _ ≤ 2 := by omega
    have hsub_good : SQ \ bad ⊆ Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q)) := by
      intro i hi
      have ⟨hiSQ, hinbad⟩ := Finset.mem_sdiff.mp hi
      have hQor : i ∈ Q ∨ i + 1 ∈ Q := (Finset.mem_filter.mp hiSQ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hQor with hiQ | hi1Q
      · right
        have hi1O : i + 1 ∈ other := by
          rcases hPQ with ⟨hPe, hQs⟩ | ⟨hPo, hQs⟩
          · rw [hother_eq1 hPe]; have h := hQs hiQ; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
          · rw [hother_eq2 (hPQ_not hPo hQs)]; have h := hQs hiQ; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
        refine ⟨?_, hiQ⟩
        by_contra hnot
        exact hinbad (Finset.mem_biUnion.mpr ⟨i + 1, Finset.mem_sdiff.mpr ⟨hi1O, hnot⟩, by simp⟩)
      · left
        have hiO : i ∈ other := by
          rcases hPQ with ⟨hPe, hQs⟩ | ⟨hPo, hQs⟩
          · rw [hother_eq1 hPe]; have h := hQs hi1Q; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
          · rw [hother_eq2 (hPQ_not hPo hQs)]; have h := hQs hi1Q; fin_cases i <;> simp [OddIdx, EvenIdx] at h ⊢
        refine ⟨?_, hi1Q⟩
        by_contra hnot
        exact hinbad (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hiO, hnot⟩, by simp⟩)
    have hsdiff := Finset.le_card_sdiff bad SQ
    have hfin := Finset.card_le_card hsub_good
    omega
  have hspU := q3Valid_card_split (U := U)
  have hspW := q3Valid_card_split (U := W)
  have hsub_dir : ∀ (P Q : Finset (Fin 8)), P ⊆ U → Q ⊆ W →
      (Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q))).card ≤
      (Finset.univ.filter (GoodEdge U W)).card := by
    intro P Q hP hQ
    refine Finset.card_le_card (fun i hi => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge] at hi ⊢
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hP h1, hQ h2⟩
    · exact Or.inr ⟨hP h1, hQ h2⟩

  have hno_UE_WO : ¬ (3 ≤ (U ∩ EvenIdx).card ∧ 3 ≤ (W ∩ OddIdx).card) := fun ⟨h1, h2⟩ => by
    have := ge_four_of_three_three (U ∩ EvenIdx) (W ∩ OddIdx)
      (Or.inl ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) h1 h2
    have := hsub_dir (U ∩ EvenIdx) (W ∩ OddIdx) Finset.inter_subset_left Finset.inter_subset_left
    omega
  have hno_UO_WE : ¬ (3 ≤ (U ∩ OddIdx).card ∧ 3 ≤ (W ∩ EvenIdx).card) := fun ⟨h1, h2⟩ => by
    have := ge_four_of_three_three (U ∩ OddIdx) (W ∩ EvenIdx)
      (Or.inr ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩) h1 h2
    have := hsub_dir (U ∩ OddIdx) (W ∩ EvenIdx) Finset.inter_subset_left Finset.inter_subset_left
    omega

  have hcard_same_parity : ∀ (U W : Finset (Fin 8)) (E O : Finset (Fin 8)),
      ((E = EvenIdx ∧ O = OddIdx) ∨ (E = OddIdx ∧ O = EvenIdx)) →
      U ∩ E ⊆ E → W ∩ E ⊆ E →
      3 ≤ (U ∩ E).card → 3 ≤ (W ∩ E).card →
      (U ∩ O).card = 2 → (W ∩ O).card = 2 →
      (Finset.univ.filter (GoodEdge U W)).card ≤ 3 →
      U = W := by
    intro U W E O hEO _ _ hUE hWE hUO hWO hle3

    have hE_not4 : ∀ (P Q : Finset (Fin 8)),
        (P ⊆ EvenIdx ∧ Q ⊆ OddIdx) ∨ (P ⊆ OddIdx ∧ Q ⊆ EvenIdx) →
        P.card = 4 → 2 ≤ Q.card →
        4 ≤ (Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q))).card := by
      intro P Q hPQ hP4 hQ2
      let SQ := Finset.univ.filter (fun i : Fin 8 => i ∈ Q ∨ i + 1 ∈ Q)
      have hsub : SQ ⊆ Finset.univ.filter (fun i : Fin 8 => (i ∈ P ∧ i + 1 ∈ Q) ∨ (i + 1 ∈ P ∧ i ∈ Q)) := by
        intro i hi
        simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hPQ with ⟨hPe, hQo⟩ | ⟨hPo, hQe⟩
        · have hPeq : P = EvenIdx := Finset.eq_of_subset_of_card_le hPe (by rw [hP4]; decide)
          rw [hPeq]
          rcases hi with h | h
          · right; have ho := hQo h; exact ⟨by fin_cases i <;> simp [OddIdx, EvenIdx] at ho ⊢, h⟩
          · left; have ho := hQo h; exact ⟨by fin_cases i <;> simp [OddIdx, EvenIdx] at ho ⊢, h⟩
        · have hPeq : P = OddIdx := Finset.eq_of_subset_of_card_le hPo (by rw [hP4]; decide)
          rw [hPeq]
          rcases hi with h | h
          · right; have he := hQe h; exact ⟨by fin_cases i <;> simp [EvenIdx, OddIdx] at he ⊢, h⟩
          · left; have he := hQe h; exact ⟨by fin_cases i <;> simp [EvenIdx, OddIdx] at he ⊢, h⟩
      have hSQ_card : 4 ≤ SQ.card := by
        obtain ⟨q1, hq1, q2, hq2, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
        have hsub4 : ({q1, q1 - 1, q2, q2 - 1} : Finset (Fin 8)) ⊆ SQ := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hi with rfl | rfl | rfl | rfl
          · exact Or.inl hq1
          · exact Or.inr (by simpa using hq1)
          · exact Or.inl hq2
          · exact Or.inr (by simpa using hq2)
        have hc4 : ({q1, q1 - 1, q2, q2 - 1} : Finset (Fin 8)).card = 4 := by
          have hpar : ∀ x y : Fin 8, x ≠ y → (x ∈ EvenIdx ∧ y ∈ EvenIdx) ∨ (x ∈ OddIdx ∧ y ∈ OddIdx) →
              ({x, x - 1, y, y - 1} : Finset (Fin 8)).card = 4 := by decide
          refine hpar q1 q2 hq12 ?_
          rcases hPQ with ⟨_, hQo⟩ | ⟨_, hQe⟩
          · exact Or.inr ⟨hQo hq1, hQo hq2⟩
          · exact Or.inl ⟨hQe hq1, hQe hq2⟩
        exact le_trans (le_of_eq hc4.symm) (Finset.card_le_card hsub4)
      exact le_trans hSQ_card (Finset.card_le_card hsub)
    have hUE_le3 : (U ∩ E).card ≤ 3 := by
      by_contra h4
      have hUE4 : (U ∩ E).card = 4 := by
        have : (U ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        have : E.card = 4 := by rcases hEO with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        omega
      have := hE_not4 (U ∩ E) (W ∩ O) (by rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Finset.inter_subset_right])
        hUE4 (by omega)
      have hsd : (Finset.univ.filter (fun i : Fin 8 => (i ∈ U ∩ E ∧ i + 1 ∈ W ∩ O) ∨ (i + 1 ∈ U ∩ E ∧ i ∈ W ∩ O))).card ≤
          (Finset.univ.filter (GoodEdge U W)).card := Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge] at hi ⊢
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1⟩)
      omega
    have hWE_le3 : (W ∩ E).card ≤ 3 := by
      by_contra h4
      have hWE4 : (W ∩ E).card = 4 := by
        have : (W ∩ E).card ≤ E.card := Finset.card_le_card Finset.inter_subset_right
        have : E.card = 4 := by rcases hEO with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
        omega
      have := hE_not4 (W ∩ E) (U ∩ O) (by rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Finset.inter_subset_right])
        hWE4 (by omega)
      have hsd : (Finset.univ.filter (fun i : Fin 8 => (i ∈ W ∩ E ∧ i + 1 ∈ U ∩ O) ∨ (i + 1 ∈ W ∩ E ∧ i ∈ U ∩ O))).card ≤
          (Finset.univ.filter (GoodEdge U W)).card := Finset.card_le_card (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge] at hi ⊢
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h1).1⟩
        · exact Or.inl ⟨(Finset.mem_inter.mp h2).1, (Finset.mem_inter.mp h1).1⟩)
      omega

    have hUE3 : (U ∩ E).card = 3 := by omega
    have hWE3 : (W ∩ E).card = 3 := by omega

    have hEcard : E.card = 4 := by rcases hEO with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (by
      have : E \ U = E \ (U ∩ E) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, hEcard, hUE3] : (E \ U).card = 1)
    obtain ⟨a', ha'⟩ := Finset.card_eq_one.mp (by
      have : E \ W = E \ (W ∩ E) := by ext x; simp
      rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right, hEcard, hWE3] : (E \ W).card = 1)
    have haE : a ∈ E := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).1
    have hanU : a ∉ U := (Finset.mem_sdiff.mp (ha ▸ Finset.mem_singleton_self a)).2
    have ha'E : a' ∈ E := (Finset.mem_sdiff.mp (ha' ▸ Finset.mem_singleton_self a')).1
    have ha'nW : a' ∉ W := (Finset.mem_sdiff.mp (ha' ▸ Finset.mem_singleton_self a')).2
    have hmemU : ∀ x ∈ E, x ≠ a → x ∈ U := fun x hxE hxa => by
      by_contra h; have : x ∈ E \ U := Finset.mem_sdiff.mpr ⟨hxE, h⟩; rw [ha, Finset.mem_singleton] at this; exact hxa this
    have hmemW : ∀ x ∈ E, x ≠ a' → x ∈ W := fun x hxE hxa => by
      by_contra h; have : x ∈ E \ W := Finset.mem_sdiff.mpr ⟨hxE, h⟩; rw [ha', Finset.mem_singleton] at this; exact hxa this
    obtain ⟨b1, b2, hb12, hUO_eq⟩ := Finset.card_eq_two.mp hUO

    obtain ⟨c1, c2, hc12, hWO_eq⟩ := Finset.card_eq_two.mp hWO
    have hgood_of_b : ∀ x ∈ ({b1, b2} : Finset (Fin 8)), ∀ i : Fin 8,
        (i = x ∨ i + 1 = x) → (i ∈ E ∧ i ≠ a' ∧ i + 1 = x) ∨ (i + 1 ∈ E ∧ i + 1 ≠ a' ∧ i = x) →
        GoodEdge U W i := by
      intro x hx i _ hor
      have hxU : x ∈ U := (Finset.mem_inter.mp (hUO_eq ▸ hx)).1
      rcases hor with ⟨hiE, hia', hix⟩ | ⟨hi1E, hi1a', hix⟩
      · exact Or.inr ⟨hix.symm ▸ hxU, hmemW i hiE hia'⟩
      · exact Or.inl ⟨hix.symm ▸ hxU, hmemW (i + 1) hi1E hi1a'⟩
    have hgood_of_c : ∀ x ∈ ({c1, c2} : Finset (Fin 8)), ∀ i : Fin 8,
        (i = x ∨ i + 1 = x) → (i ∈ E ∧ i ≠ a ∧ i + 1 = x) ∨ (i + 1 ∈ E ∧ i + 1 ≠ a ∧ i = x) →
        GoodEdge U W i := by
      intro x hx i _ hor
      have hxW : x ∈ W := (Finset.mem_inter.mp (hWO_eq ▸ hx)).1
      rcases hor with ⟨hiE, hia, hix⟩ | ⟨hi1E, hi1a, hix⟩
      · exact Or.inl ⟨hmemU i hiE hia, hix.symm ▸ hxW⟩
      · exact Or.inr ⟨hmemU (i + 1) hi1E hi1a, hix.symm ▸ hxW⟩

    have hb1O : b1 ∈ O := (Finset.mem_inter.mp (by rw [hUO_eq]; simp)).2
    have hb2O : b2 ∈ O := (Finset.mem_inter.mp (by rw [hUO_eq]; simp)).2
    have hc1O : c1 ∈ O := (Finset.mem_inter.mp (by rw [hWO_eq]; simp)).2
    have hc2O : c2 ∈ O := (Finset.mem_inter.mp (by rw [hWO_eq]; simp)).2
    have hEq_parts : a = a' ∧ U ∩ O = W ∩ O := by
      rw [hUO_eq, hWO_eq]
      rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine q3_core_filter a a' b1 b2 c1 c2 haE ha'E hb1O hb2O hb12 hc1O hc2O hc12 ?_

        have hpar_n : ∀ x : Fin 8, x ∈ OddIdx → x + 1 ∈ EvenIdx := by decide
        have hpar_p : ∀ x : Fin 8, x ∈ OddIdx → x - 1 ∈ EvenIdx := by decide
        have hsub1 : ∀ {i x : Fin 8}, i + 1 = x → i = x - 1 := fun h => by rw [← h]; abel
        refine le_trans (Finset.card_le_card (fun i hi => ?_)) hle3
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
        · exact hgood_of_b b1 (by simp) i (Or.inl h1) (Or.inr ⟨h1 ▸ hpar_n b1 hb1O, h2, h1⟩)
        · exact hgood_of_b b2 (by simp) i (Or.inl h1) (Or.inr ⟨h1 ▸ hpar_n b2 hb2O, h2, h1⟩)
        · exact hgood_of_b b1 (by simp) i (Or.inr h1) (Or.inl ⟨hsub1 h1 ▸ hpar_p b1 hb1O, h2, h1⟩)
        · exact hgood_of_b b2 (by simp) i (Or.inr h1) (Or.inl ⟨hsub1 h1 ▸ hpar_p b2 hb2O, h2, h1⟩)
        · exact hgood_of_c c1 (by simp) i (Or.inl h1) (Or.inr ⟨h1 ▸ hpar_n c1 hc1O, h2, h1⟩)
        · exact hgood_of_c c2 (by simp) i (Or.inl h1) (Or.inr ⟨h1 ▸ hpar_n c2 hc2O, h2, h1⟩)
        · exact hgood_of_c c1 (by simp) i (Or.inr h1) (Or.inl ⟨hsub1 h1 ▸ hpar_p c1 hc1O, h2, h1⟩)
        · exact hgood_of_c c2 (by simp) i (Or.inr h1) (Or.inl ⟨hsub1 h1 ▸ hpar_p c2 hc2O, h2, h1⟩)
      ·
        let s1 := fun x : Fin 8 => x - 1
        have hs1_oe : ∀ x, x ∈ OddIdx → s1 x ∈ EvenIdx := fun x hx => by revert x hx; decide
        have hs1_eo : ∀ x, x ∈ EvenIdx → s1 x ∈ OddIdx := fun x hx => by revert x hx; decide
        have hs1_inj : Function.Injective s1 := fun _ _ h => sub_left_inj.mp h
        have hpar_n : ∀ x : Fin 8, x ∈ EvenIdx → x + 1 ∈ OddIdx := by decide
        have hpar_p : ∀ x : Fin 8, x ∈ EvenIdx → x - 1 ∈ OddIdx := by decide
        have hsub1 : ∀ {i x : Fin 8}, i + 1 = x → i = x - 1 := fun h => by rw [← h]; abel
        have hres := q3_core_filter (s1 a) (s1 a') (s1 b1) (s1 b2) (s1 c1) (s1 c2) (hs1_oe a haE) (hs1_oe a' ha'E)
          (hs1_eo b1 hb1O) (hs1_eo b2 hb2O) (fun h => hb12 (hs1_inj h))
          (hs1_eo c1 hc1O) (hs1_eo c2 hc2O) (fun h => hc12 (hs1_inj h)) ?_
        · refine ⟨hs1_inj hres.1, ?_⟩
          have himg : ({b1, b2} : Finset (Fin 8)).image s1 = ({c1, c2} : Finset (Fin 8)).image s1 := by
            simpa [Finset.image_insert, Finset.image_singleton] using hres.2
          exact Finset.image_injective hs1_inj himg
        ·
          have hsub : (Finset.univ.filter (fun i : Fin 8 =>
              ((i = s1 b1 ∨ i = s1 b2) ∧ i + 1 ≠ s1 a') ∨ ((i + 1 = s1 b1 ∨ i + 1 = s1 b2) ∧ i ≠ s1 a') ∨
              ((i = s1 c1 ∨ i = s1 c2) ∧ i + 1 ≠ s1 a) ∨ ((i + 1 = s1 c1 ∨ i + 1 = s1 c2) ∧ i ≠ s1 a))).image (· + 1) ⊆
              Finset.univ.filter (GoodEdge U W) := by
            intro j hj
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            obtain ⟨i, hi, rfl⟩ := hj
            have hne_s : ∀ {x y : Fin 8}, x ≠ s1 y → x + 1 ≠ y := fun h heq => h (by rw [← heq]; dsimp [s1]; abel)
            have h1_eq : ∀ {x : Fin 8}, i = s1 x → i + 1 = x := fun h => by rw [h]; dsimp [s1]; abel
            have h2_eq : ∀ {x : Fin 8}, i + 1 = s1 x → i + 1 + 1 = x := fun h => by rw [h]; dsimp [s1]; abel
            rcases hi with ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩ | ⟨h1 | h1, h2⟩
            · have hb := h1_eq h1
              exact hgood_of_b b1 (by simp) (i + 1) (Or.inl hb) (Or.inr ⟨hb ▸ hpar_n b1 hb1O, hne_s h2, hb⟩)
            · have hb := h1_eq h1
              exact hgood_of_b b2 (by simp) (i + 1) (Or.inl hb) (Or.inr ⟨hb ▸ hpar_n b2 hb2O, hne_s h2, hb⟩)
            · have hb := h2_eq h1
              exact hgood_of_b b1 (by simp) (i + 1) (Or.inr hb) (Or.inl ⟨hsub1 hb ▸ hpar_p b1 hb1O, hne_s h2, hb⟩)
            · have hb := h2_eq h1
              exact hgood_of_b b2 (by simp) (i + 1) (Or.inr hb) (Or.inl ⟨hsub1 hb ▸ hpar_p b2 hb2O, hne_s h2, hb⟩)
            · have hc := h1_eq h1
              exact hgood_of_c c1 (by simp) (i + 1) (Or.inl hc) (Or.inr ⟨hc ▸ hpar_n c1 hc1O, hne_s h2, hc⟩)
            · have hc := h1_eq h1
              exact hgood_of_c c2 (by simp) (i + 1) (Or.inl hc) (Or.inr ⟨hc ▸ hpar_n c2 hc2O, hne_s h2, hc⟩)
            · have hc := h2_eq h1
              exact hgood_of_c c1 (by simp) (i + 1) (Or.inr hc) (Or.inl ⟨hsub1 hc ▸ hpar_p c1 hc1O, hne_s h2, hc⟩)
            · have hc := h2_eq h1
              exact hgood_of_c c2 (by simp) (i + 1) (Or.inr hc) (Or.inl ⟨hsub1 hc ▸ hpar_p c2 hc2O, hne_s h2, hc⟩)
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)] at hcard
          exact le_trans hcard hle3

    ext x
    have hxEO : x ∈ E ∨ x ∈ O := by rcases hEO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (fin_cases x <;> simp [EvenIdx, OddIdx])
    rcases hxEO with hxE | hxO
    · constructor
      · intro hxU; exact hmemW x hxE (by rintro rfl; exact hanU (hEq_parts.1 ▸ hxU))
      · intro hxW; exact hmemU x hxE (by rintro rfl; exact ha'nW (hEq_parts.1 ▸ hxW))
    · have : x ∈ U ∩ O ↔ x ∈ W ∩ O := by rw [hEq_parts.2]
      simpa [hxO] using this

  by_cases hUE3 : 3 ≤ (U ∩ EvenIdx).card
  · have hWO2 : (W ∩ OddIdx).card = 2 := by have := hW.2.1; omega
    have hWE3 : 3 ≤ (W ∩ EvenIdx).card := by have := hW.2.2; omega
    have hUO2 : (U ∩ OddIdx).card = 2 := by have := hU.2.1; omega
    have hUW : U = W := hcard_same_parity U W EvenIdx OddIdx (Or.inl ⟨rfl, rfl⟩)
      Finset.inter_subset_right Finset.inter_subset_right hUE3 hWE3 hUO2 hWO2 hle
    have hUc : U.card = 5 := by
      have : (U ∩ EvenIdx).card ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
      have : (U ∩ EvenIdx).card ≤ 3 := by
        by_contra h4
        have := q3_ge4_of_full_even U W (by omega) (by omega)
        omega
      omega
    exact ⟨hUc, hUW ▸ hUc, hUW⟩
  · have hUO3 : 3 ≤ (U ∩ OddIdx).card := by have := hU.2.2; omega
    have hWE2 : (W ∩ EvenIdx).card = 2 := by have := hW.1; omega
    have hWO3 : 3 ≤ (W ∩ OddIdx).card := by have := hW.2.2; omega
    have hUE2 : (U ∩ EvenIdx).card = 2 := by have := hU.1; omega
    have hUW : U = W := hcard_same_parity U W OddIdx EvenIdx (Or.inr ⟨rfl, rfl⟩)
      Finset.inter_subset_right Finset.inter_subset_right hUO3 hWO3 hUE2 hWE2 hle
    have hUc : U.card = 5 := by
      have : (U ∩ OddIdx).card ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
      have : (U ∩ OddIdx).card ≤ 3 := by
        by_contra h4
        have := q3_ge4_of_full_odd U W (by omega) (by omega)
        omega
      omega
    exact ⟨hUc, hUW ▸ hUc, hUW⟩

private def q3CompOK (a b c : Fin 8) : Bool :=
  (decide (a ∈ EvenIdx ∧ b ∈ EvenIdx ∧ a < b ∧ c ∈ OddIdx)) ||
  (decide (a ∈ OddIdx ∧ b ∈ OddIdx ∧ a < b ∧ c ∈ EvenIdx))

private def q3GoodSelf (a b c i : Fin 8) : Bool :=
  (i != a && i != b && i != c) && (i + 1 != a && i + 1 != b && i + 1 != c)

private def q3SubE (a b c e1 e2 e3 : Fin 8) : Bool :=
  let ok (i : Fin 8) : Bool := !q3GoodSelf a b c i || i == e1 || i == e2 || i == e3
  ok 0 && ok 1 && ok 2 && ok 3 && ok 4 && ok 5 && ok 6 && ok 7

private def q3All48 : List (Fin 8 × Fin 8 × Fin 8) :=

  [(0,2,1),(0,2,3),(0,2,5),(0,2,7),(0,4,1),(0,4,3),(0,4,5),(0,4,7),
   (0,6,1),(0,6,3),(0,6,5),(0,6,7),(2,4,1),(2,4,3),(2,4,5),(2,4,7),
   (2,6,1),(2,6,3),(2,6,5),(2,6,7),(4,6,1),(4,6,3),(4,6,5),(4,6,7),

   (1,3,0),(1,3,2),(1,3,4),(1,3,6),(1,5,0),(1,5,2),(1,5,4),(1,5,6),
   (1,7,0),(1,7,2),(1,7,4),(1,7,6),(3,5,0),(3,5,2),(3,5,4),(3,5,6),
   (3,7,0),(3,7,2),(3,7,4),(3,7,6),(5,7,0),(5,7,2),(5,7,4),(5,7,6)]

private lemma q3_mem_all48 (U : Finset (Fin 8)) (hU : Q3Valid U) (h5 : U.card = 5) :
    ∃ a b c : Fin 8, (a, b, c) ∈ q3All48 ∧ ∀ x : Fin 8, x ∈ U ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
  have hcomp_card : (Finset.univ \ U).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin, h5]
  have hsp : (U ∩ EvenIdx).card + (U ∩ OddIdx).card = 5 := by
    rw [q3Valid_card_split, h5]
  have hpair_even : ∀ x y : Fin 8, x ∈ EvenIdx → y ∈ EvenIdx → x < y → ∀ z : Fin 8, z ∈ OddIdx →
      (x, y, z) ∈ q3All48 := by
    intro x y hx hy hlt z hz; revert x y z hx hy hlt hz; decide
  have hpair_odd : ∀ x y : Fin 8, x ∈ OddIdx → y ∈ OddIdx → x < y → ∀ z : Fin 8, z ∈ EvenIdx →
      (x, y, z) ∈ q3All48 := by
    intro x y hx hy hlt z hz; revert x y z hx hy hlt hz; decide
  have hCE_card : (EvenIdx \ U).card = 4 - (U ∩ EvenIdx).card := by
    have : EvenIdx \ U = EvenIdx \ (U ∩ EvenIdx) := by ext x; simp
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]; congr 1
  have hCO_card : (OddIdx \ U).card = 4 - (U ∩ OddIdx).card := by
    have : OddIdx \ U = OddIdx \ (U ∩ OddIdx) := by ext x; simp
    rw [this, Finset.card_sdiff_of_subset Finset.inter_subset_right]; congr 1
  have hUE_le4 : (U ∩ EvenIdx).card ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  have hUO_le4 : (U ∩ OddIdx).card ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by decide)
  by_cases hCE2 : (EvenIdx \ U).card = 2
  · have hCO1 : (OddIdx \ U).card = 1 := by omega
    obtain ⟨x, y, hxy, hEqE⟩ := Finset.card_eq_two.mp hCE2
    obtain ⟨z, hEqO⟩ := Finset.card_eq_one.mp hCO1
    have hxE : x ∈ EvenIdx := (Finset.mem_sdiff.mp (by rw [hEqE]; simp)).1
    have hyE : y ∈ EvenIdx := (Finset.mem_sdiff.mp (by rw [hEqE]; simp)).1
    have hzO : z ∈ OddIdx := (Finset.mem_sdiff.mp (by rw [hEqO]; simp)).1
    have hiff : ∀ w : Fin 8, w ∈ U ↔ (w ≠ x ∧ w ≠ y ∧ w ≠ z) := fun w => by
      have hpar : w ∈ EvenIdx ∨ w ∈ OddIdx := by revert w; decide
      constructor
      · intro hwU
        refine ⟨fun h => (Finset.mem_sdiff.mp (by rw [hEqE, h]; simp)).2 hwU,
                fun h => (Finset.mem_sdiff.mp (by rw [hEqE, h]; simp)).2 hwU,
                fun h => (Finset.mem_sdiff.mp (by rw [hEqO, h]; simp)).2 hwU⟩
      · rintro ⟨hx, hy, hz⟩
        by_contra hnU
        rcases hpar with hwE | hwO
        · have : w ∈ ({x, y} : Finset (Fin 8)) := hEqE ▸ Finset.mem_sdiff.mpr ⟨hwE, hnU⟩
          simp [hx, hy] at this
        · have : w ∈ ({z} : Finset (Fin 8)) := hEqO ▸ Finset.mem_sdiff.mpr ⟨hwO, hnU⟩
          simp [hz] at this
    by_cases hlt : x < y
    · exact ⟨x, y, z, hpair_even x y hxE hyE hlt z hzO, hiff⟩
    · refine ⟨y, x, z, hpair_even y x hyE hxE (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm) z hzO, fun w => ?_⟩
      rw [hiff w]; tauto
  · have hCO2 : (OddIdx \ U).card = 2 := by have := hU.1; have := hU.2.1; omega
    have hCE1 : (EvenIdx \ U).card = 1 := by omega
    obtain ⟨x, y, hxy, hEqO⟩ := Finset.card_eq_two.mp hCO2
    obtain ⟨z, hEqE⟩ := Finset.card_eq_one.mp hCE1
    have hxO : x ∈ OddIdx := (Finset.mem_sdiff.mp (by rw [hEqO]; simp)).1
    have hyO : y ∈ OddIdx := (Finset.mem_sdiff.mp (by rw [hEqO]; simp)).1
    have hzE : z ∈ EvenIdx := (Finset.mem_sdiff.mp (by rw [hEqE]; simp)).1
    have hiff : ∀ w : Fin 8, w ∈ U ↔ (w ≠ x ∧ w ≠ y ∧ w ≠ z) := fun w => by
      have hpar : w ∈ EvenIdx ∨ w ∈ OddIdx := by revert w; decide
      constructor
      · intro hwU
        refine ⟨fun h => (Finset.mem_sdiff.mp (by rw [hEqO, h]; simp)).2 hwU,
                fun h => (Finset.mem_sdiff.mp (by rw [hEqO, h]; simp)).2 hwU,
                fun h => (Finset.mem_sdiff.mp (by rw [hEqE, h]; simp)).2 hwU⟩
      · rintro ⟨hx, hy, hz⟩
        by_contra hnU
        rcases hpar with hwE | hwO
        · have : w ∈ ({z} : Finset (Fin 8)) := hEqE ▸ Finset.mem_sdiff.mpr ⟨hwE, hnU⟩
          simp [hz] at this
        · have : w ∈ ({x, y} : Finset (Fin 8)) := hEqO ▸ Finset.mem_sdiff.mpr ⟨hwO, hnU⟩
          simp [hx, hy] at this
    by_cases hlt : x < y
    · exact ⟨x, y, z, hpair_odd x y hxO hyO hlt z hzE, hiff⟩
    · refine ⟨y, x, z, hpair_odd y x hyO hxO (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm) z hzE, fun w => ?_⟩
      rw [hiff w]; tauto

private def q3MissWitness0 (e2 e3 : Fin 8) : Fin 8 :=
  match e2.val, e3.val with
  | 1, 2 => 4 | 1, 3 => 2 | 1, 4 => 3 | 1, 5 => 4 | 1, 6 => 0 | 1, 7 => 3
  | 2, 3 => 2 | 2, 5 => 4 | 2, 7 => 1
  | 3, 4 => 2 | 3, 5 => 2 | 3, 6 => 2 | 3, 7 => 2
  | 4, 5 => 2 | 4, 7 => 3
  | 5, 6 => 2 | 5, 7 => 2
  | 6, 7 => 2
  | _, _ => 0

private def q3CheckMiss0 (e2 e3 : Fin 8) : Bool :=
  let x := q3MissWitness0 e2 e3
  q3All48.all fun t => !q3SubE t.1 t.2.1 t.2.2 0 e2 e3 || (x == t.1 || x == t.2.1 || x == t.2.2)

private lemma q3_check_miss0_ok (e2 e3 : Fin 8) (h1 : (0 : Fin 8) < e2) (h2 : e2 < e3) :
    q3CheckMiss0 e2 e3 = true := by
  revert e2 e3 h1 h2; decide

private def q3CheckUnique2 (e2 : Fin 8) : Bool :=
  q3All48.all fun t1 =>
    !q3SubE t1.1 t1.2.1 t1.2.2 0 e2 e2 ||
    q3All48.all fun t2 => !q3SubE t2.1 t2.2.1 t2.2.2 0 e2 e2 || (t1 == t2)

private lemma q3_check_unique2_ok (e2 : Fin 8) (h1 : (0 : Fin 8) < e2) :
    q3CheckUnique2 e2 = true := by
  revert e2 h1; decide

private lemma q3_subE_of_good {U : Finset (Fin 8)} {a b c e1 e2 e3 : Fin 8}
    (hiff : ∀ x : Fin 8, x ∈ U ↔ (x ≠ a ∧ x ≠ b ∧ x ≠ c))
    (hsub : Finset.univ.filter (GoodEdge U U) ⊆ {e1, e2, e3}) :
    q3SubE a b c e1 e2 e3 = true := by
  have hok : ∀ i : Fin 8, (!q3GoodSelf a b c i || i == e1 || i == e2 || i == e3) = true := by
    intro i
    by_cases hg : q3GoodSelf a b c i = true
    · have hiU : i ∈ U ∧ i + 1 ∈ U := by
        unfold q3GoodSelf at hg
        simp only [Bool.and_eq_true, bne_iff_ne] at hg
        exact ⟨(hiff i).mpr ⟨hg.1.1.1, hg.1.1.2, hg.1.2⟩,
               (hiff (i + 1)).mpr ⟨hg.2.1.1, hg.2.1.2, hg.2.2⟩⟩
      have hmem : i ∈ ({e1, e2, e3} : Finset (Fin 8)) :=
        hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hiU⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl <;> simp
    · simp [hg]
  unfold q3SubE
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨hok 0, hok 1⟩, hok 2⟩, hok 3⟩, hok 4⟩, hok 5⟩, hok 6⟩, hok 7⟩

private lemma q3_shift_good_sub {U : Finset (Fin 8)} {E : Finset (Fin 8)} (e1 : Fin 8)
    (hsub : Finset.univ.filter (GoodEdge U U) ⊆ E) :
    Finset.univ.filter (GoodEdge (U.image (· - e1)) (U.image (· - e1))) ⊆ E.image (· - e1) := by
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge, Finset.mem_image] at hj ⊢
  rcases hj with ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩ | ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩
  · have hstep : u1 + 1 = u2 := by
      have h : u1 - e1 + 1 = u2 - e1 := by rw [h1, h2]
      have := congrArg (· + e1) h; convert this using 1 <;> abel
    have hmem : u1 ∈ E := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u1, Or.inl ⟨hu1, hstep ▸ hu2⟩⟩)
    exact ⟨u1, hmem, h1⟩
  · have hstep : u2 + 1 = u1 := by
      have h : u2 - e1 + 1 = u1 - e1 := by rw [h2, h1]
      have := congrArg (· + e1) h; convert this using 1 <;> abel
    have hmem : u2 ∈ E := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u2, Or.inr ⟨hstep ▸ hu1, hu2⟩⟩)
    exact ⟨u2, hmem, h2⟩

private lemma q3Valid_image_sub {U : Finset (Fin 8)} (hU : Q3Valid U) (e : Fin 8) :
    Q3Valid (U.image (· - e)) := by
  have h1 : ∀ S : Finset (Fin 8), (S.image (· - e)).card = S.card := fun S =>
    Finset.card_image_of_injective S (fun _ _ h => sub_left_inj.mp h)
  have hpar : ∀ x : Fin 8, (x ∈ EvenIdx ∨ x ∈ OddIdx) := by decide
  have hsh_ee : ∀ e x : Fin 8, e ∈ EvenIdx → (x - e ∈ EvenIdx ↔ x ∈ EvenIdx) := by decide
  have hsh_eo : ∀ e x : Fin 8, e ∈ EvenIdx → (x - e ∈ OddIdx ↔ x ∈ OddIdx) := by decide
  have hsh_oe : ∀ e x : Fin 8, e ∈ OddIdx → (x - e ∈ EvenIdx ↔ x ∈ OddIdx) := by decide
  have hsh_oo : ∀ e x : Fin 8, e ∈ OddIdx → (x - e ∈ OddIdx ↔ x ∈ EvenIdx) := by decide
  have himg_eq : ∀ (A B : Finset (Fin 8)), (∀ x, x - e ∈ A ↔ x ∈ B) →
      (U.image (· - e) ∩ A).card = (U ∩ B).card := fun A B hAB => by
    have : U.image (· - e) ∩ A = (U ∩ B).image (· - e) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (hAB x).mp hy⟩, rfl⟩
      · rintro ⟨x, ⟨hxU, hxB⟩, rfl⟩; exact ⟨⟨x, hxU, rfl⟩, (hAB x).mpr hxB⟩
    rw [this, h1]
  rcases hpar e with he | ho
  · refine ⟨?_, ?_, ?_⟩
    · rw [himg_eq EvenIdx EvenIdx (hsh_ee e · he)]; exact hU.1
    · rw [himg_eq OddIdx OddIdx (hsh_eo e · he)]; exact hU.2.1
    · rw [h1]; exact hU.2.2
  · refine ⟨?_, ?_, ?_⟩
    · rw [himg_eq EvenIdx OddIdx (hsh_oe e · ho)]; exact hU.2.1
    · rw [himg_eq OddIdx EvenIdx (hsh_oo e · ho)]; exact hU.1
    · rw [h1]; exact hU.2.2

lemma q3_hall3_common_two_misses {U1 W1 U2 W2 U3 W3 E : Finset (Fin 8)}
    (hU1 : Q3Valid U1) (hW1 : Q3Valid W1)
    (hU2 : Q3Valid U2) (hW2 : Q3Valid W2)
    (hU3 : Q3Valid U3) (hW3 : Q3Valid W3)
    (hE : E.card ≤ 2)
    (hs1 : Finset.univ.filter (GoodEdge U1 W1) ⊆ E)
    (hs2 : Finset.univ.filter (GoodEdge U2 W2) ⊆ E)
    (hs3 : Finset.univ.filter (GoodEdge U3 W3) ⊆ E) :
    ∃ x y : Fin 8, x ≠ y ∧ ((x ∈ EvenIdx ∧ y ∈ EvenIdx) ∨ (x ∈ OddIdx ∧ y ∈ OddIdx)) ∧
      x ∉ U1 ∧ y ∉ U1 ∧ x ∉ U2 ∧ y ∉ U2 ∧ x ∉ U3 ∧ y ∉ U3 ∧
      x ∉ W1 ∧ y ∉ W1 ∧ x ∉ W2 ∧ y ∉ W2 ∧ x ∉ W3 ∧ y ∉ W3 := by
  have hc1 := q3_card_le_three_forces_five_and_eq hU1 hW1 (le_trans (Finset.card_le_card hs1) (by omega))
  have hc2 := q3_card_le_three_forces_five_and_eq hU2 hW2 (le_trans (Finset.card_le_card hs2) (by omega))
  have hc3 := q3_card_le_three_forces_five_and_eq hU3 hW3 (le_trans (Finset.card_le_card hs3) (by omega))
  have hE2 : E.card = 2 := by
    have h1 := q3_good_edges_ge_two hU1 hU1
    have hs1' : Finset.univ.filter (GoodEdge U1 U1) ⊆ E := by rwa [← hc1.2.2] at hs1
    have hle := Finset.card_le_card hs1'
    omega
  obtain ⟨e1, e2, he12, hEeq⟩ := Finset.card_eq_two.mp hE2

  have hepos : (0 : Fin 8) < e2 - e1 := by
    have hne : e2 - e1 ≠ 0 := fun h => he12 (sub_eq_zero.mp h).symm
    exact lt_of_le_of_ne (Fin.zero_le _) hne.symm
  have huniq : ∀ U V : Finset (Fin 8), Q3Valid U → Q3Valid V → U.card = 5 → V.card = 5 →
      Finset.univ.filter (GoodEdge U U) ⊆ {e1, e2} →
      Finset.univ.filter (GoodEdge V V) ⊆ {e1, e2} → U = V := by
    intro U V hU hV hU5 hV5 hsU hsV
    have hU' := q3Valid_image_sub hU e1
    have hV' := q3Valid_image_sub hV e1
    have hU'5 : (U.image (· - e1)).card = 5 := by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hU5]
    have hV'5 : (V.image (· - e1)).card = 5 := by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hV5]
    obtain ⟨a1, b1, c1, hm1, hi1⟩ := q3_mem_all48 (U.image (· - e1)) hU' hU'5
    obtain ⟨a2, b2, c2, hm2, hi2⟩ := q3_mem_all48 (V.image (· - e1)) hV' hV'5
    have hEimg : ({e1, e2} : Finset (Fin 8)).image (· - e1) = {0, e2 - e1, e2 - e1} := by
      ext x; simp [sub_self]
    have hsub1 := q3_subE_of_good hi1 (hEimg ▸ q3_shift_good_sub e1 hsU)
    have hsub2 := q3_subE_of_good hi2 (hEimg ▸ q3_shift_good_sub e1 hsV)
    have hchk := q3_check_unique2_ok (e2 - e1) hepos
    unfold q3CheckUnique2 at hchk
    have h1 := List.all_eq_true.mp hchk (a1, b1, c1) hm1
    simp only [hsub1, Bool.not_true, Bool.false_or] at h1
    have h2 := List.all_eq_true.mp h1 (a2, b2, c2) hm2
    simp only [hsub2, Bool.not_true, Bool.false_or, beq_iff_eq, Prod.mk.injEq] at h2
    have heq_img : U.image (· - e1) = V.image (· - e1) := by
      ext x; rw [hi1, hi2, h2.1, h2.2.1, h2.2.2]
    exact Finset.image_injective (fun _ _ h => sub_left_inj.mp h) heq_img
  have h12 : U1 = U2 := huniq U1 U2 hU1 hU2 hc1.1 hc2.1 (hEeq ▸ hc1.2.2 ▸ hs1) (hEeq ▸ hc2.2.2 ▸ hs2)
  have h13 : U1 = U3 := huniq U1 U3 hU1 hU3 hc1.1 hc3.1 (hEeq ▸ hc1.2.2 ▸ hs1) (hEeq ▸ hc3.2.2 ▸ hs3)
  obtain ⟨x, y, hxy, hpar, hx, hy⟩ := q3Valid_misses_two_same_parity hU1 (le_of_eq hc1.1)
  have hpar' : (x ∈ EvenIdx ∧ y ∈ EvenIdx) ∨ (x ∈ OddIdx ∧ y ∈ OddIdx) := by
    have haux : ∀ a b : Fin 8, a.val % 2 = b.val % 2 →
        (a ∈ EvenIdx ∧ b ∈ EvenIdx) ∨ (a ∈ OddIdx ∧ b ∈ OddIdx) := by decide
    exact haux x y hpar
  exact ⟨x, y, hxy, hpar', hx, hy, h12 ▸ hx, h12 ▸ hy, h13 ▸ hx, h13 ▸ hy,
    hc1.2.2 ▸ hx, hc1.2.2 ▸ hy, (h12.trans hc2.2.2) ▸ hx, (h12.trans hc2.2.2) ▸ hy,
    (h13.trans hc3.2.2) ▸ hx, (h13.trans hc3.2.2) ▸ hy⟩

lemma q3_hall4_common_miss {U1 W1 U2 W2 U3 W3 U4 W4 E : Finset (Fin 8)}
    (hU1 : Q3Valid U1) (hW1 : Q3Valid W1)
    (hU2 : Q3Valid U2) (hW2 : Q3Valid W2)
    (hU3 : Q3Valid U3) (hW3 : Q3Valid W3)
    (hU4 : Q3Valid U4) (hW4 : Q3Valid W4)
    (hE : E.card ≤ 3)
    (hs1 : Finset.univ.filter (GoodEdge U1 W1) ⊆ E)
    (hs2 : Finset.univ.filter (GoodEdge U2 W2) ⊆ E)
    (hs3 : Finset.univ.filter (GoodEdge U3 W3) ⊆ E)
    (hs4 : Finset.univ.filter (GoodEdge U4 W4) ⊆ E) :
    ∃ x : Fin 8, x ∉ U1 ∧ x ∉ U2 ∧ x ∉ U3 ∧ x ∉ U4 ∧
      x ∉ W1 ∧ x ∉ W2 ∧ x ∉ W3 ∧ x ∉ W4 := by
  have hc1 := q3_card_le_three_forces_five_and_eq hU1 hW1 (le_trans (Finset.card_le_card hs1) hE)
  have hc2 := q3_card_le_three_forces_five_and_eq hU2 hW2 (le_trans (Finset.card_le_card hs2) hE)
  have hc3 := q3_card_le_three_forces_five_and_eq hU3 hW3 (le_trans (Finset.card_le_card hs3) hE)
  have hc4 := q3_card_le_three_forces_five_and_eq hU4 hW4 (le_trans (Finset.card_le_card hs4) hE)
  have hE_ge2 : 2 ≤ E.card := le_trans (q3_good_edges_ge_two hU1 hU1) (Finset.card_le_card (hc1.2.2 ▸ hs1))

  have hE3 : ∃ e1 e2 e3 : Fin 8, E ⊆ {e1, e2, e3} := by
    by_cases h3 : E.card = 3
    · obtain ⟨e1, e2, e3, _, _, _, rfl⟩ := Finset.card_eq_three.mp h3
      exact ⟨e1, e2, e3, Finset.Subset.refl _⟩
    · obtain ⟨e1, e2, _, rfl⟩ := Finset.card_eq_two.mp (by omega : E.card = 2)
      exact ⟨e1, e2, e2, fun x hx => by simp at hx ⊢; tauto⟩

  have hmiss_of_triple : ∀ e1 e2 e3 : Fin 8, E ⊆ {e1, e2, e3} →
      ∃ x : Fin 8, ∀ U : Finset (Fin 8), Q3Valid U → U.card = 5 →
        Finset.univ.filter (GoodEdge U U) ⊆ {e1, e2, e3} → x ∉ U := by
    intro e1 e2 e3 hEsub
    have hsort : ∃ d2 d3 : Fin 8,
        ((0 : Fin 8) < d2 ∧ d2 < d3 ∧ ({e1, e2, e3} : Finset (Fin 8)).image (· - e1) ⊆ {0, d2, d3}) ∨
        (e2 = e1 ∧ ({e1, e2, e3} : Finset (Fin 8)).image (· - e1) ⊆ {0, e3 - e1, e3 - e1}) ∨
        (e3 = e1 ∧ ({e1, e2, e3} : Finset (Fin 8)).image (· - e1) ⊆ {0, e2 - e1, e2 - e1}) ∨
        (e2 = e3 ∧ ({e1, e2, e3} : Finset (Fin 8)).image (· - e1) ⊆ {0, e2 - e1, e2 - e1}) := by
      by_cases h21 : e2 = e1
      · exact ⟨0, 0, Or.inr (Or.inl ⟨h21, fun x hx => by simp [h21] at hx ⊢; tauto⟩)⟩
      by_cases h31 : e3 = e1
      · exact ⟨0, 0, Or.inr (Or.inr (Or.inl ⟨h31, fun x hx => by simp [h31] at hx ⊢; tauto⟩))⟩
      by_cases h23 : e2 = e3
      · exact ⟨0, 0, Or.inr (Or.inr (Or.inr ⟨h23, fun x hx => by simp [h23] at hx ⊢; tauto⟩))⟩
      have hd2 : (0 : Fin 8) < e2 - e1 := lt_of_le_of_ne (Fin.zero_le _) (fun h => h21 (sub_eq_zero.mp h.symm))
      have hd3 : (0 : Fin 8) < e3 - e1 := lt_of_le_of_ne (Fin.zero_le _) (fun h => h31 (sub_eq_zero.mp h.symm))
      have hdne : e2 - e1 ≠ e3 - e1 := fun h => h23 (sub_left_inj.mp h)
      by_cases hlt : e2 - e1 < e3 - e1
      · exact ⟨e2 - e1, e3 - e1, Or.inl ⟨hd2, hlt, fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp⟩⟩
      · exact ⟨e3 - e1, e2 - e1, Or.inl ⟨hd3, lt_of_le_of_ne (not_lt.mp hlt) hdne.symm, fun x hx => by simp at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp⟩⟩
    obtain ⟨d2, d3, hcase⟩ := hsort
    rcases hcase with ⟨hd2, hd3, hsubE⟩ | ⟨h21, hsubE⟩ | ⟨h31, hsubE⟩ | ⟨h23, hsubE⟩
    · refine ⟨q3MissWitness0 d2 d3 + e1, fun U hU hU5 hsU => ?_⟩
      obtain ⟨a, b, c, hm, hi⟩ := q3_mem_all48 (U.image (· - e1)) (q3Valid_image_sub hU e1)
        (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hU5])
      have hsub := q3_subE_of_good hi (Finset.Subset.trans (q3_shift_good_sub e1 hsU) hsubE)
      have hchk := List.all_eq_true.mp (q3_check_miss0_ok d2 d3 hd2 hd3) (a, b, c) hm
      simp only [hsub, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hchk
      intro hmem
      have hmem' : q3MissWitness0 d2 d3 ∈ U.image (· - e1) :=
        Finset.mem_image.mpr ⟨q3MissWitness0 d2 d3 + e1, hmem, by abel⟩
      have hne := (hi (q3MissWitness0 d2 d3)).mp hmem'
      rcases hchk with (h | h) | h
      · exact hne.1 h
      · exact hne.2.1 h
      · exact hne.2.2 h
    ·
      obtain ⟨x, y, _, _, hx, hy⟩ := q3Valid_misses_two_same_parity hU1 (le_of_eq hc1.1)
      refine ⟨x, fun U hU hU5 hsU => ?_⟩
      by_cases h31 : e3 = e1
      · exfalso
        have h1 := q3_good_edges_ge_two hU1 hU1
        have hle : ({e1, e2, e3} : Finset (Fin 8)).card ≤ 1 := by simp [h21, h31]
        have hs1' : Finset.univ.filter (GoodEdge U1 U1) ⊆ {e1, e2, e3} :=
          Finset.Subset.trans (by rwa [← hc1.2.2] at hs1) hEsub
        have h2 := Finset.card_le_card hs1'; omega
      · have hepos : (0 : Fin 8) < e3 - e1 := lt_of_le_of_ne (Fin.zero_le _) (fun h => h31 (sub_eq_zero.mp h.symm))
        obtain ⟨a1, b1, c1, hm1, hi1⟩ := q3_mem_all48 (U1.image (· - e1)) (q3Valid_image_sub hU1 e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hc1.1])
        obtain ⟨a2, b2, c2, hm2, hi2⟩ := q3_mem_all48 (U.image (· - e1)) (q3Valid_image_sub hU e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hU5])
        have h1s := q3_subE_of_good hi1 (Finset.Subset.trans (q3_shift_good_sub e1 (Finset.Subset.trans (hc1.2.2 ▸ hs1) hEsub)) hsubE)
        have h2s := q3_subE_of_good hi2 (Finset.Subset.trans (q3_shift_good_sub e1 hsU) hsubE)
        have hchk := List.all_eq_true.mp (q3_check_unique2_ok (e3 - e1) hepos) (a1, b1, c1) hm1
        simp only [h1s, Bool.not_true, Bool.false_or] at hchk
        have hchk2 := List.all_eq_true.mp hchk (a2, b2, c2) hm2
        simp only [h2s, Bool.not_true, Bool.false_or, beq_iff_eq, Prod.mk.injEq] at hchk2
        have hEq : U1 = U := Finset.image_injective (fun _ _ h => sub_left_inj.mp h)
          (by ext z; rw [hi1, hi2, hchk2.1, hchk2.2.1, hchk2.2.2])
        exact hEq ▸ hx
    · obtain ⟨x, y, _, _, hx, hy⟩ := q3Valid_misses_two_same_parity hU1 (le_of_eq hc1.1)
      refine ⟨x, fun U hU hU5 hsU => ?_⟩
      by_cases h21 : e2 = e1
      · exfalso
        have h1 := q3_good_edges_ge_two hU1 hU1
        have hle : ({e1, e2, e3} : Finset (Fin 8)).card ≤ 1 := by simp [h21, h31]
        have hs1' : Finset.univ.filter (GoodEdge U1 U1) ⊆ {e1, e2, e3} :=
          Finset.Subset.trans (by rwa [← hc1.2.2] at hs1) hEsub
        have h2 := Finset.card_le_card hs1'; omega
      · have hepos : (0 : Fin 8) < e2 - e1 := lt_of_le_of_ne (Fin.zero_le _) (fun h => h21 (sub_eq_zero.mp h.symm))
        obtain ⟨a1, b1, c1, hm1, hi1⟩ := q3_mem_all48 (U1.image (· - e1)) (q3Valid_image_sub hU1 e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hc1.1])
        obtain ⟨a2, b2, c2, hm2, hi2⟩ := q3_mem_all48 (U.image (· - e1)) (q3Valid_image_sub hU e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hU5])
        have h1s := q3_subE_of_good hi1 (Finset.Subset.trans (q3_shift_good_sub e1 (Finset.Subset.trans (hc1.2.2 ▸ hs1) hEsub)) hsubE)
        have h2s := q3_subE_of_good hi2 (Finset.Subset.trans (q3_shift_good_sub e1 hsU) hsubE)
        have hchk := List.all_eq_true.mp (q3_check_unique2_ok (e2 - e1) hepos) (a1, b1, c1) hm1
        simp only [h1s, Bool.not_true, Bool.false_or] at hchk
        have hchk2 := List.all_eq_true.mp hchk (a2, b2, c2) hm2
        simp only [h2s, Bool.not_true, Bool.false_or, beq_iff_eq, Prod.mk.injEq] at hchk2
        have hEq : U1 = U := Finset.image_injective (fun _ _ h => sub_left_inj.mp h)
          (by ext z; rw [hi1, hi2, hchk2.1, hchk2.2.1, hchk2.2.2])
        exact hEq ▸ hx
    · obtain ⟨x, y, _, _, hx, hy⟩ := q3Valid_misses_two_same_parity hU1 (le_of_eq hc1.1)
      refine ⟨x, fun U hU hU5 hsU => ?_⟩
      by_cases h21 : e2 = e1
      · exfalso
        have h1 := q3_good_edges_ge_two hU1 hU1
        have hle : ({e1, e2, e3} : Finset (Fin 8)).card ≤ 1 := by rw [← h23, h21]; simp
        have hs1' : Finset.univ.filter (GoodEdge U1 U1) ⊆ {e1, e2, e3} :=
          Finset.Subset.trans (by rwa [← hc1.2.2] at hs1) hEsub
        have h2 := Finset.card_le_card hs1'; omega
      · have hepos : (0 : Fin 8) < e2 - e1 := lt_of_le_of_ne (Fin.zero_le _) (fun h => h21 (sub_eq_zero.mp h.symm))
        obtain ⟨a1, b1, c1, hm1, hi1⟩ := q3_mem_all48 (U1.image (· - e1)) (q3Valid_image_sub hU1 e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hc1.1])
        obtain ⟨a2, b2, c2, hm2, hi2⟩ := q3_mem_all48 (U.image (· - e1)) (q3Valid_image_sub hU e1)
          (by rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h), hU5])
        have h1s := q3_subE_of_good hi1 (Finset.Subset.trans (q3_shift_good_sub e1 (Finset.Subset.trans (hc1.2.2 ▸ hs1) hEsub)) hsubE)
        have h2s := q3_subE_of_good hi2 (Finset.Subset.trans (q3_shift_good_sub e1 hsU) hsubE)
        have hchk := List.all_eq_true.mp (q3_check_unique2_ok (e2 - e1) hepos) (a1, b1, c1) hm1
        simp only [h1s, Bool.not_true, Bool.false_or] at hchk
        have hchk2 := List.all_eq_true.mp hchk (a2, b2, c2) hm2
        simp only [h2s, Bool.not_true, Bool.false_or, beq_iff_eq, Prod.mk.injEq] at hchk2
        have hEq : U1 = U := Finset.image_injective (fun _ _ h => sub_left_inj.mp h)
          (by ext z; rw [hi1, hi2, hchk2.1, hchk2.2.1, hchk2.2.2])
        exact hEq ▸ hx
  obtain ⟨e1, e2, e3, hEsub⟩ := hE3
  obtain ⟨x, hx⟩ := hmiss_of_triple e1 e2 e3 hEsub
  have hx1 := hx U1 hU1 hc1.1 (Finset.Subset.trans (hc1.2.2 ▸ hs1) hEsub)
  have hx2 := hx U2 hU2 hc2.1 (Finset.Subset.trans (hc2.2.2 ▸ hs2) hEsub)
  have hx3 := hx U3 hU3 hc3.1 (Finset.Subset.trans (hc3.2.2 ▸ hs3) hEsub)
  have hx4 := hx U4 hU4 hc4.1 (Finset.Subset.trans (hc4.2.2 ▸ hs4) hEsub)
  exact ⟨x, hx1, hx2, hx3, hx4, hc1.2.2 ▸ hx1, hc2.2.2 ▸ hx2, hc3.2.2 ▸ hx3, hc4.2.2 ▸ hx4⟩

end Q3Hall

section Q3HamClosure

open ForestCoverBipartiteF5B8

theorem q3_hamiltonian_path_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Fin 8 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 8, G.Adj (c i) (c (i + 1)))
    (hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx, ¬ G.Adj (c i) (c j))
    (hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx, ¬ G.Adj (c i) (c j))
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hvalid : ∀ v : V, (∀ i : Fin 8, v ≠ c i) →
      Q3Valid (Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))))
    {k : ℕ} (hk : k ≤ 4)
    (u w : Fin k → V) (q : ∀ j : Fin k, G.Walk (u j) (w j))
    (hq : ∀ j : Fin k, (q j).IsPath)
    (hdisj_q : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (q j₁).support.toFinset (q j₂).support.toFinset)
    (hout_q : ∀ j : Fin k, ∀ i : Fin 8, c i ∉ (q j).support.toFinset)
    (hcov : ∀ v : V, (∀ i : Fin 8, v ≠ c i) → ∃ j : Fin k, v ∈ (q j).support.toFinset)
    (hind_u : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  classical
  have hu_mem : ∀ j : Fin k, u j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).start_mem_support
  have hw_mem : ∀ j : Fin k, w j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).end_mem_support
  have hu_out : ∀ j : Fin k, ∀ i : Fin 8, u j ≠ c i := fun j i heq =>
    hout_q j i (heq ▸ hu_mem j)
  have hw_out : ∀ j : Fin k, ∀ i : Fin 8, w j ≠ c i := fun j i heq =>
    hout_q j i (heq ▸ hw_mem j)
  have hu_ne : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → u j₁ ≠ u j₂ := fun j₁ j₂ hne heq =>
    Finset.disjoint_left.mp (hdisj_q j₁ j₂ hne) (hu_mem j₁) (by rw [heq]; exact hu_mem j₂)
  let nb : V → Finset (Fin 8) := fun v => Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))
  have hU : ∀ j : Fin k, Q3Valid (nb (u j)) := fun j => hvalid (u j) (hu_out j)
  have hW : ∀ j : Fin k, Q3Valid (nb (w j)) := fun j => hvalid (w j) (hw_out j)
  let E : Fin k → Finset (Fin 8) := fun j => Finset.univ.filter (GoodEdge (nb (u j)) (nb (w j)))
  have hE2 : ∀ j : Fin k, 2 ≤ (E j).card := fun j => q3_good_edges_ge_two (hU j) (hW j)
  have hE3 : ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      3 ≤ (E j1 ∪ E j2 ∪ E j3).card := by
    intro j1 j2 j3 h12 h13 h23
    by_contra hlt
    have hle2 : (E j1 ∪ E j2 ∪ E j3).card ≤ 2 := by omega
    obtain ⟨x, y, hxy, hpar, hx1, hy1, hx2, hy2, hx3, hy3, _⟩ :=
      q3_hall3_common_two_misses (hU j1) (hW j1) (hU j2) (hW j2) (hU j3) (hW j3) hle2
        (by intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_left _ ht))
        (by intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_right _ ht))
        (by intro t ht; exact Finset.mem_union_right _ ht)
    have hnot : ∀ (v : V) (z : Fin 8), z ∉ nb v → ¬ G.Adj v (c z) := fun v z hz hadj =>
      hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    have hcxy_nadj : ¬ G.Adj (c x) (c y) := by
      rcases hpar with ⟨hxE, hyE⟩ | ⟨hxO, hyO⟩
      · exact hc_even x hxE y hyE
      · exact hc_odd x hxO y hyO
    have hcxy_ne : c x ≠ c y := fun h => hxy (hc_inj h)
    refine hno5_ind {u j1, u j2, u j3, c x, c y} ?_ ?_
    · simp [Finset.card_insert_of_notMem, hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j2 j3 h23,
        hu_out j1 x, hu_out j2 x, hu_out j3 x, hu_out j1 y, hu_out j2 y, hu_out j3 y, hcxy_ne]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hab
      · exact hind_u j1 j2 h12 hab
      · exact hind_u j1 j3 h13 hab
      · exact hnot _ _ hx1 hab
      · exact hnot _ _ hy1 hab
      · exact hind_u j1 j2 h12 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hind_u j2 j3 h23 hab
      · exact hnot _ _ hx2 hab
      · exact hnot _ _ hy2 hab
      · exact hind_u j1 j3 h13 hab.symm
      · exact hind_u j2 j3 h23 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hnot _ _ hx3 hab
      · exact hnot _ _ hy3 hab
      · exact hnot _ _ hx1 hab.symm
      · exact hnot _ _ hx2 hab.symm
      · exact hnot _ _ hx3 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hcxy_nadj hab
      · exact hnot _ _ hy1 hab.symm
      · exact hnot _ _ hy2 hab.symm
      · exact hnot _ _ hy3 hab.symm
      · exact hcxy_nadj hab.symm
      · exact G.loopless.irrefl _ hab
  have hE4 : ∀ j1 j2 j3 j4 : Fin k,
      j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
      4 ≤ (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card := by
    intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
    by_contra hlt
    have hle3 : (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card ≤ 3 := by omega
    obtain ⟨x, hx1, hx2, hx3, hx4, _⟩ :=
      q3_hall4_common_miss (hU j1) (hW j1) (hU j2) (hW j2) (hU j3) (hW j3) (hU j4) (hW j4) hle3
        (by intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))
        (by intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))
        (by intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_right _ ht))
        (by intro t ht; exact Finset.mem_union_right _ ht)
    have hnot : ∀ (v : V) (z : Fin 8), z ∉ nb v → ¬ G.Adj v (c z) := fun v z hz hadj =>
      hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    refine hno5_ind {u j1, u j2, u j3, u j4, c x} ?_ ?_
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
      · exact hnot _ _ hx1 hab
      · exact hind_u j1 j2 h12 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hind_u j2 j3 h23 hab
      · exact hind_u j2 j4 h24 hab
      · exact hnot _ _ hx2 hab
      · exact hind_u j1 j3 h13 hab.symm
      · exact hind_u j2 j3 h23 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hind_u j3 j4 h34 hab
      · exact hnot _ _ hx3 hab
      · exact hind_u j1 j4 h14 hab.symm
      · exact hind_u j2 j4 h24 hab.symm
      · exact hind_u j3 j4 h34 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hnot _ _ hx4 hab
      · exact hnot _ _ hx1 hab.symm
      · exact hnot _ _ hx2 hab.symm
      · exact hnot _ _ hx3 hab.symm
      · exact hnot _ _ hx4 hab.symm
      · exact G.loopless.irrefl _ hab
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := exists_inj_of_hall_le_four hk E hE2 hE3 hE4
  let T : Fin 8 → Finset V := fun i =>
    if h : ∃ j : Fin k, σ j = i then (q (Classical.choose h)).support.toFinset else ∅
  have hT_eq' : ∀ j : Fin k, T (σ j) = (q j).support.toFinset := fun j => by
    have h : ∃ j' : Fin k, σ j' = σ j := ⟨j, rfl⟩
    change (if h' : ∃ j' : Fin k, σ j' = σ j then (q (Classical.choose h')).support.toFinset else ∅) = _
    rw [dif_pos h]
    have hch : Classical.choose h = j := hσ_inj (Classical.choose_spec h)
    rw [hch]
  have hg : ∀ i : Fin 8, EdgeGadget G (c i) (c (i + 1)) (T i) := fun i => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]
      set j := Classical.choose h
      have hj : σ j = i := Classical.choose_spec h
      have hgood : GoodEdge (nb (u j)) (nb (w j)) i := by
        have := hσ_mem j; rw [hj] at this; exact (Finset.mem_filter.mp this).2
      have hne_c : c i ≠ c (i + 1) := (hc_adj i).ne
      rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact edgeGadget_splice G (q j) (hq j) (hout_q j i) (hout_q j (i + 1))
          hne_c (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2
      · have hrev_supp : (q j).reverse.support.toFinset = (q j).support.toFinset := by
          ext z; simp [SimpleGraph.Walk.support_reverse]
        rw [← hrev_supp]
        exact edgeGadget_splice G (q j).reverse (hq j).reverse
          (hrev_supp.symm ▸ hout_q j i) (hrev_supp.symm ▸ hout_q j (i + 1))
          hne_c (Finset.mem_filter.mp h2).2.symm (Finset.mem_filter.mp h1).2
    · simp only [T, dif_neg h]
      exact edgeGadget_direct G (hc_adj i)
  have hdisj_c : ∀ i : Fin 8, ∀ l : Fin 8, c l ∉ T i := fun i l => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]; exact hout_q _ l
    · simp only [T, dif_neg h]; exact Finset.notMem_empty _
  have hdisj_T : ∀ i₁ i₂ : Fin 8, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂) := fun i₁ i₂ hne => by
    by_cases h1 : ∃ j : Fin k, σ j = i₁ <;> by_cases h2 : ∃ j : Fin k, σ j = i₂
    · simp only [T, dif_pos h1, dif_pos h2]
      have hjne : Classical.choose h1 ≠ Classical.choose h2 := fun heq =>
        hne ((Classical.choose_spec h1).symm.trans (by rw [heq]; exact Classical.choose_spec h2))
      exact hdisj_q _ _ hjne
    · simp only [T, dif_pos h1, dif_neg h2, Finset.disjoint_empty_right]
    · simp only [T, dif_neg h1, dif_pos h2, Finset.disjoint_empty_left]
    · simp only [T, dif_neg h1, dif_neg h2, Finset.disjoint_empty_left]
  obtain ⟨a, b, r, hr, hrs⟩ := splice_eight_cycle_to_path G hc_inj T hg hdisj_c hdisj_T
  refine ⟨a, b, r, hr, ?_⟩
  rw [hrs]
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases hv : ∃ i : Fin 8, v = c i
  · obtain ⟨i, rfl⟩ := hv
    exact Or.inl ⟨i, rfl⟩
  · push Not at hv
    obtain ⟨j, hj⟩ := hcov v hv
    exact Or.inr ⟨σ j, by rwa [hT_eq' j]⟩

end Q3HamClosure
