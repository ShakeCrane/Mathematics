-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.R1Struct

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteR1Close

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open ForestCoverBipartiteR1Reduction (FullPathCover)

lemma walk_split_at {u w : V} (p : G.Walk u w) {k : ℕ} (hk : k + 1 ≤ p.length) :
    ∃ (pref : G.Walk u (p.getVert k)) (suff : G.Walk (p.getVert (k + 1)) w),
      p = pref.append (Walk.cons (p.adj_getVert_succ hk) suff) := by
  induction p generalizing k with
  | nil => simp at hk
  | cons hadj rest ih =>
    cases k with
    | zero =>
      have hv : _ = (Walk.cons hadj rest).getVert 1 := (Walk.getVert_zero rest).symm
      exact ⟨Walk.nil, rest.copy hv rfl, by cases rest <;> rfl⟩
    | succ k' =>
      have hk' : k' + 1 ≤ rest.length := by simpa using hk
      obtain ⟨pref, suff, hsp⟩ := ih hk'
      exact ⟨Walk.cons hadj pref, suff, by simp [hsp, Walk.cons_append]⟩

lemma merge_via_path {m : ℕ} (_hm : 2 ≤ m) (C : FullPathCover G m)
    {i j : Fin m} (hij : i ≠ j) {a b : V} (q : G.Walk a b) (hq : q.IsPath)
    (hsupp : q.support.toFinset = (C.p i).support.toFinset ∪ (C.p j).support.toFinset) :
    ∃ _C' : FullPathCover G (m - 1), True := by
  let e : Fin (m - 1) → Fin m := fun k =>
    if h : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  have he_ne_j : ∀ k : Fin (m - 1), e k ≠ j := by
    intro k; dsimp only [e]; split_ifs with h
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  have he_inj : Function.Injective e := by
    intro x y hxy; dsimp only [e] at hxy
    split_ifs at hxy with hx hy <;> have := congrArg Fin.val hxy <;> dsimp at this <;> apply Fin.ext <;> omega
  have he_surj : ∀ t : Fin m, t ≠ j → ∃ k : Fin (m - 1), e k = t := by
    intro t ht
    by_cases hlt : t.val < j.val
    · refine ⟨⟨t.val, by omega⟩, ?_⟩; dsimp only [e]; rw [dite_eq_left hlt]
    · have hgt : j.val < t.val := by by_contra h; exact ht (Fin.ext (by omega))
      refine ⟨⟨t.val - 1, by omega⟩, ?_⟩; dsimp only [e]
      rw [dite_eq_right (by omega)]; apply Fin.ext; dsimp; omega
  let u' : Fin (m - 1) → V := fun k => if e k = i then a else C.u (e k)
  let w' : Fin (m - 1) → V := fun k => if e k = i then b else C.w (e k)
  let p' : ∀ k : Fin (m - 1), G.Walk (u' k) (w' k) := fun k =>
    if h : e k = i then q.copy (by simp [u', h]) (by simp [w', h])
    else (C.p (e k)).copy (by simp [u', h]) (by simp [w', h])
  have hp'_supp : ∀ k, (p' k).support.toFinset =
      if e k = i then q.support.toFinset else (C.p (e k)).support.toFinset := by
    intro k; dsimp only [p']; split_ifs <;> simp [Walk.support_copy]
  refine ⟨⟨u', w', p', ?_, ?_, ?_⟩, trivial⟩
  · intro k; dsimp only [p']; split_ifs
    · rw [Walk.isPath_def, Walk.support_copy]; exact hq.support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]; exact (C.hp (e k)).support_nodup
  · intro k1 k2 hne; rw [hp'_supp k1, hp'_supp k2]
    have he12 : e k1 ≠ e k2 := fun h => hne (he_inj h)
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) he12
    · rw [hsupp]; exact Finset.disjoint_union_left.mpr
        ⟨C.disj i (e k2) (h1 ▸ he12), C.disj j (e k2) (he_ne_j k2).symm⟩
    · rw [hsupp]; exact Finset.disjoint_union_right.mpr
        ⟨C.disj (e k1) i h1, C.disj (e k1) j (he_ne_j k1)⟩
    · exact C.disj (e k1) (e k2) he12
  · intro v; obtain ⟨t, ht⟩ := C.cover v
    by_cases htj : t = j
    · subst htj; obtain ⟨k, hk⟩ := he_surj i hij
      refine ⟨k, ?_⟩; rw [hp'_supp k, ite_eq_left hk, hsupp]; exact Finset.mem_union_right _ ht
    · obtain ⟨k, hk⟩ := he_surj t htj
      refine ⟨k, ?_⟩; rw [hp'_supp k, hk]
      by_cases hti : t = i
      · subst hti; simp [hsupp, ht]
      · simp [hti, ht]

private lemma singleton_support_eq {m : ℕ} (C : FullPathCover G m) {ℓ : Fin m}
    (h0 : (C.p ℓ).length = 0) : (C.p ℓ).support.toFinset = {C.u ℓ} := by
  ext v; simp only [List.mem_toFinset, Finset.mem_singleton]
  constructor
  · intro hv; obtain ⟨k, hk, hle⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    have : k = 0 := by omega
    rw [← hk, this, Walk.getVert_zero]
  · intro h; subst h; exact Walk.start_mem_support _

theorem r1_no_singleton_before_u_adj {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i₀ ℓ : Fin m} (hiℓ : i₀ ≠ ℓ) (hℓ0 : (C.p ℓ).length = 0)
    {k : ℕ} (_hk1 : 1 ≤ k) (hk2 : k + 1 < (C.p i₀).length)
    (hu_adj : G.Adj (C.u i₀) ((C.p i₀).getVert (k + 1)))
    (hs_adj : G.Adj (C.u ℓ) ((C.p i₀).getVert k)) : False := by
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G (C.p i₀) (k := k) (by omega)
  let q : G.Walk (C.u ℓ) (C.w i₀) :=
    Walk.cons hs_adj (pref.reverse.append (Walk.cons hu_adj suff))
  have hseq := congrArg Walk.support hspec
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
  have hnd_p : (pref.support ++ suff.support).Nodup := hseq ▸ (C.hp i₀).support_nodup
  have hpref_nd := (List.nodup_append.mp hnd_p).1
  have hsuff_nd := (List.nodup_append.mp hnd_p).2.1
  have hps_disj := (List.nodup_append.mp hnd_p).2.2
  have hq_s : q.support = C.u ℓ :: (pref.support.reverse ++ suff.support) := by
    simp [q, Walk.support_append, Walk.support_cons, Walk.support_reverse]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_s, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have h1 : C.u ℓ ∈ (C.p i₀).support.toFinset := List.mem_toFinset.mpr (by
        rw [hseq, List.mem_append]
        rcases List.mem_append.mp hmem with hp | hs
        · exact Or.inl (List.mem_reverse.mp hp)
        · exact Or.inr hs)
      exact Finset.disjoint_left.mp (C.disj i₀ ℓ hiℓ) h1
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
    · rw [List.nodup_append]
      refine ⟨List.nodup_reverse.mpr hpref_nd, hsuff_nd, fun x hx y hy hxy => ?_⟩
      subst hxy; exact hps_disj x (List.mem_reverse.mp hx) x hy rfl
  have hq_supp : q.support.toFinset = (C.p i₀).support.toFinset ∪ (C.p ℓ).support.toFinset := by
    rw [singleton_support_eq G C hℓ0]
    ext v; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton,
      hq_s, hseq, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
  exact hmin (merge_via_path G hm C hiℓ q hq_path hq_supp)

theorem r1_no_singleton_after_w_adj {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i₀ ℓ : Fin m} (hiℓ : i₀ ≠ ℓ) (hℓ0 : (C.p ℓ).length = 0)
    {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k < (C.p i₀).length)
    (hw_adj : G.Adj (C.w i₀) ((C.p i₀).getVert (k - 1)))
    (hs_adj : G.Adj (C.u ℓ) ((C.p i₀).getVert k)) : False := by
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G (C.p i₀) (k := k - 1) (by omega)
  let suff' : G.Walk ((C.p i₀).getVert k) (C.w i₀) :=
    suff.copy (by congr 1; omega) rfl
  let q : G.Walk (C.u ℓ) (C.u i₀) :=
    Walk.cons hs_adj (suff'.append (Walk.cons hw_adj pref.reverse))
  have hseq := congrArg Walk.support hspec
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
  have hnd_p : (pref.support ++ suff.support).Nodup := hseq ▸ (C.hp i₀).support_nodup
  have hpref_nd := (List.nodup_append.mp hnd_p).1
  have hsuff_nd := (List.nodup_append.mp hnd_p).2.1
  have hps_disj := (List.nodup_append.mp hnd_p).2.2
  have hq_s : q.support = C.u ℓ :: (suff.support ++ pref.support.reverse) := by
    simp [q, suff', Walk.support_append, Walk.support_cons, Walk.support_reverse, Walk.support_copy]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_s, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have h1 : C.u ℓ ∈ (C.p i₀).support.toFinset := List.mem_toFinset.mpr (by
        rw [hseq, List.mem_append]
        rcases List.mem_append.mp hmem with hs | hp
        · exact Or.inr hs
        · exact Or.inl (List.mem_reverse.mp hp))
      exact Finset.disjoint_left.mp (C.disj i₀ ℓ hiℓ) h1
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
    · rw [List.nodup_append]
      refine ⟨hsuff_nd, List.nodup_reverse.mpr hpref_nd, fun x hx y hy hxy => ?_⟩
      subst hxy; exact hps_disj x (List.mem_reverse.mp hy) x hx rfl
  have hq_supp : q.support.toFinset = (C.p i₀).support.toFinset ∪ (C.p ℓ).support.toFinset := by
    rw [singleton_support_eq G C hℓ0]
    ext v; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton,
      hq_s, hseq, List.mem_append, List.mem_cons, List.mem_reverse]; tauto
  exact hmin (merge_via_path G hm C hiℓ q hq_path hq_supp)

lemma isAcyclic_indep_union_p4 {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    {u0 w0 a b : V}
    (hS_no : ∀ s ∈ S, ∀ v ∈ ({u0, w0, a, b} : Finset V), ¬ G.Adj s v)
    (h_uw : ¬ G.Adj u0 w0) (h_ua : ¬ G.Adj u0 a) (h_wb : ¬ G.Adj w0 b) :
    (G.induce ((S ∪ ({u0, w0, a, b} : Finset V) : Finset V) : Set V)).IsAcyclic := by
  intro x c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have htail : c.support.tail.Nodup := hc.support_nodup

  have hmem_4 : ∀ i : ℕ, i ≤ c.length → (c.getVert i).val ∈ ({u0, w0, a, b} : Finset V) := by
    intro i hi
    have hmem : (c.getVert i).val ∈ S ∪ ({u0, w0, a, b} : Finset V) := (c.getVert i).property
    rcases Finset.mem_union.mp hmem with hS_m | h4_m
    · have hadj : G.Adj (c.getVert i).val (c.getVert (if i < c.length then i + 1 else 1)).val := by
        split_ifs with hlt
        · exact c.adj_getVert_succ (by omega)
        · have : i = c.length := by omega
          rw [this, Walk.getVert_length]
          have h01 : G.Adj (c.getVert 0).val (c.getVert 1).val := c.adj_getVert_succ (i := 0) (by omega)
          rwa [Walk.getVert_zero] at h01
      have hnb := (c.getVert (if i < c.length then i + 1 else 1)).property
      rcases Finset.mem_union.mp hnb with hnbS | hnb4
      · exact False.elim (hS hS_m hnbS hadj.ne hadj)
      · exact False.elim (hS_no _ hS_m _ hnb4 hadj)
    · exact h4_m

  have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      (c.getVert i).val ≠ (c.getVert j).val := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have hgt : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ c.length),
        c.support.tail[r - 1]'(by simp only [List.length_tail, Walk.length_support]; omega) = c.getVert r := by
      intro r hr1 hr2
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem _ (by omega : r - 1 + 1 ≤ c.length)]
      congr 1; omega
    have hinj := List.nodup_iff_injective_getElem.mp htail
      (a₁ := ⟨i - 1, by simp only [List.length_tail, Walk.length_support]; omega⟩)
      (a₂ := ⟨j - 1, by simp only [List.length_tail, Walk.length_support]; omega⟩)
      (by dsimp; rw [hgt i hi1 hi2, hgt j hj1 hj2]; exact Subtype.ext heq)
    have := congrArg Fin.val hinj; dsimp at this; omega

  have hdeg_le1 : ∀ v ∈ ({u0, w0, a, b} : Finset V), (v = u0 ∨ v = w0) →
      ∀ y ∈ ({u0, w0, a, b} : Finset V), ∀ z ∈ ({u0, w0, a, b} : Finset V),
      G.Adj v y → G.Adj v z → y = z := by
    intro v _ hv y hy z hz hvy hvz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy hz
    rcases hv with rfl | rfl
    · rcases hy with rfl | rfl | rfl | rfl
      · exact False.elim (G.loopless.irrefl _ hvy)
      · exact False.elim (h_uw hvy)
      · exact False.elim (h_ua hvy)
      · rcases hz with rfl | rfl | rfl | rfl
        · exact False.elim (G.loopless.irrefl _ hvz)
        · exact False.elim (h_uw hvz)
        · exact False.elim (h_ua hvz)
        · rfl
    · rcases hy with rfl | rfl | rfl | rfl
      · exact False.elim (h_uw hvy.symm)
      · exact False.elim (G.loopless.irrefl _ hvy)
      · rcases hz with rfl | rfl | rfl | rfl
        · exact False.elim (h_uw hvz.symm)
        · exact False.elim (G.loopless.irrefl _ hvz)
        · rfl
        · exact False.elim (h_wb hvz)
      · exact False.elim (h_wb hvy)

  have hno_uw : ∀ i : ℕ, 1 ≤ i → i ≤ c.length →
      (c.getVert i).val ≠ u0 ∧ (c.getVert i).val ≠ w0 := by
    intro i hi1 hi2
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
      · by_cases hi_1 : i = 1
        · subst hi_1
          have h0 : (c.getVert (1 - 1)).val = (c.getVert c.length).val := by
            show (c.getVert 0).val = (c.getVert c.length).val
            rw [Walk.getVert_zero, Walk.getVert_length]
          rw [h0]
          exact hne_tail c.length 2 (by omega) (le_refl _) (by omega) (by omega) (by omega)
        · exact hne_tail (i - 1) (i + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hne_tail (i - 1) 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm_p := hmem_4 (i - 1) (by omega)
    have hm_n := hmem_4 (if i < c.length then i + 1 else 1) (by split_ifs <;> omega)
    exact ⟨fun h => hne_pn (hdeg_le1 _ (hmem_4 i hi2) (Or.inl h) _ hm_p _ hm_n hprev hnext),
           fun h => hne_pn (hdeg_le1 _ (hmem_4 i hi2) (Or.inr h) _ hm_p _ hm_n hprev hnext)⟩

  have h123 : ∀ i : ℕ, 1 ≤ i → i ≤ 3 → (c.getVert i).val = a ∨ (c.getVert i).val = b := by
    intro i hi1 hi3
    have hm := hmem_4 i (by omega)
    have hnu := hno_uw i hi1 (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h
    · exact False.elim (hnu.1 h)
    · exact False.elim (hnu.2 h)
    · exact Or.inl h
    · exact Or.inr h
  rcases h123 1 (by omega) (by omega) with h1 | h1 <;>
  rcases h123 2 (by omega) (by omega) with h2 | h2 <;>
  rcases h123 3 (by omega) (by omega) with h3 | h3
  · exact hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
  · exact hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
  · exact hne_tail 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h3.symm)
  · exact hne_tail 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h2.trans h3.symm)
  · exact hne_tail 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h2.trans h3.symm)
  · exact hne_tail 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h3.symm)
  · exact hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)
  · exact hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (h1.trans h2.symm)

theorem r1_k1_merge_of_u0_adj {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i₀ ℓ : Fin m} (hiℓ : i₀ ≠ ℓ) (hℓ0 : (C.p ℓ).length = 0)
    (hL : 4 ≤ (C.p i₀).length)
    (hs1 : G.Adj (C.u ℓ) ((C.p i₀).getVert 1))
    (hw_dom : ∀ r : ℕ, 1 ≤ r → r < (C.p i₀).length → G.Adj (C.w i₀) ((C.p i₀).getVert r))
    {j : ℕ} (hj3 : 3 ≤ j) (hjL : j < (C.p i₀).length)
    (hu_j : G.Adj (C.u i₀) ((C.p i₀).getVert j)) : False := by

  obtain ⟨pref1, suff1, hspec1⟩ := walk_split_at G (C.p i₀) (k := j - 1) (by omega)
  have hseq1 := congrArg Walk.support hspec1
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq1
  have hpref1_pos : 1 ≤ pref1.length := by
    by_contra h0
    have hl0 : pref1.length = 0 := by omega
    have heq : (C.p i₀).getVert 0 = (C.p i₀).getVert (j - 1) := by
      rw [Walk.getVert_zero]; exact Walk.eq_of_length_eq_zero hl0
    have hnd := (C.hp i₀).support_nodup
    have hls : (C.p i₀).support.length = (C.p i₀).length + 1 := Walk.length_support _
    have hinj := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨j - 1, by omega⟩)
      (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
            ← Walk.getVert_eq_support_getElem _ (by omega), heq])
    have := congrArg Fin.val hinj; dsimp at this; omega
  obtain ⟨pref0, pmid, hspec0⟩ := walk_split_at G pref1 (k := 0) (by omega)
  have hseq0 := congrArg Walk.support hspec0
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq0
  have hnd_p : (pref1.support ++ suff1.support).Nodup := hseq1 ▸ (C.hp i₀).support_nodup
  have hpref1_nd := (List.nodup_append.mp hnd_p).1
  have hsuff1_nd := (List.nodup_append.mp hnd_p).2.1
  have hps_disj := (List.nodup_append.mp hnd_p).2.2
  have hpref0_s : pref0.support = [C.u i₀] := by
    have hp0_path : pref0.IsPath := by
      rw [Walk.isPath_def]; exact (List.nodup_append.mp (hseq0 ▸ hpref1_nd)).1
    have hlen0 : pref0.length = 0 := by
      by_contra hne0
      have hpos0 : 1 ≤ pref0.length := by omega
      have hlast : pref0.getVert pref0.length = pref0.getVert 0 := by
        rw [Walk.getVert_length]; simp [Walk.getVert_zero]
      have hls0 : pref0.support.length = pref0.length + 1 := Walk.length_support _
      have hinj := List.nodup_iff_injective_getElem.mp hp0_path.support_nodup
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨pref0.length, by omega⟩)
        (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
              ← Walk.getVert_eq_support_getElem _ (by omega), hlast])
      have := congrArg Fin.val hinj; dsimp at this; omega
    have hlen_s : pref0.support.length = 1 := by rw [Walk.length_support, hlen0]
    have h0_eq : pref0.support[0]'(by omega) = C.u i₀ := by
      rw [← Walk.getVert_eq_support_getElem _ (Nat.zero_le _), Walk.getVert_zero]
    match hs : pref0.support with
    | [x] =>
      have : [x][0]'(by simp) = C.u i₀ := by simpa [hs] using h0_eq
      simpa using this
    | [] => rw [hs] at hlen_s; simp at hlen_s
    | _ :: _ :: _ => rw [hs] at hlen_s; simp at hlen_s
  rw [hpref0_s, List.singleton_append] at hseq0
  have hp1_gv1 : pref1.getVert 1 = (C.p i₀).getVert 1 := by
    have hidx : 1 < pref1.support.length := by rw [Walk.length_support]; omega
    have hidx_p : 1 < (C.p i₀).support.length := by rw [hseq1, List.length_append]; omega
    have h1 : pref1.support[1]'hidx = (C.p i₀).support[1]'hidx_p := by
      have hc := congrArg (fun l : List V => l[1]?) hseq1
      rw [List.getElem?_eq_getElem hidx_p, List.getElem?_append_left hidx,
          List.getElem?_eq_getElem hidx] at hc
      exact (Option.some.inj hc).symm
    have ha : pref1.getVert 1 = pref1.support[1]'hidx := Walk.getVert_eq_support_getElem _ (by omega)
    have hb : (C.p i₀).getVert 1 = (C.p i₀).support[1]'hidx_p := Walk.getVert_eq_support_getElem _ (by omega)
    exact ha.trans (h1.trans hb.symm)
  let pmid' : G.Walk ((C.p i₀).getVert 1) ((C.p i₀).getVert (j - 1)) :=
    pmid.copy hp1_gv1 rfl
  let suff1' : G.Walk (C.w i₀) ((C.p i₀).getVert j) :=
    suff1.reverse.copy rfl (by congr 1; omega)
  have hw_jm1 : G.Adj ((C.p i₀).getVert (j - 1)) (C.w i₀) :=
    (hw_dom (j - 1) (by omega) (by omega)).symm
  let q : G.Walk (C.u ℓ) (C.u i₀) :=
    Walk.cons hs1 (pmid'.append (Walk.cons hw_jm1 (suff1'.append (Walk.cons hu_j.symm Walk.nil))))
  have hpmid_nd_cons : (C.u i₀ :: pmid.support).Nodup := hseq0 ▸ hpref1_nd
  have hu0_not_pmid : C.u i₀ ∉ pmid.support := (List.nodup_cons.mp hpmid_nd_cons).1
  have hpmid_nd : pmid.support.Nodup := (List.nodup_cons.mp hpmid_nd_cons).2
  have hq_s : q.support = C.u ℓ :: (pmid.support ++ suff1.support.reverse ++ [C.u i₀]) := by
    simp [q, pmid', suff1', Walk.support_append, Walk.support_cons, Walk.support_reverse,
      Walk.support_copy, List.append_assoc]
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, hq_s, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      have h1 : C.u ℓ ∈ (C.p i₀).support.toFinset := List.mem_toFinset.mpr (by
        rw [hseq1, hseq0, List.mem_append]
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_reverse] at hmem
        rcases hmem with (hm | hs) | heq
        · exact Or.inl (List.mem_cons_of_mem _ hm)
        · exact Or.inr hs
        · rw [heq]; exact Or.inl List.mem_cons_self)
      exact Finset.disjoint_left.mp (C.disj i₀ ℓ hiℓ) h1
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
    · rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hpmid_nd, List.nodup_reverse.mpr hsuff1_nd, fun x hx y hy hxy => ?_⟩
        subst hxy
        exact hps_disj x (hseq0.symm ▸ List.mem_cons_of_mem _ hx) x (List.mem_reverse.mp hy) rfl
      · intro x hx y hy hxy
        rw [List.mem_singleton] at hy; subst hy; subst hxy
        rcases List.mem_append.mp hx with hm | hs
        · exact hu0_not_pmid hm
        · exact hps_disj (C.u i₀) (hseq0.symm ▸ List.mem_cons_self) (C.u i₀)
            (List.mem_reverse.mp hs) rfl
  have hq_supp : q.support.toFinset = (C.p i₀).support.toFinset ∪ (C.p ℓ).support.toFinset := by
    rw [singleton_support_eq G C hℓ0]
    ext v; simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton,
      hq_s, hseq1, hseq0, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_reverse]
    tauto
  exact hmin (merge_via_path G hm C hiℓ q hq_path hq_supp)

private lemma bip_no_tri {B C0 C1 : Finset V} (hB : B = C0 ∪ C1)
    (hC0 : G.IsIndepSet (C0 : Set V)) (hC1 : G.IsIndepSet (C1 : Set V))
    {a b c : V} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  rw [hB, Finset.mem_union] at ha hb hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact hC0 ha hb hab.ne hab
  · exact hC0 ha hb hab.ne hab
  · exact hC0 ha hc hac.ne hac
  · exact hC1 hb hc hbc.ne hbc
  · exact hC0 hb hc hbc.ne hbc
  · exact hC1 ha hc hac.ne hac
  · exact hC1 ha hb hab.ne hab
  · exact hC1 ha hb hab.ne hab

private lemma clique_of_no_three_forest {S K : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hdisj : Disjoint S K)
    (hSK_no : ∀ s ∈ S, ∀ v ∈ K, ¬ G.Adj s v)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ S.card + 2)
    (hK3 : 3 ≤ K.card) : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b := by
  intro a ha b hb hab
  by_contra hnab
  have hne : (K \ ({a, b} : Finset V)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption)]
    have : ({a, b} : Finset V).card = 2 := by rw [Finset.card_insert_of_notMem (by simp [hab]), Finset.card_singleton]
    omega
  obtain ⟨c, hc⟩ := hne
  have hcK : c ∈ K := (Finset.mem_sdiff.mp hc).1
  have hca : c ≠ a := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
  have hcb : c ≠ b := fun h => (Finset.mem_sdiff.mp hc).2 (by simp [h])
  let T : Finset V := {a, b, c}
  have hT_sub : T ⊆ K := by
    intro t ht; simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_insert_of_notMem (by simp [hcb.symm]), Finset.card_singleton]
  have hST_card : (S ∪ T).card = S.card + 3 := by
    rw [Finset.card_union_of_disjoint (hdisj.mono_right hT_sub), hT_card]
  have hST_acyc : (G.induce ((S ∪ T : Finset V) : Set V)).IsAcyclic := by
    intro x cyc hcyc
    have hlen : 3 ≤ cyc.length := hcyc.three_le_length
    have htail : cyc.support.tail.Nodup := hcyc.support_nodup
    have hmem_T : ∀ i : ℕ, i ≤ cyc.length → (cyc.getVert i).val ∈ T := by
      intro i hi
      rcases Finset.mem_union.mp (cyc.getVert i).property with hSm | hTm
      · have hadj : G.Adj (cyc.getVert i).val (cyc.getVert (if i < cyc.length then i + 1 else 1)).val := by
          split_ifs with hlt
          · exact cyc.adj_getVert_succ (i := i) (by omega)
          · rw [show i = cyc.length by omega, Walk.getVert_length]
            have h01 : G.Adj (cyc.getVert 0).val (cyc.getVert 1).val := cyc.adj_getVert_succ (i := 0) (by omega)
            rwa [Walk.getVert_zero] at h01
        rcases Finset.mem_union.mp (cyc.getVert (if i < cyc.length then i + 1 else 1)).property with hnbS | hnbT
        · exact False.elim (hS hSm hnbS hadj.ne hadj)
        · exact False.elim (hSK_no _ hSm _ (hT_sub hnbT) hadj)
      · exact hTm
    have hgt : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r ≤ cyc.length),
        cyc.support.tail[r - 1]'(by simp only [List.length_tail, Walk.length_support]; omega) = cyc.getVert r := by
      intro r hr1 hr2
      rw [List.getElem_tail, ← Walk.getVert_eq_support_getElem _ (by omega : r - 1 + 1 ≤ cyc.length)]
      congr 1; omega
    have hne_tail : ∀ i j : ℕ, 1 ≤ i → i ≤ cyc.length → 1 ≤ j → j ≤ cyc.length → i ≠ j →
        (cyc.getVert i).val ≠ (cyc.getVert j).val := by
      intro i j hi1 hi2 hj1 hj2 hij heq
      have hinj := List.nodup_iff_injective_getElem.mp htail
        (a₁ := ⟨i - 1, by simp only [List.length_tail, Walk.length_support]; omega⟩)
        (a₂ := ⟨j - 1, by simp only [List.length_tail, Walk.length_support]; omega⟩)
        (by dsimp; rw [hgt i hi1 hi2, hgt j hj1 hj2]; exact Subtype.ext heq)
      have := congrArg Fin.val hinj; dsimp at this; omega
    have h12 : G.Adj (cyc.getVert 1).val (cyc.getVert 2).val := cyc.adj_getVert_succ (i := 1) (by omega)
    have h23 : G.Adj (cyc.getVert 2).val (cyc.getVert 3).val := cyc.adj_getVert_succ (i := 2) (by omega)
    have hne12 := hne_tail 1 2 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne23 := hne_tail 2 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne13 := hne_tail 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hm1 := hmem_T 1 (by omega)
    have hm2 := hmem_T 2 (by omega)
    have hm3 := hmem_T 3 (by omega)
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3

    have hL3 : cyc.length = 3 := by
      by_contra hne3
      have hm4 := hmem_T 4 (by omega)
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm4
      have hne14 := hne_tail 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hne24 := hne_tail 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
      have hne34 := hne_tail 3 4 (by omega) (by omega) (by omega) (by omega) (by omega)

      let Q : Finset V := {(cyc.getVert 1).val, (cyc.getVert 2).val, (cyc.getVert 3).val, (cyc.getVert 4).val}
      have hQ_sub : Q ⊆ T := by
        intro v hv; simp only [Q, T, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with rfl | rfl | rfl | rfl <;> assumption
      have hQ_card : Q.card = 4 := by
        dsimp only [Q]
        rw [Finset.card_insert_of_notMem (by simp [hne12, hne13, hne14]),
            Finset.card_insert_of_notMem (by simp [hne23, hne24]),
            Finset.card_insert_of_notMem (by simp [hne34]), Finset.card_singleton]
      have := Finset.card_le_card hQ_sub; omega
    have h31 : G.Adj (cyc.getVert 3).val (cyc.getVert 1).val := by
      rw [show (3 : ℕ) = cyc.length from hL3.symm, Walk.getVert_length]
      have h01 : G.Adj (cyc.getVert 0).val (cyc.getVert 1).val := cyc.adj_getVert_succ (i := 0) (by omega)
      rwa [Walk.getVert_zero] at h01
    have hpair_adj : ∀ u v : V, u ∈ ({(cyc.getVert 1).val, (cyc.getVert 2).val, (cyc.getVert 3).val} : Finset V) →
        v ∈ ({(cyc.getVert 1).val, (cyc.getVert 2).val, (cyc.getVert 3).val} : Finset V) → u ≠ v → G.Adj u v := by
      intro u v hu hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact h12
      · exact h31.symm
      · exact h12.symm
      · exact absurd rfl huv
      · exact h23
      · exact h31
      · exact h23.symm
      · exact absurd rfl huv
    let Q3 : Finset V := {(cyc.getVert 1).val, (cyc.getVert 2).val, (cyc.getVert 3).val}
    have hQ3_sub : Q3 ⊆ T := by
      intro v hv; simp only [Q3, T, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl <;> assumption
    have hQ3_card : Q3.card = 3 := by
      dsimp only [Q3]
      rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]),
          Finset.card_insert_of_notMem (by simp [hne23]), Finset.card_singleton]
    have hQ3_eq : Q3 = T := Finset.eq_of_subset_of_card_le hQ3_sub (by omega)
    have haQ : a ∈ Q3 := hQ3_eq ▸ (by simp [T] : a ∈ T)
    have hbQ : b ∈ Q3 := hQ3_eq ▸ (by simp [T] : b ∈ T)
    exact hnab (hpair_adj a b haQ hbQ hab)
  have := hf (S ∪ T) hST_acyc
  omega

theorem r1_no_bip_ge_m_add_four (hconn : G.Connected) {m : ℕ} (hm : 2 ≤ m)
    (C : FullPathCover G m) (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ m + 2)
    {i₀ : Fin m} (hothers : ∀ i : Fin m, i ≠ i₀ → (C.p i).length = 0)
    (E : Finset V) (hE_eq : E = Finset.univ.image C.u ∪ Finset.univ.image C.w)
    (hE_card : E.card = m + 1) (hE_indep : G.IsIndepSet (E : Set V))
    (hconsec : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ (C.p i₀).length →
      (G.Adj (C.u i₀) ((C.p i₀).getVert k) ∧ G.Adj (C.u i₀) ((C.p i₀).getVert (k + 1))) ∨
      (G.Adj (C.w i₀) ((C.p i₀).getVert k) ∧ G.Adj (C.w i₀) ((C.p i₀).getVert (k + 1))))
    {B C0 C1 : Finset V} (hB : B = C0 ∪ C1)
    (hC0 : G.IsIndepSet (C0 : Set V)) (hC1 : G.IsIndepSet (C1 : Set V))
    (hBcard : m + 4 ≤ B.card) : False := by
  let L := (C.p i₀).length
  let S : Finset V := (Finset.univ.erase i₀).image C.u
  have hu_inj : Function.Injective C.u := by
    intro i j hij; by_contra hne
    have h1 : C.u i ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (Walk.start_mem_support _)
    have h2 : C.u i ∈ (C.p j).support.toFinset := by
      rw [hij]; exact List.mem_toFinset.mpr (Walk.start_mem_support _)
    exact Finset.disjoint_left.mp (C.disj i j hne) h1 h2
  have hS_card : S.card = m - 1 := by
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_fin]
  have hS_sub_E : S ⊆ E := by
    intro v hv; rw [hE_eq, Finset.mem_union]; left
    rcases Finset.mem_image.mp hv with ⟨ℓ, _, rfl⟩
    exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩
  have hS_indep : G.IsIndepSet (S : Set V) := fun a ha b hb hab hadj =>
    hE_indep (hS_sub_E ha) (hS_sub_E hb) hab hadj
  have hE_eq_ins : E = insert (C.u i₀) (insert (C.w i₀) S) := by
    ext v; rw [hE_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image,
      Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro (⟨j, _, rfl⟩ | ⟨j, _, rfl⟩)
      · by_cases h : j = i₀
        · left; subst h; rfl
        · right; right; exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, rfl⟩
      · by_cases h : j = i₀
        · right; left; subst h; rfl
        · right; right
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩,
            Walk.eq_of_length_eq_zero (hothers j h)⟩
    · rintro (rfl | rfl | hv)
      · left; exact ⟨i₀, Finset.mem_univ _, rfl⟩
      · right; exact ⟨i₀, Finset.mem_univ _, rfl⟩
      · left; rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩; exact ⟨j, Finset.mem_univ _, rfl⟩
  have hS_no_uw : ∀ s ∈ S, ¬ G.Adj s (C.u i₀) ∧ ¬ G.Adj s (C.w i₀) := by
    intro s hs
    have hsE : s ∈ E := hS_sub_E hs
    have huE : C.u i₀ ∈ E := by rw [hE_eq_ins]; simp
    have hwE : C.w i₀ ∈ E := by rw [hE_eq_ins]; simp
    have hsu : s ≠ C.u i₀ := by
      rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
      intro heq; exact (Finset.mem_erase.mp hℓ).1 (hu_inj heq)
    have hsw : s ≠ C.w i₀ := by
      rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
      intro heq
      have hne : i₀ ≠ ℓ := (Finset.mem_erase.mp hℓ).1.symm
      exact Finset.disjoint_left.mp (C.disj i₀ ℓ hne)
        (by
          have hw : C.w i₀ ∈ (C.p i₀).support.toFinset :=
            List.mem_toFinset.mpr (Walk.end_mem_support (C.p i₀))
          exact Eq.mpr (congrArg (· ∈ (C.p i₀).support.toFinset) heq) hw)
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
    exact ⟨hE_indep hsE huE hsu, hE_indep hsE hwE hsw⟩
  have huw_ne : C.u i₀ ≠ C.w i₀ := by
    intro heq
    have hL0 : L = 0 := by
      have hnd := (C.hp i₀).support_nodup
      have hls : (C.p i₀).support.length = L + 1 := Walk.length_support _
      have hinj := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨L, by omega⟩)
        (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (Nat.zero_le _),
              ← Walk.getVert_eq_support_getElem _ (le_refl _), Walk.getVert_zero,
              Walk.getVert_length, heq])
      have := congrArg Fin.val hinj; dsimp at this; omega
    have := hE_card
    have hcard_le : E.card ≤ m := by
      rw [hE_eq_ins, ← heq, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
      exact (Finset.card_insert_le _ _).trans (by rw [hS_card]; omega)
    omega
  have huw_nadj : ¬ G.Adj (C.u i₀) (C.w i₀) :=
    hE_indep (by rw [hE_eq_ins]; simp) (by rw [hE_eq_ins]; simp) huw_ne

  have hL_ge4 : 4 ≤ L := by
    have hV_le : Fintype.card V ≤ E.card + (L - 1) := by
      let I : Finset V := (Finset.Icc 1 (L - 1)).image (C.p i₀).getVert
      have hcov : (Finset.univ : Finset V) ⊆ E ∪ I := by
        intro v _
        obtain ⟨j, hj⟩ := C.cover v
        by_cases hji : j = i₀
        · subst hji
          obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
          by_cases hk0 : k = 0
          · apply Finset.mem_union_left; rw [hE_eq_ins]; simp [← hk_eq, hk0]
          · by_cases hkL : k = L
            · apply Finset.mem_union_left; rw [hE_eq_ins]
              simp only [Finset.mem_insert]
              right; left; rw [← hk_eq, hkL]; exact Walk.getVert_length _
            · apply Finset.mem_union_right
              exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk_eq⟩
        · apply Finset.mem_union_left; apply hS_sub_E
          obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
          have hk0 : k = 0 := by have := hothers j hji; omega
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
            by rw [← hk_eq, hk0, Walk.getVert_zero]⟩
      have h1 := Finset.card_le_card hcov
      have h2 := Finset.card_union_le E I
      have h3 : I.card ≤ L - 1 := Finset.card_image_le.trans (by simp [Nat.card_Icc])
      rw [Finset.card_univ] at h1
      omega
    have hB_le : B.card ≤ Fintype.card V := Finset.card_le_univ B
    omega

  have hp_inj : ∀ a b : ℕ, a ≤ L → b ≤ L → (C.p i₀).getVert a = (C.p i₀).getVert b → a = b := by
    intro a b ha hb heq
    have hnd := (C.hp i₀).support_nodup
    have hls : (C.p i₀).support.length = L + 1 := Walk.length_support _
    have hinj := List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩)
      (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
            ← Walk.getVert_eq_support_getElem _ (by omega), heq])
    exact congrArg Fin.val hinj
  have hS_disj_p : ∀ s ∈ S, ∀ r : ℕ, s ≠ (C.p i₀).getVert r := by
    intro s hs r heq
    rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
    exact Finset.disjoint_left.mp (C.disj i₀ ℓ (Finset.mem_erase.mp hℓ).1.symm)
      (heq ▸ List.mem_toFinset.mpr (Walk.getVert_mem_support _ r))
      (List.mem_toFinset.mpr (Walk.start_mem_support _))

  let HasSEdge : ℕ → Prop := fun k => ∃ ℓ : Fin m, i₀ ≠ ℓ ∧ G.Adj (C.u ℓ) ((C.p i₀).getVert k)

  have hS_ne : S.Nonempty := by
    rw [← Finset.card_pos, hS_card]; omega
  obtain ⟨s0, hs0⟩ := hS_ne
  rcases Finset.mem_image.mp hs0 with ⟨ℓ0, hℓ0, rfl⟩
  have hconn_ex : ∃ k : ℕ, 1 ≤ k ∧ k < L ∧ HasSEdge k := by

    have hne_c : ∃ v : V, v ∉ S := ⟨C.u i₀, fun h => hS_disj_p _ h 0 (Walk.getVert_zero _).symm⟩
    obtain ⟨v0, hv0⟩ := hne_c
    obtain ⟨walk⟩ := hconn (C.u ℓ0) v0
    have hex_cross : ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y := by
      have aux : ∀ {a b : V} (w : G.Walk a b), a ∈ S → b ∉ S → ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y := by
        intro a b w
        induction w with
        | nil => intro ha hb; exact False.elim (hb ha)
        | @cons a b c hab rest ih =>
          intro ha hc
          by_cases hbS : b ∈ S
          · exact ih hbS hc
          · exact ⟨a, ha, b, hbS, hab⟩
      exact aux walk hs0 hv0
    obtain ⟨x, hxS, y, hy_nS, hxy⟩ := hex_cross
    rcases Finset.mem_image.mp hxS with ⟨ℓ, hℓ, rfl⟩
    obtain ⟨j, hj⟩ := C.cover y
    have hji : j = i₀ := by
      by_contra hne
      have hk0 : y = C.u j := by
        obtain ⟨r, hr, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
        have : r = 0 := by have := hothers j hne; omega
        rw [← hr, this, Walk.getVert_zero]
      exact hy_nS (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hk0.symm⟩)
    subst hji
    obtain ⟨r, hr_eq, hr_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
    have hr0 : r ≠ 0 := by
      intro h; rw [h, Walk.getVert_zero] at hr_eq; subst hr_eq
      exact (hS_no_uw _ hxS).1 hxy
    have hrL : r ≠ L := by
      intro h; rw [h, Walk.getVert_length] at hr_eq; subst hr_eq
      exact (hS_no_uw _ hxS).2 hxy
    exact ⟨r, by omega, by omega, ℓ, (Finset.mem_erase.mp hℓ).1.symm, hr_eq ▸ hxy⟩

  have hno_u_next : ∀ k : ℕ, 1 ≤ k → k + 1 < L → HasSEdge k → ¬ G.Adj (C.u i₀) ((C.p i₀).getVert (k + 1)) := by
    intro k hk1 hk2 ⟨ℓ, hne, hadj⟩ hu
    exact r1_no_singleton_before_u_adj G hm C hmin hne (hothers ℓ hne.symm) hk1 hk2 hu hadj
  have hno_w_prev : ∀ k : ℕ, 2 ≤ k → k < L → HasSEdge k → ¬ G.Adj (C.w i₀) ((C.p i₀).getVert (k - 1)) := by
    intro k hk1 hk2 ⟨ℓ, hne, hadj⟩ hw
    exact r1_no_singleton_after_w_adj G hm C hmin hne (hothers ℓ hne.symm) hk1 hk2 hw hadj

  obtain ⟨k0, hk0_1, hk0_L, hk0_S⟩ := hconn_ex
  have huniq : ∀ k : ℕ, 1 ≤ k → k < L → HasSEdge k → k = k0 := by
    have hlt_false : ∀ a b : ℕ, 1 ≤ a → a < b → b < L → HasSEdge a → HasSEdge b → False := by
      intro a b ha1 hab hbL haS hbS
      have hnu_a1 : ¬ G.Adj (C.u i₀) ((C.p i₀).getVert (a + 1)) := hno_u_next a ha1 (by omega) haS
      have hnw_b1 : ¬ G.Adj (C.w i₀) ((C.p i₀).getVert (b - 1)) := hno_w_prev b (by omega) hbL hbS
      have hwa : G.Adj (C.w i₀) ((C.p i₀).getVert a) ∧ G.Adj (C.w i₀) ((C.p i₀).getVert (a + 1)) :=
        (hconsec a ha1 (by omega)).resolve_left (fun h => hnu_a1 h.2)
      have hub : G.Adj (C.u i₀) ((C.p i₀).getVert (b - 1)) ∧ G.Adj (C.u i₀) ((C.p i₀).getVert b) := by
        have htmp := (hconsec (b - 1) (by omega) (by omega)).resolve_right (fun h => hnw_b1 h.1)
        exact ⟨htmp.1, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using htmp.2⟩

      have hb1 : b ≠ a + 1 := by
        intro h; rw [h] at hbS
        exact hno_w_prev (a + 1) (by omega) (by omega) hbS (by simpa using hwa.1)
      have hb2 : b ≠ a + 2 := by
        intro h; rw [h] at hbS
        exact hno_w_prev (a + 2) (by omega) (by omega) hbS (by simpa using hwa.2)
      have hb3 : b ≠ a + 3 := by
        intro h; subst h
        rcases hconsec (a + 1) (by omega) (by omega) with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hnu_a1 h1
        · exact hnw_b1 (by simpa using h2)
      have hgap : a + 1 < b - 1 := by omega

      have hnoS_a1 : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert (a + 1)) := by
        intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
        exact hno_w_prev (a + 1) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩ (by simpa using hwa.1)
      have hnoS_b1 : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert (b - 1)) := by
        intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
        exact hno_u_next (b - 1) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩
          (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ b)] using hub.2)
      let F4 : Finset V := {C.u i₀, C.w i₀, (C.p i₀).getVert (a + 1), (C.p i₀).getVert (b - 1)}
      have hF4_no : ∀ s ∈ S, ∀ v ∈ F4, ¬ G.Adj s v := by
        intro s hs v hv; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact (hS_no_uw s hs).1
        · exact (hS_no_uw s hs).2
        · exact hnoS_a1 s hs
        · exact hnoS_b1 s hs
      have hacyc := isAcyclic_indep_union_p4 G hS_indep hF4_no huw_nadj hnu_a1 hnw_b1
      have hdisj : Disjoint S F4 := by
        rw [Finset.disjoint_left]; intro s hs h4
        simp only [F4, Finset.mem_insert, Finset.mem_singleton] at h4
        rcases h4 with rfl | rfl | rfl | rfl
        · exact hS_disj_p _ hs 0 (Walk.getVert_zero _).symm
        · exact hS_disj_p _ hs L (Walk.getVert_length _).symm
        · exact hS_disj_p _ hs (a + 1) rfl
        · exact hS_disj_p _ hs (b - 1) rfl
      have hF4_card : F4.card = 4 := by
        have hne : ∀ x y : ℕ, x ≤ L → y ≤ L → x ≠ y → (C.p i₀).getVert x ≠ (C.p i₀).getVert y :=
          fun x y hx hy hxy h => hxy (hp_inj x y hx hy h)
        have h1 := hne 0 (a + 1) (by omega) (by omega) (by omega)
        have h2 := hne 0 (b - 1) (by omega) (by omega) (by omega)
        have h3 := hne L (a + 1) (by omega) (by omega) (by omega)
        have h4 := hne L (b - 1) (by omega) (by omega) (by omega)
        have h5 := hne (a + 1) (b - 1) (by omega) (by omega) (by omega)
        rw [Walk.getVert_zero] at h1 h2; rw [Walk.getVert_length] at h3 h4
        dsimp only [F4]
        rw [Finset.card_insert_of_notMem (by simp [huw_ne, h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3, h4]),
            Finset.card_insert_of_notMem (by simp [h5]), Finset.card_singleton]
      have hcard := hf (S ∪ F4) hacyc
      rw [Finset.card_union_of_disjoint hdisj, hS_card, hF4_card] at hcard
      omega
    intro k hk1 hkL hkS
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt_false k k0 hk1 h hk0_L hkS hk0_S
    · exact hlt_false k0 k hk0_1 h hkL hk0_S hkS

  have hk_end : k0 = 1 ∨ k0 = L - 1 := by
    by_contra hmid
    have hk_ge2 : 2 ≤ k0 := by omega
    have hk_le : k0 + 2 ≤ L := by omega
    have hnu : ¬ G.Adj (C.u i₀) ((C.p i₀).getVert (k0 + 1)) := hno_u_next k0 (by omega) (by omega) hk0_S
    have hnw : ¬ G.Adj (C.w i₀) ((C.p i₀).getVert (k0 - 1)) := hno_w_prev k0 hk_ge2 hk0_L hk0_S
    have hnoS_prev : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert (k0 - 1)) := by
      intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
      have := huniq (k0 - 1) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
    have hnoS_next : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert (k0 + 1)) := by
      intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
      have := huniq (k0 + 1) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
    let F4 : Finset V := {C.u i₀, C.w i₀, (C.p i₀).getVert (k0 + 1), (C.p i₀).getVert (k0 - 1)}
    have hF4_no : ∀ s ∈ S, ∀ v ∈ F4, ¬ G.Adj s v := by
      intro s hs v hv; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact (hS_no_uw s hs).1
      · exact (hS_no_uw s hs).2
      · exact hnoS_next s hs
      · exact hnoS_prev s hs
    have hacyc := isAcyclic_indep_union_p4 G hS_indep hF4_no huw_nadj hnu hnw
    have hdisj : Disjoint S F4 := by
      rw [Finset.disjoint_left]; intro s hs h4
      simp only [F4, Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl | rfl | rfl
      · exact hS_disj_p _ hs 0 (Walk.getVert_zero _).symm
      · exact hS_disj_p _ hs L (Walk.getVert_length _).symm
      · exact hS_disj_p _ hs (k0 + 1) rfl
      · exact hS_disj_p _ hs (k0 - 1) rfl
    have hF4_card : F4.card = 4 := by
      have hne : ∀ x y : ℕ, x ≤ L → y ≤ L → x ≠ y → (C.p i₀).getVert x ≠ (C.p i₀).getVert y :=
        fun x y hx hy hxy h => hxy (hp_inj x y hx hy h)
      have h1 := hne 0 (k0 + 1) (by omega) (by omega) (by omega)
      have h2 := hne 0 (k0 - 1) (by omega) (by omega) (by omega)
      have h3 := hne L (k0 + 1) (by omega) (by omega) (by omega)
      have h4 := hne L (k0 - 1) (by omega) (by omega) (by omega)
      have h5 := hne (k0 + 1) (k0 - 1) (by omega) (by omega) (by omega)
      rw [Walk.getVert_zero] at h1 h2; rw [Walk.getVert_length] at h3 h4
      dsimp only [F4]
      rw [Finset.card_insert_of_notMem (by simp [huw_ne, h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3, h4]),
          Finset.card_insert_of_notMem (by simp [h5]), Finset.card_singleton]
    have hcard := hf (S ∪ F4) hacyc
    rw [Finset.card_union_of_disjoint hdisj, hS_card, hF4_card] at hcard
    omega

  have hkill_one : ∀ {u0 w0 : V} (p : G.Walk u0 w0), p.IsPath → p.length = L →
      (u0 = C.u i₀ ∧ w0 = C.w i₀ ∨ u0 = C.w i₀ ∧ w0 = C.u i₀) →
      (∀ r : ℕ, r ≤ L → ∃ r' : ℕ, r' ≤ L ∧ p.getVert r = (C.p i₀).getVert r') →
      (∀ r' : ℕ, r' ≤ L → ∃ r : ℕ, r ≤ L ∧ (C.p i₀).getVert r' = p.getVert r) →
      (∃ ℓ : Fin m, i₀ ≠ ℓ ∧ G.Adj (C.u ℓ) (p.getVert 1)) →
      (∀ s ∈ S, ∀ r : ℕ, 2 ≤ r → r < L → ¬ G.Adj s (p.getVert r)) →
      (¬ G.Adj u0 (p.getVert 2)) →
      (∀ r : ℕ, 1 ≤ r → r < L → G.Adj w0 (p.getVert r)) →
      (∀ j : ℕ, 3 ≤ j → j < L → G.Adj u0 (p.getVert j) → False) → False := by
    intro u0 w0 p hp hpL huw_cases hp_eq hp_eq_inv _ hnoS_ge2 hnu2 hw_dom hno_u_ge3
    have hp_inj' : ∀ a b : ℕ, a ≤ L → b ≤ L → p.getVert a = p.getVert b → a = b := by
      intro a b ha hb heq
      have hnd := hp.support_nodup
      have hls : p.support.length = L + 1 := by rw [Walk.length_support, hpL]
      have hinj := List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨a, by omega⟩) (a₂ := ⟨b, by omega⟩)
        (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
              ← Walk.getVert_eq_support_getElem _ (by omega), heq])
      exact congrArg Fin.val hinj

    have hu0_no_K : ∀ r : ℕ, 2 ≤ r → r ≤ L → ¬ G.Adj u0 (p.getVert r) := by
      intro r hr2 hrL
      by_cases h2 : r = 2
      · subst h2; exact hnu2
      · by_cases hL_eq : r = L
        · subst hL_eq; rw [← hpL, Walk.getVert_length]
          rcases huw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huw_nadj
          · exact fun h => huw_nadj h.symm
        · exact hno_u_ge3 r (by omega) (by omega)
    let S' : Finset V := insert u0 S
    let K : Finset V := (Finset.Icc 2 L).image p.getVert
    have hu0_not_S : u0 ∉ S := fun h => by
      rcases huw_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hS_disj_p _ h 0 (Walk.getVert_zero _).symm
      · exact hS_disj_p _ h L (Walk.getVert_length _).symm
    have hS'_card : S'.card = m := by rw [Finset.card_insert_of_notMem hu0_not_S, hS_card]; omega
    have hS'_indep : G.IsIndepSet (S' : Set V) := by
      intro a ha b hb hab hadj
      have haE : a ∈ E := by
        rcases Finset.mem_insert.mp ha with rfl | h
        · rcases huw_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [h1, hE_eq_ins]; simp)
        · exact hS_sub_E h
      have hbE : b ∈ E := by
        rcases Finset.mem_insert.mp hb with rfl | h
        · rcases huw_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (rw [h1, hE_eq_ins]; simp)
        · exact hS_sub_E h
      exact hE_indep haE hbE hab hadj
    have hS'_disj_K : Disjoint S' K := by
      rw [Finset.disjoint_left]; intro v hv hK
      rcases Finset.mem_image.mp hK with ⟨r, hr, rfl⟩
      have hrI := Finset.mem_Icc.mp hr
      rcases Finset.mem_insert.mp hv with heq | hs
      · have := hp_inj' 0 r (by omega) hrI.2 (by rw [Walk.getVert_zero]; exact heq.symm)
        omega
      · obtain ⟨r', _, hr'⟩ := hp_eq r hrI.2
        exact hS_disj_p _ hs r' hr'
    have hS'_no_K : ∀ s ∈ S', ∀ v ∈ K, ¬ G.Adj s v := by
      intro s hs v hv
      rcases Finset.mem_image.mp hv with ⟨r, hr, rfl⟩
      have hrI := Finset.mem_Icc.mp hr
      rcases Finset.mem_insert.mp hs with rfl | hSm
      · exact hu0_no_K r hrI.1 hrI.2
      · by_cases hrL : r = L
        · subst hrL; rw [← hpL, Walk.getVert_length]
          rcases huw_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact (hS_no_uw s hSm).2
          · exact (hS_no_uw s hSm).1
        · exact hnoS_ge2 s hSm r hrI.1 (by omega)
    have hK_card : 3 ≤ K.card := by
      have : K.card = (Finset.Icc 2 L).card := Finset.card_image_of_injOn (fun a ha b hb heq =>
        hp_inj' a b (Finset.mem_Icc.mp ha).2 (Finset.mem_Icc.mp hb).2 heq)
      rw [this, Nat.card_Icc]; omega

    have hK_clique := clique_of_no_three_forest G hS'_indep hS'_disj_K hS'_no_K
      (by intro F hF; rw [hS'_card]; exact hf F hF) hK_card

    have hBK_le2 : (B ∩ K).card ≤ 2 := by
      by_contra hgt
      have h3 : 2 < (B ∩ K).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (B ∩ K).card)
      obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by rw [Finset.card_erase_of_mem ha]; omega : 1 < ((B ∩ K).erase a).card)
      have hba : b ≠ a := Finset.ne_of_mem_erase hb
      have hca : c ≠ a := Finset.ne_of_mem_erase hc
      have hbBK := Finset.mem_of_mem_erase hb
      have hcBK := Finset.mem_of_mem_erase hc
      exact bip_no_tri G hB hC0 hC1 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hbBK).1
        (Finset.mem_inter.mp hcBK).1
        (hK_clique a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hbBK).2 hba.symm)
        (hK_clique b (Finset.mem_inter.mp hbBK).2 c (Finset.mem_inter.mp hcBK).2 hbc)
        (hK_clique a (Finset.mem_inter.mp ha).2 c (Finset.mem_inter.mp hcBK).2 hca.symm)

    have hB_cov : B ⊆ insert (p.getVert 1) (S' ∪ (B ∩ K)) := by
      intro v hv
      obtain ⟨j, hj⟩ := C.cover v
      by_cases hji : j = i₀
      · subst hji
        obtain ⟨r', hr'_eq, hr'_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
        obtain ⟨r, hrL, hrr'⟩ := hp_eq_inv r' hr'_le
        have hex_p : ∃ r : ℕ, r ≤ L ∧ v = p.getVert r := ⟨r, hrL, hr'_eq.symm.trans hrr'⟩
        obtain ⟨r, hrL, rfl⟩ := hex_p
        by_cases hr0 : r = 0
        · apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
          rw [hr0, Walk.getVert_zero]; exact Finset.mem_insert_self _ _
        · by_cases hr1 : r = 1
          · rw [hr1]; exact Finset.mem_insert_self _ _
          · apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
            exact Finset.mem_inter.mpr ⟨hv, Finset.mem_image.mpr ⟨r, Finset.mem_Icc.mpr ⟨by omega, hrL⟩, rfl⟩⟩
      · apply Finset.mem_insert_of_mem; apply Finset.mem_union_left
        apply Finset.mem_insert_of_mem
        obtain ⟨r, hr, hle⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
        have hr0 : r = 0 := by have := hothers j hji; omega
        exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩,
          by rw [← hr, hr0, Walk.getVert_zero]⟩
    have hB_le : B.card ≤ m + 3 := by
      have h1 := Finset.card_le_card hB_cov
      have h2 := Finset.card_insert_le (p.getVert 1) (S' ∪ (B ∩ K))
      have h3 := Finset.card_union_le S' (B ∩ K)
      omega
    omega

  rcases hk_end with hk1 | hkL1
  · subst hk1
    have hnu2 : ¬ G.Adj (C.u i₀) ((C.p i₀).getVert 2) := hno_u_next 1 (by omega) (by omega) hk0_S
    have hw_dom : ∀ r : ℕ, 1 ≤ r → r < L → G.Adj (C.w i₀) ((C.p i₀).getVert r) := by
      intro r hr1 hrL
      by_cases h1 : r = 1
      · subst h1; exact ((hconsec 1 (by omega) (by omega)).resolve_left (fun h => hnu2 h.2)).1
      · by_cases h2 : r = 2
        · subst h2; exact ((hconsec 1 (by omega) (by omega)).resolve_left (fun h => hnu2 h.2)).2
        · by_contra hnw
          have hnoS_r : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert r) := by
            intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
            have := huniq r hr1 hrL ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
          have hnoS_2 : ∀ s ∈ S, ¬ G.Adj s ((C.p i₀).getVert 2) := by
            intro s hs hadj; rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
            have := huniq 2 (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
          let F4 : Finset V := {C.u i₀, C.w i₀, (C.p i₀).getVert 2, (C.p i₀).getVert r}
          have hF4_no : ∀ s ∈ S, ∀ v ∈ F4, ¬ G.Adj s v := by
            intro s hs v hv; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact (hS_no_uw s hs).1
            · exact (hS_no_uw s hs).2
            · exact hnoS_2 s hs
            · exact hnoS_r s hs
          have hacyc := isAcyclic_indep_union_p4 G hS_indep hF4_no huw_nadj hnu2 hnw
          have hdisj : Disjoint S F4 := by
            rw [Finset.disjoint_left]; intro s hs h4
            simp only [F4, Finset.mem_insert, Finset.mem_singleton] at h4
            rcases h4 with rfl | rfl | rfl | rfl
            · exact hS_disj_p _ hs 0 (Walk.getVert_zero _).symm
            · exact hS_disj_p _ hs L (Walk.getVert_length _).symm
            · exact hS_disj_p _ hs 2 rfl
            · exact hS_disj_p _ hs r rfl
          have hF4_card : F4.card = 4 := by
            have hne : ∀ x y : ℕ, x ≤ L → y ≤ L → x ≠ y → (C.p i₀).getVert x ≠ (C.p i₀).getVert y :=
              fun x y hx hy hxy h => hxy (hp_inj x y hx hy h)
            have h_02 := hne 0 2 (by omega) (by omega) (by omega)
            have h_0r := hne 0 r (by omega) (by omega) (by omega)
            have h_L2 := hne L 2 (by omega) (by omega) (by omega)
            have h_Lr := hne L r (by omega) (by omega) (by omega)
            have h_2r := hne 2 r (by omega) (by omega) (by omega)
            rw [Walk.getVert_zero] at h_02 h_0r; rw [Walk.getVert_length] at h_L2 h_Lr
            dsimp only [F4]
            rw [Finset.card_insert_of_notMem (by simp [huw_ne, h_02, h_0r]),
                Finset.card_insert_of_notMem (by simp [h_L2, h_Lr]),
                Finset.card_insert_of_notMem (by simp [h_2r]), Finset.card_singleton]
          have hcard := hf (S ∪ F4) hacyc
          rw [Finset.card_union_of_disjoint hdisj, hS_card, hF4_card] at hcard
          omega
    obtain ⟨ℓ1, hℓ1_ne, hℓ1_adj⟩ := hk0_S
    exact hkill_one (C.p i₀) (C.hp i₀) rfl (Or.inl ⟨rfl, rfl⟩)
      (fun r hr => ⟨r, hr, rfl⟩) (fun r' hr' => ⟨r', hr', rfl⟩) ⟨ℓ1, hℓ1_ne, hℓ1_adj⟩
      (fun s hs r hr2 hrL hadj => by
        rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
        have := huniq r (by omega) hrL ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega)
      hnu2 hw_dom
      (fun j hj3 hjL huj => r1_k1_merge_of_u0_adj G hm C hmin hℓ1_ne (hothers ℓ1 hℓ1_ne.symm)
        hL_ge4 hℓ1_adj hw_dom hj3 hjL huj)
  · subst hkL1
    have hnw : ¬ G.Adj (C.w i₀) ((C.p i₀).getVert (L - 2)) :=
      by simpa [show L - 1 - 1 = L - 2 by omega] using hno_w_prev (L - 1) (by omega) (by omega) hk0_S
    let pr := (C.p i₀).reverse
    have hpr_len : pr.length = L := by rw [Walk.length_reverse]
    have hpr_get : ∀ r : ℕ, r ≤ L → pr.getVert r = (C.p i₀).getVert (L - r) := by
      intro r hr; rw [Walk.getVert_reverse]
    have hnu2 : ¬ G.Adj (C.w i₀) (pr.getVert 2) := by rw [hpr_get 2 (by omega)]; exact hnw
    have hconsec_r : ∀ k : ℕ, 1 ≤ k → k + 2 ≤ L →
        (G.Adj (C.w i₀) (pr.getVert k) ∧ G.Adj (C.w i₀) (pr.getVert (k + 1))) ∨
        (G.Adj (C.u i₀) (pr.getVert k) ∧ G.Adj (C.u i₀) (pr.getVert (k + 1))) := by
      intro k hk1 hk2
      rw [hpr_get k (by omega), hpr_get (k + 1) (by omega),
          show L - k = (L - (k + 1)) + 1 by omega]
      rcases hconsec (L - (k + 1)) (by omega) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    have hu_dom : ∀ r : ℕ, 1 ≤ r → r < L → G.Adj (C.u i₀) (pr.getVert r) := by
      intro r hr1 hrL
      by_cases h1 : r = 1
      · subst h1; exact ((hconsec_r 1 (by omega) (by omega)).resolve_left (fun h => hnu2 h.2)).1
      · by_cases h2 : r = 2
        · subst h2; exact ((hconsec_r 1 (by omega) (by omega)).resolve_left (fun h => hnu2 h.2)).2
        · by_contra hnu_r
          have hnoS_r : ∀ s ∈ S, ¬ G.Adj s (pr.getVert r) := by
            intro s hs hadj; rw [hpr_get r (by omega)] at hadj
            rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
            have := huniq (L - r) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
          have hnoS_2 : ∀ s ∈ S, ¬ G.Adj s (pr.getVert 2) := by
            intro s hs hadj; rw [hpr_get 2 (by omega)] at hadj
            rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
            have := huniq (L - 2) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega
          let F4 : Finset V := {C.w i₀, C.u i₀, pr.getVert 2, pr.getVert r}
          have hF4_no : ∀ s ∈ S, ∀ v ∈ F4, ¬ G.Adj s v := by
            intro s hs v hv; simp only [F4, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact (hS_no_uw s hs).2
            · exact (hS_no_uw s hs).1
            · exact hnoS_2 s hs
            · exact hnoS_r s hs
          have hacyc := isAcyclic_indep_union_p4 G hS_indep hF4_no (fun h => huw_nadj h.symm) hnu2 hnu_r
          have hdisj : Disjoint S F4 := by
            rw [Finset.disjoint_left]; intro s hs h4
            simp only [F4, Finset.mem_insert, Finset.mem_singleton] at h4
            rcases h4 with rfl | rfl | rfl | rfl
            · exact hS_disj_p _ hs L (Walk.getVert_length _).symm
            · exact hS_disj_p _ hs 0 (Walk.getVert_zero _).symm
            · rw [hpr_get 2 (by omega)] at *; exact hS_disj_p _ hs (L - 2) rfl
            · rw [hpr_get r (by omega)] at *; exact hS_disj_p _ hs (L - r) rfl
          have hF4_card : F4.card = 4 := by
            have hne : ∀ x y : ℕ, x ≤ L → y ≤ L → x ≠ y → (C.p i₀).getVert x ≠ (C.p i₀).getVert y :=
              fun x y hx hy hxy h => hxy (hp_inj x y hx hy h)
            dsimp only [F4]
            rw [hpr_get 2 (by omega), hpr_get r (by omega)]
            have h_L2 := hne L (L - 2) (by omega) (by omega) (by omega)
            have h_Lr := hne L (L - r) (by omega) (by omega) (by omega)
            have h_02 := hne 0 (L - 2) (by omega) (by omega) (by omega)
            have h_0r := hne 0 (L - r) (by omega) (by omega) (by omega)
            have h_2r := hne (L - 2) (L - r) (by omega) (by omega) (by omega)
            rw [Walk.getVert_length] at h_L2 h_Lr; rw [Walk.getVert_zero] at h_02 h_0r
            rw [Finset.card_insert_of_notMem (by simp [huw_ne.symm, h_L2, h_Lr]),
                Finset.card_insert_of_notMem (by simp [h_02, h_0r]),
                Finset.card_insert_of_notMem (by simp [h_2r]), Finset.card_singleton]
          have hcard := hf (S ∪ F4) hacyc
          rw [Finset.card_union_of_disjoint hdisj, hS_card, hF4_card] at hcard
          omega
    obtain ⟨ℓ1, hℓ1_ne, hℓ1_adj⟩ := hk0_S

    have hkill_rev : ∀ j : ℕ, 3 ≤ j → j < L → G.Adj (C.w i₀) (pr.getVert j) → False := by
      intro j hj3 hjL hwj
      let u' : Fin m → V := fun i => if i = i₀ then C.w i₀ else C.u i
      let w' : Fin m → V := fun i => if i = i₀ then C.u i₀ else C.w i
      let p' : ∀ i : Fin m, G.Walk (u' i) (w' i) := fun i =>
        if h : i = i₀ then (C.p i₀).reverse.copy (by simp [u', h]) (by simp [w', h])
        else (C.p i).copy (by simp [u', h]) (by simp [w', h])
      have hp'_supp : ∀ i, (p' i).support.toFinset = (C.p i).support.toFinset := by
        intro i; dsimp only [p']; split_ifs with h
        · subst h; simp [Walk.support_copy, Walk.support_reverse]
        · simp [Walk.support_copy]
      let C' : FullPathCover G m := ⟨u', w', p',
        fun i => by dsimp only [p']; split_ifs with h; rw [Walk.isPath_def, Walk.support_copy]; exact (C.hp i₀).reverse.support_nodup; rw [Walk.isPath_def, Walk.support_copy]; exact (C.hp i).support_nodup,
        fun i j hne => by rw [hp'_supp i, hp'_supp j]; exact C.disj i j hne,
        fun v => by obtain ⟨i, hi⟩ := C.cover v; exact ⟨i, by rwa [hp'_supp i]⟩⟩
      have hC'_get : ∀ r : ℕ, (C'.p i₀).getVert r = pr.getVert r := by
        intro r; dsimp only [C', p']; rw [dite_eq_left rfl]; simp [pr, Walk.getVert_copy]
      have hC'_len : (C'.p i₀).length = L := by
        dsimp only [C', p']; rw [dite_eq_left rfl]; simp [Walk.length_copy, Walk.length_reverse, L]
      have hu'_ℓ : C'.u ℓ1 = C.u ℓ1 := by dsimp only [C', u']; rw [ite_eq_right hℓ1_ne.symm]
      have hu'_i : C'.u i₀ = C.w i₀ := by dsimp only [C', u']; rw [ite_eq_left rfl]
      have hw'_i : C'.w i₀ = C.u i₀ := by dsimp only [C', w']; rw [ite_eq_left rfl]
      have hℓ_len0 : (C'.p ℓ1).length = 0 := by
        dsimp only [C', p']; rw [dite_eq_right hℓ1_ne.symm]; simp [Walk.length_copy, hothers ℓ1 hℓ1_ne.symm]
      have hget_1 : (C'.p i₀).getVert 1 = (C.p i₀).getVert (L - 1) := by
        rw [hC'_get 1, hpr_get 1 (by omega)]
      have hget_j : (C'.p i₀).getVert j = pr.getVert j := hC'_get j
      exact r1_k1_merge_of_u0_adj G hm C' hmin hℓ1_ne hℓ_len0 (by rw [hC'_len]; exact hL_ge4)
        (by rw [hu'_ℓ, hget_1]; exact hℓ1_adj)
        (by intro r hr1 hrL; rw [hC'_get r]; dsimp only [C', w']; rw [ite_eq_left rfl]; exact hu_dom r hr1 (by omega))
        hj3 (by omega) (by rw [hget_j]; dsimp only [C', u']; rw [ite_eq_left rfl]; exact hwj)
    exact hkill_one pr (C.hp i₀).reverse hpr_len (Or.inr ⟨rfl, rfl⟩)
      (fun r hr => ⟨L - r, by omega, hpr_get r hr⟩)
      (fun r' hr' => ⟨L - r', by omega, by rw [hpr_get (L - r') (by omega), show L - (L - r') = r' by omega]⟩)
      ⟨ℓ1, hℓ1_ne, by rw [hpr_get 1 (by omega)]; exact hℓ1_adj⟩
      (fun s hs r hr2 hrL hadj => by
        rw [hpr_get r (by omega)] at hadj
        rcases Finset.mem_image.mp hs with ⟨ℓ, hℓ, rfl⟩
        have := huniq (L - r) (by omega) (by omega) ⟨ℓ, (Finset.mem_erase.mp hℓ).1.symm, hadj⟩; omega)
      hnu2 hu_dom hkill_rev

end ForestCoverBipartiteR1Close

namespace ForestCover
open ForestCoverBipartiteR1Reduction
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The one-long-path normalization and its structural consequence together. -/
theorem near_equality (hc : G.Connected) {m : ℕ} (hm : 2 ≤ m)
    (C : FullPathCover G m) (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ m + 2)
    {A B : Finset V} (iA : G.IsIndepSet (A : Set V)) (iB : G.IsIndepSet (B : Set V)) :
    (A ∪ B).card ≤ m + 3 := by
  obtain ⟨D, j, hj, hrest⟩ := exists_min_cover_one_long G hc hm C hmin hf
  obtain ⟨he, hi⟩ := one_long_ends_indep_card G hc hm D hmin hj hrest
  have step := fun k h h' =>
    ForestCoverBipartiteR1Struct.r1_consec_common_end_neighbor
      G hm D hmin hf hrest (endsSet G D) rfl he hi (k := k) h h'
  by_contra! h
  exact ForestCoverBipartiteR1Close.r1_no_bip_ge_m_add_four
    G hc hm D hmin hf hrest (endsSet G D) rfl he hi step rfl iA iB h

end ForestCover
