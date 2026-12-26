-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.R1Reduction

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteR1Struct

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
      if e k = i then (C.p i).support.toFinset ∪ (C.p j).support.toFinset
      else (C.p (e k)).support.toFinset := by
    intro k; dsimp only [p']; split_ifs with h
    · rw [Walk.support_copy, hsupp]
    · rw [Walk.support_copy]
  refine ⟨⟨u', w', p', ?_, ?_, ?_⟩, trivial⟩
  · intro k; dsimp only [p']; split_ifs with h
    · rw [Walk.isPath_def, Walk.support_copy]; exact hq.support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]; exact (C.hp (e k)).support_nodup
  · intro x y hxy
    have hne : e x ≠ e y := fun heq => hxy (he_inj heq)
    rw [hp'_supp x, hp'_supp y]
    by_cases hx : e x = i <;> by_cases hy : e y = i
    · exact absurd (hx.trans hy.symm) hne
    · rw [ite_eq_left hx, ite_eq_right hy]
      exact Finset.disjoint_union_left.mpr
        ⟨C.disj i (e y) (by rw [← hx]; exact hne), C.disj j (e y) (he_ne_j y).symm⟩
    · rw [ite_eq_right hx, ite_eq_left hy]
      exact Finset.disjoint_union_right.mpr
        ⟨C.disj (e x) i (by rw [← hy]; exact hne), C.disj (e x) j (he_ne_j x)⟩
    · rw [ite_eq_right hx, ite_eq_right hy]
      exact C.disj (e x) (e y) hne
  · intro v
    obtain ⟨t, ht⟩ := C.cover v
    by_cases htj : t = j
    · subst htj
      obtain ⟨k, hk⟩ := he_surj i hij
      refine ⟨k, ?_⟩; rw [hp'_supp k, ite_eq_left hk]; exact Finset.mem_union_right _ ht
    · obtain ⟨k, hk⟩ := he_surj t htj
      refine ⟨k, ?_⟩; rw [hp'_supp k]; split_ifs with h
      · exact Finset.mem_union_left _ (by rwa [← hk, h] at ht)
      · rwa [hk]

lemma merge_three_to_two {m : ℕ} (_hm : 3 ≤ m) (C : FullPathCover G m)
    {i j r : Fin m} (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r)
    {a1 b1 a2 b2 : V} (q1 : G.Walk a1 b1) (hq1 : q1.IsPath)
    (q2 : G.Walk a2 b2) (hq2 : q2.IsPath)
    (hdisj12 : Disjoint q1.support.toFinset q2.support.toFinset)
    (hunion : q1.support.toFinset ∪ q2.support.toFinset =
      (C.p i).support.toFinset ∪ (C.p j).support.toFinset ∪ (C.p r).support.toFinset) :
    ∃ _C' : FullPathCover G (m - 1), True := by
  let e : Fin (m - 1) → Fin m := fun k =>
    if h : k.val < r.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  have he_ne_r : ∀ k : Fin (m - 1), e k ≠ r := by
    intro k; dsimp only [e]; split_ifs with h
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  have he_inj : Function.Injective e := by
    intro x y hxy; dsimp only [e] at hxy
    split_ifs at hxy with hx hy <;> have := congrArg Fin.val hxy <;> dsimp at this <;> apply Fin.ext <;> omega
  have he_surj : ∀ t : Fin m, t ≠ r → ∃ k : Fin (m - 1), e k = t := by
    intro t ht
    by_cases hlt : t.val < r.val
    · refine ⟨⟨t.val, by omega⟩, ?_⟩; dsimp only [e]; rw [dite_eq_left hlt]
    · have hgt : r.val < t.val := by by_contra h; exact ht (Fin.ext (by omega))
      refine ⟨⟨t.val - 1, by omega⟩, ?_⟩; dsimp only [e]
      rw [dite_eq_right (by omega)]; apply Fin.ext; dsimp; omega
  let u' : Fin (m - 1) → V := fun k =>
    if e k = i then a1 else if e k = j then a2 else C.u (e k)
  let w' : Fin (m - 1) → V := fun k =>
    if e k = i then b1 else if e k = j then b2 else C.w (e k)
  let p' : ∀ k : Fin (m - 1), G.Walk (u' k) (w' k) := fun k =>
    if h1 : e k = i then q1.copy (by simp [u', h1]) (by simp [w', h1])
    else if h2 : e k = j then q2.copy (by simp [u', h2, hij.symm]) (by simp [w', h2, hij.symm])
    else (C.p (e k)).copy (by simp [u', h1, h2]) (by simp [w', h1, h2])
  have hp'_supp : ∀ k, (p' k).support.toFinset =
      if e k = i then q1.support.toFinset
      else if e k = j then q2.support.toFinset
      else (C.p (e k)).support.toFinset := by
    intro k; dsimp only [p']
    by_cases h1 : e k = i
    · rw [dite_eq_left h1, Walk.support_copy, ite_eq_left h1]
    · by_cases h2 : e k = j
      · rw [dite_eq_right h1, dite_eq_left h2, Walk.support_copy, ite_eq_right h1, ite_eq_left h2]
      · rw [dite_eq_right h1, dite_eq_right h2, Walk.support_copy, ite_eq_right h1, ite_eq_right h2]
  have hsub : ∀ t : Fin m, t ≠ i → t ≠ j → t ≠ r →
      Disjoint q1.support.toFinset (C.p t).support.toFinset ∧
      Disjoint q2.support.toFinset (C.p t).support.toFinset := by
    intro t hti htj htr
    have hU : Disjoint (q1.support.toFinset ∪ q2.support.toFinset) (C.p t).support.toFinset := by
      rw [hunion]
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨C.disj i t hti.symm, C.disj j t htj.symm⟩,
         C.disj r t htr.symm⟩
    exact Finset.disjoint_union_left.mp hU
  refine ⟨⟨u', w', p', ?_, ?_, ?_⟩, trivial⟩
  · intro k; dsimp only [p']
    by_cases h1 : e k = i
    · rw [dite_eq_left h1, Walk.isPath_def, Walk.support_copy]; exact hq1.support_nodup
    · by_cases h2 : e k = j
      · rw [dite_eq_right h1, dite_eq_left h2, Walk.isPath_def, Walk.support_copy]; exact hq2.support_nodup
      · rw [dite_eq_right h1, dite_eq_right h2, Walk.isPath_def, Walk.support_copy]; exact (C.hp (e k)).support_nodup
  · intro x y hxy
    have hne : e x ≠ e y := fun heq => hxy (he_inj heq)
    rw [hp'_supp x, hp'_supp y]
    by_cases hx1 : e x = i
    · rw [ite_eq_left hx1]
      by_cases hy1 : e y = i
      · exact absurd (hx1.trans hy1.symm) hne
      · rw [ite_eq_right hy1]
        by_cases hy2 : e y = j
        · rw [ite_eq_left hy2]; exact hdisj12
        · rw [ite_eq_right hy2]; exact (hsub (e y) hy1 hy2 (he_ne_r y)).1
    · rw [ite_eq_right hx1]
      by_cases hx2 : e x = j
      · rw [ite_eq_left hx2]
        by_cases hy1 : e y = i
        · rw [ite_eq_left hy1]; exact hdisj12.symm
        · rw [ite_eq_right hy1]
          by_cases hy2 : e y = j
          · exact absurd (hx2.trans hy2.symm) hne
          · rw [ite_eq_right hy2]; exact (hsub (e y) hy1 hy2 (he_ne_r y)).2
      · rw [ite_eq_right hx2]
        by_cases hy1 : e y = i
        · rw [ite_eq_left hy1]; exact (hsub (e x) hx1 hx2 (he_ne_r x)).1.symm
        · rw [ite_eq_right hy1]
          by_cases hy2 : e y = j
          · rw [ite_eq_left hy2]; exact (hsub (e x) hx1 hx2 (he_ne_r x)).2.symm
          · rw [ite_eq_right hy2]; exact C.disj (e x) (e y) hne
  · intro v
    obtain ⟨t, ht⟩ := C.cover v
    by_cases hti : t = i
    · subst hti
      have hv : v ∈ q1.support.toFinset ∪ q2.support.toFinset := by
        rw [hunion]; exact Finset.mem_union_left _ (Finset.mem_union_left _ ht)
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨k, hk⟩ := he_surj t hir
        exact ⟨k, by rw [hp'_supp k, ite_eq_left hk]; exact hv1⟩
      · obtain ⟨k, hk⟩ := he_surj j hjr
        exact ⟨k, by rw [hp'_supp k, ite_eq_right (hk.symm ▸ hij.symm), ite_eq_left hk]; exact hv2⟩
    · by_cases htj : t = j
      · subst htj
        have hv : v ∈ q1.support.toFinset ∪ q2.support.toFinset := by
          rw [hunion]; exact Finset.mem_union_left _ (Finset.mem_union_right _ ht)
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨k, hk⟩ := he_surj i hir
          exact ⟨k, by rw [hp'_supp k, ite_eq_left hk]; exact hv1⟩
        · obtain ⟨k, hk⟩ := he_surj t hjr
          exact ⟨k, by rw [hp'_supp k, ite_eq_right (hk.symm ▸ hij.symm), ite_eq_left hk]; exact hv2⟩
      · by_cases htr : t = r
        · subst htr
          have hv : v ∈ q1.support.toFinset ∪ q2.support.toFinset := by
            rw [hunion]; exact Finset.mem_union_right _ ht
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · obtain ⟨k, hk⟩ := he_surj i hir
            exact ⟨k, by rw [hp'_supp k, ite_eq_left hk]; exact hv1⟩
          · obtain ⟨k, hk⟩ := he_surj j hjr
            exact ⟨k, by rw [hp'_supp k, ite_eq_right (hk.symm ▸ hij.symm), ite_eq_left hk]; exact hv2⟩
        · obtain ⟨k, hk⟩ := he_surj t htr
          exact ⟨k, by rw [hp'_supp k, ite_eq_right (hk.symm ▸ hti), ite_eq_right (hk.symm ▸ htj), hk]; exact ht⟩

lemma mem_support_len_zero {m : ℕ} (C : FullPathCover G m) {i : Fin m}
    (h0 : (C.p i).length = 0) {v : V} (hv : v ∈ (C.p i).support.toFinset) :
    v = C.u i := by
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
  have hk0 : k = 0 := by omega
  subst hk0; rw [Walk.getVert_zero] at hk_eq; exact hk_eq.symm

lemma singleton_support_eq {m : ℕ} (C : FullPathCover G m) {i : Fin m}
    (h0 : (C.p i).length = 0) :
    (C.p i).support.toFinset = {C.u i} := by
  ext v; simp only [Finset.mem_singleton]
  exact ⟨mem_support_len_zero G C h0, fun h => by
    subst h; exact List.mem_toFinset.mpr (Walk.start_mem_support _)⟩

theorem r1_no_singleton_both_adj {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i ℓ : Fin m} (hiℓ : i ≠ ℓ) (hℓ0 : (C.p ℓ).length = 0)
    {k : ℕ} (hk : k + 1 ≤ (C.p i).length)
    (hadj_l : G.Adj ((C.p i).getVert k) (C.u ℓ))
    (hadj_r : G.Adj (C.u ℓ) ((C.p i).getVert (k + 1))) : False := by
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G (C.p i) hk
  let q : G.Walk (C.u i) (C.w i) := pref.append (Walk.cons hadj_l (Walk.cons hadj_r suff))
  have hnd_p : (pref.support ++ suff.support).Nodup := by
    have hsp := (C.hp i).support_nodup
    have hseq := congrArg Walk.support hspec
    rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
    rwa [← hseq]
  have hpref_nd : pref.support.Nodup := (List.nodup_append.mp hnd_p).1
  have hsuff_nd : suff.support.Nodup := (List.nodup_append.mp hnd_p).2.1
  have hps_disj : ∀ x ∈ pref.support, ∀ y ∈ suff.support, x ≠ y := (List.nodup_append.mp hnd_p).2.2
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def]
    have hsq : q.support = pref.support ++ C.u ℓ :: suff.support := by
      simp [q, Walk.support_append, Walk.support_cons]
    rw [hsq, List.nodup_append]
    refine ⟨hpref_nd, List.nodup_cons.mpr ⟨?_, hsuff_nd⟩, fun x hx y hy hxy => ?_⟩
    · intro hmem
      have h1 : C.u ℓ ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (by
        have hseq := congrArg Walk.support hspec
        rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
        rw [hseq, List.mem_append]; exact Or.inr hmem)
      exact Finset.disjoint_left.mp (C.disj i ℓ hiℓ) h1
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
    · subst hxy
      rcases List.mem_cons.mp hy with rfl | hys
      · have h1 : _ ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (by
          have hseq := congrArg Walk.support hspec
          rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
          rw [hseq, List.mem_append]; exact Or.inl hx)
        exact Finset.disjoint_left.mp (C.disj i ℓ hiℓ) h1
          (List.mem_toFinset.mpr (Walk.start_mem_support _))
      · exact hps_disj _ hx _ hys rfl
  have hq_supp : q.support.toFinset = (C.p i).support.toFinset ∪ (C.p ℓ).support.toFinset := by
    rw [singleton_support_eq G C hℓ0]
    ext v
    have hseq := congrArg Walk.support hspec
    rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
    have hsq : q.support = pref.support ++ C.u ℓ :: suff.support := by
      simp [q, Walk.support_append, Walk.support_cons]
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton, hsq, hseq,
      List.mem_append, List.mem_cons]
    constructor
    · rintro (h | rfl | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | rfl)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl rfl)
  exact hmin (merge_via_path G hm C hiℓ q hq_path hq_supp)

theorem r1_no_distinct_singletons_consec {m : ℕ} (hm : 3 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i ℓ₁ ℓ₂ : Fin m} (hi1 : i ≠ ℓ₁) (hi2 : i ≠ ℓ₂) (h12 : ℓ₁ ≠ ℓ₂)
    (hℓ₁0 : (C.p ℓ₁).length = 0) (hℓ₂0 : (C.p ℓ₂).length = 0)
    {k : ℕ} (hk : k + 1 ≤ (C.p i).length)
    (hadj_1 : G.Adj ((C.p i).getVert k) (C.u ℓ₁))
    (hadj_2 : G.Adj (C.u ℓ₂) ((C.p i).getVert (k + 1))) : False := by
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G (C.p i) hk
  let q1 : G.Walk (C.u i) (C.u ℓ₁) := pref.append (Walk.cons hadj_1 Walk.nil)
  let q2 : G.Walk (C.u ℓ₂) (C.w i) := Walk.cons hadj_2 suff
  have hseq := congrArg Walk.support hspec
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
  have hnd_p : (pref.support ++ suff.support).Nodup := hseq ▸ (C.hp i).support_nodup
  have hpref_nd : pref.support.Nodup := (List.nodup_append.mp hnd_p).1
  have hsuff_nd : suff.support.Nodup := (List.nodup_append.mp hnd_p).2.1
  have hps_disj : ∀ x ∈ pref.support, ∀ y ∈ suff.support, x ≠ y := (List.nodup_append.mp hnd_p).2.2
  have hq1_s : q1.support = pref.support ++ [C.u ℓ₁] := by
    simp [q1, Walk.support_append, Walk.support_cons]
  have hq2_s : q2.support = C.u ℓ₂ :: suff.support := rfl
  have hmem_pi_l : ∀ x ∈ pref.support, x ∈ (C.p i).support.toFinset := fun x hx =>
    List.mem_toFinset.mpr (by rw [hseq, List.mem_append]; exact Or.inl hx)
  have hmem_pi_r : ∀ x ∈ suff.support, x ∈ (C.p i).support.toFinset := fun x hx =>
    List.mem_toFinset.mpr (by rw [hseq, List.mem_append]; exact Or.inr hx)
  have hq1_path : q1.IsPath := by
    rw [Walk.isPath_def, hq1_s, List.nodup_append]
    refine ⟨hpref_nd, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy
    exact Finset.disjoint_left.mp (C.disj i ℓ₁ hi1) (hmem_pi_l _ hx)
      (List.mem_toFinset.mpr (Walk.start_mem_support _))
  have hq2_path : q2.IsPath := by
    rw [Walk.isPath_def, hq2_s, List.nodup_cons]
    refine ⟨?_, hsuff_nd⟩
    intro hmem
    exact Finset.disjoint_left.mp (C.disj i ℓ₂ hi2) (hmem_pi_r _ hmem)
      (List.mem_toFinset.mpr (Walk.start_mem_support _))
  have hdisj12 : Disjoint q1.support.toFinset q2.support.toFinset := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [List.mem_toFinset, hq1_s, List.mem_append, List.mem_singleton] at hv1
    rw [List.mem_toFinset, hq2_s, List.mem_cons] at hv2
    rcases hv1 with h1 | rfl <;> rcases hv2 with h2 | h2
    · exact Finset.disjoint_left.mp (C.disj i ℓ₂ hi2) (hmem_pi_l v h1)
        (by rw [h2]; exact List.mem_toFinset.mpr (Walk.start_mem_support _))
    · exact hps_disj v h1 v h2 rfl
    · exact Finset.disjoint_left.mp (C.disj ℓ₁ ℓ₂ h12)
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
        (by rw [h2]; exact List.mem_toFinset.mpr (Walk.start_mem_support _))
    · exact Finset.disjoint_left.mp (C.disj i ℓ₁ hi1) (hmem_pi_r _ h2)
        (List.mem_toFinset.mpr (Walk.start_mem_support _))
  have hunion : q1.support.toFinset ∪ q2.support.toFinset =
      (C.p i).support.toFinset ∪ (C.p ℓ₁).support.toFinset ∪ (C.p ℓ₂).support.toFinset := by
    rw [singleton_support_eq G C hℓ₁0, singleton_support_eq G C hℓ₂0]
    ext v
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton,
      hq1_s, hq2_s, hseq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ((h | rfl) | (rfl | h))
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl
      · exact Or.inl (Or.inl (Or.inr h))
    · rintro (((h | h) | rfl) | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  exact hmin (merge_three_to_two G hm C hi1 hi2 h12 q1 hq1_path q2 hq2_path hdisj12 hunion)

lemma common_neighbor_of_adj_not_acyclic {E : Finset V} {x y : V}
    (hE : G.IsIndepSet (E : Set V))
    (hx : x ∉ E) (hy : y ∉ E) (hxy : G.Adj x y)
    (hcyc : ¬ (G.induce ((insert x (insert y E) : Finset V) : Set V)).IsAcyclic) :
    ∃ e ∈ E, G.Adj e x ∧ G.Adj e y := by
  by_contra hno
  push Not at hno
  apply hcyc
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hclen : c.support.length = c.length + 1 := Walk.length_support c

  have hdeg_E : ∀ e ∈ E, ∀ a ∈ insert x (insert y E), ∀ b ∈ insert x (insert y E),
      G.Adj e a → G.Adj e b → a = b := by
    intro e he a ha b hb hea heb
    have ha_xy : a = x ∨ a = y := by
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | rfl | haE
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hea (hE he haE (fun h => G.loopless.irrefl _ (h ▸ hea)))
    have hb_xy : b = x ∨ b = y := by
      simp only [Finset.mem_insert] at hb
      rcases hb with rfl | rfl | hbE
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd heb (hE he hbE (fun h => G.loopless.irrefl _ (h ▸ heb)))
    rcases ha_xy with rfl | rfl <;> rcases hb_xy with rfl | rfl
    · rfl
    · exact absurd heb (hno e he hea)
    · exact absurd hea (hno e he heb)
    · rfl

  have hhas_E : ∃ j : ℕ, j < c.length ∧ (c.getVert j).val ∈ E := by
    by_contra hnone
    push Not at hnone
    have hmem_xy : ∀ j : ℕ, j < c.length → (c.getVert j).val = x ∨ (c.getVert j).val = y := by
      intro j hj
      have hm := (c.getVert j).property
      simp only [Finset.mem_coe, Finset.mem_insert] at hm
      rcases hm with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h (hnone j hj)
    have h0 := hmem_xy 0 (by omega)
    have h1 := hmem_xy 1 (by omega)
    have h2 := hmem_xy 2 (by omega)
    have hne : ∀ a b : ℕ, a < c.length → b < c.length → a ≠ b → c.getVert a ≠ c.getVert b := by
      intro a b ha hb hab heq
      have hidx : ∀ t : ℕ, (ht : t < c.length) →
          c.support.tail[(t + c.length - 1) % c.length]'(by
            rw [List.length_tail, hclen]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)) = c.getVert t := by
        intro t ht
        have htl : c.support.tail.length = c.length := by rw [List.length_tail, hclen]; omega
        by_cases ht0 : t = 0
        · subst ht0
          simp only [show (0 + c.length - 1) % c.length = c.length - 1 by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
          rw [show c.support.tail[c.length - 1]'(by omega) = c.support[c.length]'(by omega) by
            simp [List.getElem_tail, show c.length - 1 + 1 = c.length by omega]]
          rw [← Walk.getVert_eq_support_getElem c (le_refl _), Walk.getVert_length]
          exact (Walk.getVert_zero c).symm
        · simp only [show (t + c.length - 1) % c.length = t - 1 by
            rw [show t + c.length - 1 = (t - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]]
          rw [show c.support.tail[t - 1]'(by omega) = c.support[t]'(by omega) by
            simp [List.getElem_tail, show t - 1 + 1 = t by omega]]
          exact (Walk.getVert_eq_support_getElem c (by omega)).symm
      have hlt_mod : ∀ u : ℕ, (u + c.length - 1) % c.length < c.support.tail.length := fun u => by
        rw [List.length_tail, hclen]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨(a + c.length - 1) % c.length, hlt_mod a⟩)
        (a₂ := ⟨(b + c.length - 1) % c.length, hlt_mod b⟩)
        (by dsimp; rw [hidx a ha, hidx b hb, heq])
      have hmod : (a + c.length - 1) % c.length = (b + c.length - 1) % c.length := congrArg Fin.val hinj
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · exact hab (ha0.trans hb0.symm)
      · subst ha0
        rw [show (0 + c.length - 1) % c.length = c.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)],
            show (b + c.length - 1) % c.length = b - 1 by
              rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod
        omega
      · subst hb0
        rw [show (0 + c.length - 1) % c.length = c.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)],
            show (a + c.length - 1) % c.length = a - 1 by
              rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod
        omega
      · rw [show (a + c.length - 1) % c.length = a - 1 by
              rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
            show (b + c.length - 1) % c.length = b - 1 by
              rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at hmod
        omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hne 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h1.symm))
    · exact hne 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h1.symm))
    · exact hne 0 2 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h2.symm))
    · exact hne 1 2 (by omega) (by omega) (by omega) (Subtype.ext (h1.trans h2.symm))
    · exact hne 1 2 (by omega) (by omega) (by omega) (Subtype.ext (h1.trans h2.symm))
    · exact hne 0 2 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h2.symm))
    · exact hne 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h1.symm))
    · exact hne 0 1 (by omega) (by omega) (by omega) (Subtype.ext (h0.trans h1.symm))
  obtain ⟨j, hj_lt, hj_E⟩ := hhas_E

  let jp : ℕ := (j + 1) % c.length
  let jm : ℕ := (j + c.length - 1) % c.length
  have hadj_p : G.Adj (c.getVert j).val (c.getVert jp).val := by
    by_cases hlast : j + 1 = c.length
    · have : jp = 0 := by dsimp [jp]; rw [hlast, Nat.mod_self]
      rw [this]
      have h := c.adj_getVert_succ (i := j) hj_lt
      rw [hlast, Walk.getVert_length] at h
      have hz : c.getVert 0 = v := Walk.getVert_zero c
      change G.Adj (c.getVert j).val (c.getVert 0).val
      rw [hz]; exact h
    · have : jp = j + 1 := by dsimp [jp]; exact Nat.mod_eq_of_lt (by omega)
      rw [this]; exact c.adj_getVert_succ (i := j) hj_lt
  have hadj_m : G.Adj (c.getVert j).val (c.getVert jm).val := by
    by_cases hj0 : j = 0
    · subst hj0
      have : jm = c.length - 1 := by dsimp [jm]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      have h := c.adj_getVert_succ (i := c.length - 1) (by omega)
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length] at h
      have hz : c.getVert 0 = v := Walk.getVert_zero c
      change G.Adj (c.getVert 0).val (c.getVert (c.length - 1)).val
      rw [hz]; exact h.symm
    · have : jm = j - 1 := by
        dsimp [jm]; rw [show j + c.length - 1 = (j - 1) + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this]
      have h := c.adj_getVert_succ (i := j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h
      exact h.symm
  have heq_nb : c.getVert jp = c.getVert jm :=
    Subtype.ext (hdeg_E _ hj_E _ (c.getVert jp).property _ (c.getVert jm).property hadj_p hadj_m)

  have hget_tail : ∀ t : ℕ, t < c.length →
      c.support.tail[(t + c.length - 1) % c.length]'(by rw [List.length_tail, hclen]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)) =
        c.getVert t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [show (0 + c.length - 1) % c.length = c.length - 1 by rw [zero_add, Nat.mod_eq_of_lt (by omega)]]
      rw [show c.support.tail[c.length - 1]'(by rw [List.length_tail, hclen]; omega) =
            c.support[c.length]'(by omega) by
        simp [List.getElem_tail, show c.length - 1 + 1 = c.length by omega]]
      rw [← Walk.getVert_eq_support_getElem c (le_refl _), Walk.getVert_length]
      exact (Walk.getVert_zero c).symm
    · simp only [show (t + c.length - 1) % c.length = t - 1 by
            rw [show t + c.length - 1 = (t - 1) + c.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      rw [show c.support.tail[t - 1]'(by rw [List.length_tail, hclen]; omega) =
            c.support[t]'(by omega) by
        simp [List.getElem_tail, show t - 1 + 1 = t by omega]]
      exact (Walk.getVert_eq_support_getElem c (by omega)).symm
  have hlt_m : ∀ u : ℕ, (u + c.length - 1) % c.length < c.support.tail.length := fun u => by
    rw [List.length_tail, hclen]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (by omega)
  have hinj := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨(jp + c.length - 1) % c.length, hlt_m jp⟩)
    (a₂ := ⟨(jm + c.length - 1) % c.length, hlt_m jm⟩)
    (by dsimp
        rw [hget_tail jp (Nat.mod_lt _ (by omega)), hget_tail jm (Nat.mod_lt _ (by omega)), heq_nb])
  have hmod : (jp + c.length - 1) % c.length = (jm + c.length - 1) % c.length := congrArg Fin.val hinj
  have hjp_val : (jp + c.length - 1) % c.length = j := by
    dsimp [jp]
    have : ((j + 1) % c.length + c.length - 1) % c.length = j := by
      by_cases h : j + 1 = c.length
      · rw [h, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (show j + 1 < c.length by omega), show j + 1 + c.length - 1 = j + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    exact this
  have hjm_val : (jm + c.length - 1) % c.length = (j + c.length - 2) % c.length := by
    dsimp [jm]
    by_cases h0 : j = 0
    · subst h0; simp only [zero_add, Nat.mod_eq_of_lt (show c.length - 1 < c.length by omega)]
      rw [show c.length - 1 + c.length - 1 = (c.length - 2) + c.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · by_cases h1 : j = 1
      · subst h1
        rw [show 1 + c.length - 1 = c.length by omega, Nat.mod_self, zero_add,
          Nat.mod_eq_of_lt (by omega),
          show 1 + c.length - 2 = c.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      · have hm1 : (j + c.length - 1) % c.length = j - 1 := by
          rw [show j + c.length - 1 = (j - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [hm1, show j - 1 + c.length - 1 = (j - 2) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega),
          show j + c.length - 2 = (j - 2) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  rw [hjp_val, hjm_val] at hmod
  by_cases h0 : j = 0
  · subst h0; rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · by_cases h1 : j = 1
    · subst h1; rw [show 1 + c.length - 2 = c.length - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · rw [show j + c.length - 2 = (j - 2) + c.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hmod; omega

theorem r1_consec_common_end_neighbor {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ m + 2)
    {i₀ : Fin m} (hothers : ∀ i : Fin m, i ≠ i₀ → (C.p i).length = 0)
    (E : Finset V) (hE_eq : E = Finset.univ.image C.u ∪ Finset.univ.image C.w)
    (hE_card : E.card = m + 1) (hE_indep : G.IsIndepSet (E : Set V))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ (C.p i₀).length) :
    (G.Adj (C.u i₀) ((C.p i₀).getVert k) ∧ G.Adj (C.u i₀) ((C.p i₀).getVert (k + 1))) ∨
    (G.Adj (C.w i₀) ((C.p i₀).getVert k) ∧ G.Adj (C.w i₀) ((C.p i₀).getVert (k + 1))) := by
  have hnotE : ∀ t : ℕ, 1 ≤ t → t < (C.p i₀).length → (C.p i₀).getVert t ∉ E := by
    intro t ht1 ht2 hmem
    rw [hE_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    have hti : (C.p i₀).getVert t ∈ (C.p i₀).support.toFinset :=
      List.mem_toFinset.mpr (Walk.getVert_mem_support _ t)
    have hnd := (C.hp i₀).support_nodup
    have hlen : (C.p i₀).support.length = (C.p i₀).length + 1 := Walk.length_support _
    rcases hmem with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
    · by_cases hij : i₀ = j
      · subst hij
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨t, by omega⟩) (a₂ := ⟨0, by omega⟩)
          (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
                ← Walk.getVert_eq_support_getElem _ (Nat.zero_le _), Walk.getVert_zero]; exact hj.symm)
        have := congrArg Fin.val hinj; dsimp at this; omega
      · exact Finset.disjoint_left.mp (C.disj i₀ j hij) hti
          (hj ▸ List.mem_toFinset.mpr (Walk.start_mem_support _))
    · by_cases hij : i₀ = j
      · subst hij
        have hinj := (List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨t, by omega⟩) (a₂ := ⟨(C.p i₀).length, by omega⟩)
          (by dsimp; rw [← Walk.getVert_eq_support_getElem _ (by omega),
                ← Walk.getVert_eq_support_getElem _ (le_refl _), Walk.getVert_length]; exact hj.symm)
        have := congrArg Fin.val hinj; dsimp at this; omega
      · exact Finset.disjoint_left.mp (C.disj i₀ j hij) hti
          (hj ▸ List.mem_toFinset.mpr (Walk.end_mem_support _))
  set x := (C.p i₀).getVert k
  set y := (C.p i₀).getVert (k + 1)
  have hx : x ∉ E := hnotE k hk1 (by omega)
  have hy : y ∉ E := hnotE (k + 1) (by omega) (by omega)
  have hxy : G.Adj x y := (C.p i₀).adj_getVert_succ (i := k) (by omega)
  have hne_xy : x ≠ y := fun h => G.loopless.irrefl _ (h ▸ hxy)
  have hcard3 : (insert x (insert y E)).card = m + 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hx, hne_xy]),
        Finset.card_insert_of_notMem hy, hE_card]
  have hcyc : ¬ (G.induce ((insert x (insert y E) : Finset V) : Set V)).IsAcyclic := by
    intro ha; have := hf _ ha; omega
  obtain ⟨e, he, hex, hey⟩ := common_neighbor_of_adj_not_acyclic G hE_indep hx hy hxy hcyc
  rw [hE_eq, Finset.mem_union, Finset.mem_image, Finset.mem_image] at he
  rcases he with ⟨ℓ, _, rfl⟩ | ⟨ℓ, _, rfl⟩
  · by_cases hℓ : ℓ = i₀
    · subst hℓ; exact Or.inl ⟨hex, hey⟩
    · exact absurd (r1_no_singleton_both_adj G hm C hmin (Ne.symm hℓ) (hothers ℓ hℓ) (by omega) hex.symm hey) id
  · by_cases hℓ : ℓ = i₀
    · subst hℓ; exact Or.inr ⟨hex, hey⟩
    · have hw_eq : C.w ℓ = C.u ℓ := Walk.eq_of_length_eq_zero (hothers ℓ hℓ) |>.symm
      rw [hw_eq] at hex hey
      exact absurd (r1_no_singleton_both_adj G hm C hmin (Ne.symm hℓ) (hothers ℓ hℓ) (by omega) hex.symm hey) id

theorem r1_w0_dom_no_singleton_ge_two {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i₀ ℓ : Fin m} (hiℓ : i₀ ≠ ℓ) (hℓ0 : (C.p ℓ).length = 0)
    (hdom : ∀ r : ℕ, 1 ≤ r → r < (C.p i₀).length → G.Adj (C.w i₀) ((C.p i₀).getVert r))
    {j : ℕ} (hj2 : 2 ≤ j) (hjL : j < (C.p i₀).length)
    (hadj : G.Adj (C.u ℓ) ((C.p i₀).getVert j)) : False := by
  have hk : (j - 1) + 1 ≤ (C.p i₀).length := by omega
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G (C.p i₀) hk
  have hw_pref : G.Adj (C.w i₀) ((C.p i₀).getVert (j - 1)) := hdom (j - 1) (by omega) (by omega)
  let suff' : G.Walk ((C.p i₀).getVert j) (C.w i₀) :=
    suff.copy (by congr 1; omega) rfl
  let q : G.Walk (C.u ℓ) (C.u i₀) :=
    Walk.cons hadj (suff'.append (Walk.cons hw_pref pref.reverse))
  have hseq := congrArg Walk.support hspec
  rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hseq
  have hnd_p : (pref.support ++ suff.support).Nodup := hseq ▸ (C.hp i₀).support_nodup
  have hpref_nd : pref.support.Nodup := (List.nodup_append.mp hnd_p).1
  have hsuff_nd : suff.support.Nodup := (List.nodup_append.mp hnd_p).2.1
  have hps_disj : ∀ x ∈ pref.support, ∀ y ∈ suff.support, x ≠ y := (List.nodup_append.mp hnd_p).2.2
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
      subst hxy
      exact hps_disj x (List.mem_reverse.mp hy) x hx rfl
  have hq_supp : q.support.toFinset = (C.p i₀).support.toFinset ∪ (C.p ℓ).support.toFinset := by
    rw [singleton_support_eq G C hℓ0]
    ext v
    simp only [List.mem_toFinset, Finset.mem_union, Finset.mem_singleton,
      hq_s, hseq, List.mem_append, List.mem_cons, List.mem_reverse]
    tauto
  exact hmin (merge_via_path G hm C hiℓ q hq_path hq_supp)

end ForestCoverBipartiteR1Struct
