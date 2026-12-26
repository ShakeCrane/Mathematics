-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteR1Reduction

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

structure FullPathCover (m : ℕ) where
  u : Fin m → V
  w : Fin m → V
  p : ∀ i : Fin m, G.Walk (u i) (w i)
  hp : ∀ i : Fin m, (p i).IsPath
  disj : ∀ i j : Fin m, i ≠ j → Disjoint (p i).support.toFinset (p j).support.toFinset
  cover : ∀ v : V, ∃ i : Fin m, v ∈ (p i).support.toFinset

lemma isAcyclic_of_induce_deg_le_one {S : Finset V}
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → y = z) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have h01 : G.Adj (c.getVert 0).val (c.getVert 1).val := by
    have := c.adj_getVert_succ (i := 0) (by omega); exact this
  have hlast : G.Adj (c.getVert 0).val (c.getVert (c.length - 1)).val := by
    have := c.adj_getVert_succ (i := c.length - 1) (by omega)
    have heq : c.getVert (c.length - 1 + 1) = v := by
      rw [show c.length - 1 + 1 = c.length by omega, Walk.getVert_length]
    have h0 : c.getVert 0 = v := Walk.getVert_zero c
    rw [heq] at this; rw [h0]
    exact this.symm
  have heq_v : (c.getVert 1).val = (c.getVert (c.length - 1)).val :=
    hdeg _ (c.getVert 0).property _ (c.getVert 1).property _ (c.getVert (c.length - 1)).property
      h01 hlast
  have hidx_eq : c.getVert 1 = c.getVert (c.length - 1) := Subtype.ext heq_v
  have htail : c.support.tail = c.support.drop 1 := by simp [List.drop_one]
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hclen : c.support.length = c.length + 1 := Walk.length_support c
  have h1 : c.support.tail[0]'(by omega) = c.getVert 1 := by
    rw [show c.support.tail[0]'(by omega) = c.support[1]'(by omega) by simp [List.getElem_tail]]
    exact (Walk.getVert_eq_support_getElem c (by omega : 1 ≤ c.length)).symm
  have h2 : c.support.tail[c.length - 2]'(by omega) = c.getVert (c.length - 1) := by
    rw [show c.support.tail[c.length - 2]'(by omega) = c.support[c.length - 1]'(by omega) by
      simp [List.getElem_tail, show c.length - 2 + 1 = c.length - 1 by omega]]
    exact (Walk.getVert_eq_support_getElem c (by omega : c.length - 1 ≤ c.length)).symm
  have hinj := (List.nodup_iff_injective_getElem.mp hnd)
    (a₁ := ⟨0, by omega⟩) (a₂ := ⟨c.length - 2, by omega⟩)
    (by dsimp; rw [h1, h2, hidx_eq])
  have : 0 = c.length - 2 := congrArg Fin.val hinj
  omega

lemma merge_paths_of_end_start {m : ℕ} (_hm : 2 ≤ m) (C : FullPathCover G m)
    {i j : Fin m} (hij : i ≠ j) (hadj : G.Adj (C.w i) (C.u j)) :
    ∃ _C' : FullPathCover G (m - 1), True := by
  let merged : G.Walk (C.u i) (C.w j) := (C.p i).append (Walk.cons hadj (C.p j))
  have hmerged_supp : merged.support.toFinset = (C.p i).support.toFinset ∪ (C.p j).support.toFinset := by
    ext v; simp only [merged, List.mem_toFinset, Finset.mem_union, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]; constructor
    · rintro (h | rfl | h)
      · exact Or.inl h
      · exact Or.inl (Walk.end_mem_support _)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  have hmerged_path : merged.IsPath := by
    rw [Walk.isPath_def]
    have hdisj := C.disj i j hij
    have hsupp : merged.support = (C.p i).support ++ (C.p j).support := by
      simp [merged, Walk.support_append, Walk.support_cons]
    rw [hsupp, List.nodup_append]
    refine ⟨(C.hp i).support_nodup, (C.hp j).support_nodup, fun x hx y hy hxy => ?_⟩
    subst hxy
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  let e : Fin (m - 1) → Fin m := fun k =>
    if h : k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩
  have he_ne_j : ∀ k : Fin (m - 1), e k ≠ j := by
    intro k; dsimp only [e]; split_ifs with h
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    · intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  have he_inj : Function.Injective e := by
    intro a b hab; dsimp only [e] at hab
    split_ifs at hab with ha hb <;> have := congrArg Fin.val hab <;> dsimp at this <;> apply Fin.ext <;> omega
  have he_surj : ∀ t : Fin m, t ≠ j → ∃ k : Fin (m - 1), e k = t := by
    intro t ht
    by_cases hlt : t.val < j.val
    · refine ⟨⟨t.val, by omega⟩, ?_⟩; dsimp only [e]; rw [dite_eq_left hlt]
    · have hgt : j.val < t.val := by
        by_contra h; exact ht (Fin.ext (by omega))
      refine ⟨⟨t.val - 1, by omega⟩, ?_⟩; dsimp only [e]
      rw [dite_eq_right (by omega)]; apply Fin.ext; dsimp; omega
  let u' : Fin (m - 1) → V := fun k => C.u (e k)
  let w' : Fin (m - 1) → V := fun k => if e k = i then C.w j else C.w (e k)
  let p' : ∀ k : Fin (m - 1), G.Walk (u' k) (w' k) := fun k =>
    if h : e k = i then
      merged.copy (by simp [u', h]) (by simp [w', h])
    else
      (C.p (e k)).copy rfl (by simp [w', h])
  have hp'_supp : ∀ k : Fin (m - 1), (p' k).support.toFinset =
      if e k = i then (C.p i).support.toFinset ∪ (C.p j).support.toFinset
      else (C.p (e k)).support.toFinset := by
    intro k; dsimp only [p']; split_ifs with h
    · rw [Walk.support_copy, hmerged_supp]
    · rw [Walk.support_copy]
  refine ⟨⟨u', w', p', ?_, ?_, ?_⟩, trivial⟩
  · intro k; dsimp only [p']; split_ifs with h
    · rw [Walk.isPath_def, Walk.support_copy]; exact hmerged_path.support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]; exact (C.hp (e k)).support_nodup
  · intro a b hab
    have hne : e a ≠ e b := fun heq => hab (he_inj heq)
    rw [hp'_supp a, hp'_supp b]
    by_cases ha : e a = i <;> by_cases hb : e b = i
    · exact absurd (ha.trans hb.symm) hne
    · rw [ite_eq_left ha, ite_eq_right hb]
      exact Finset.disjoint_union_left.mpr
        ⟨C.disj i (e b) (by rw [← ha]; exact hne), C.disj j (e b) (he_ne_j b).symm⟩
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact Finset.disjoint_union_right.mpr
        ⟨C.disj (e a) i (by rw [← hb]; exact hne), C.disj (e a) j (he_ne_j a)⟩
    · rw [ite_eq_right ha, ite_eq_right hb]
      exact C.disj (e a) (e b) hne
  · intro v
    obtain ⟨t, ht⟩ := C.cover v
    by_cases htj : t = j
    · subst htj
      obtain ⟨k, hk⟩ := he_surj i hij
      refine ⟨k, ?_⟩; rw [hp'_supp k, ite_eq_left hk]
      exact Finset.mem_union_right _ ht
    · obtain ⟨k, hk⟩ := he_surj t htj
      refine ⟨k, ?_⟩; rw [hp'_supp k]; split_ifs with h
      · exact Finset.mem_union_left _ (by rwa [← hk, h] at ht)
      · rwa [hk]

def reverse_path {m : ℕ} (C : FullPathCover G m) (i : Fin m) : FullPathCover G m where
  u k := if k = i then C.w i else C.u k
  w k := if k = i then C.u i else C.w k
  p k := if h : k = i then
      (C.p i).reverse.copy (by simp [h]) (by simp [h])
    else
      (C.p k).copy (by simp [h]) (by simp [h])
  hp k := by
    split_ifs with h
    · rw [Walk.isPath_def, Walk.support_copy, Walk.support_reverse, List.nodup_reverse]
      exact (C.hp i).support_nodup
    · rw [Walk.isPath_def, Walk.support_copy]
      exact (C.hp k).support_nodup
  disj a b hab := by
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact absurd (ha.trans hb.symm) hab
    · subst ha
      rw [dite_eq_left rfl, dite_eq_right hb, Walk.support_copy, Walk.support_copy,
        Walk.support_reverse]
      simpa [List.toFinset_reverse] using C.disj a b hab
    · subst hb
      rw [dite_eq_right ha, dite_eq_left rfl, Walk.support_copy, Walk.support_copy,
        Walk.support_reverse]
      simpa [List.toFinset_reverse] using C.disj a b hab
    · rw [dite_eq_right ha, dite_eq_right hb, Walk.support_copy, Walk.support_copy]
      exact C.disj a b hab
  cover v := by
    obtain ⟨k, hk⟩ := C.cover v; refine ⟨k, ?_⟩
    split_ifs with h
    · subst h; simpa [Walk.support_copy, Walk.support_reverse] using hk
    · simpa [Walk.support_copy] using hk

def replace_two_paths {m : ℕ} (C : FullPathCover G m) {i j : Fin m} (hij : i ≠ j)
    {u1 w1 u2 w2 : V} (q1 : G.Walk u1 w1) (hq1 : q1.IsPath)
    (q2 : G.Walk u2 w2) (hq2 : q2.IsPath)
    (hdisj12 : Disjoint q1.support.toFinset q2.support.toFinset)
    (hunion : q1.support.toFinset ∪ q2.support.toFinset =
      (C.p i).support.toFinset ∪ (C.p j).support.toFinset) :
    FullPathCover G m where
  u k := if k = i then u1 else if k = j then u2 else C.u k
  w k := if k = i then w1 else if k = j then w2 else C.w k
  p k := if h1 : k = i then
      q1.copy (by simp [h1]) (by simp [h1])
    else if h2 : k = j then
      q2.copy (by simp [h2, hij.symm]) (by simp [h2, hij.symm])
    else
      (C.p k).copy (by simp [h1, h2]) (by simp [h1, h2])
  hp k := by
    by_cases h1 : k = i
    · rw [dite_eq_left h1, Walk.isPath_def, Walk.support_copy]; exact hq1.support_nodup
    · by_cases h2 : k = j
      · rw [dite_eq_right h1, dite_eq_left h2, Walk.isPath_def, Walk.support_copy]; exact hq2.support_nodup
      · rw [dite_eq_right h1, dite_eq_right h2, Walk.isPath_def, Walk.support_copy]; exact (C.hp k).support_nodup
  disj a b hab := by
    have hmem_sub : ∀ k, k ≠ i → k ≠ j →
        Disjoint q1.support.toFinset (C.p k).support.toFinset ∧
        Disjoint q2.support.toFinset (C.p k).support.toFinset := by
      intro k hki hkj
      have hU : Disjoint (q1.support.toFinset ∪ q2.support.toFinset) (C.p k).support.toFinset := by
        rw [hunion]
        exact Finset.disjoint_union_left.mpr ⟨C.disj i k hki.symm, C.disj j k hkj.symm⟩
      exact Finset.disjoint_union_left.mp hU
    by_cases ha1 : a = i
    · rw [dite_eq_left ha1, Walk.support_copy]
      by_cases hb1 : b = i
      · exact absurd (ha1.trans hb1.symm) hab
      · rw [dite_eq_right hb1]
        by_cases hb2 : b = j
        · rw [dite_eq_left hb2, Walk.support_copy]; exact hdisj12
        · rw [dite_eq_right hb2, Walk.support_copy]; exact (hmem_sub b hb1 hb2).1
    · rw [dite_eq_right ha1]
      by_cases ha2 : a = j
      · rw [dite_eq_left ha2, Walk.support_copy]
        by_cases hb1 : b = i
        · rw [dite_eq_left hb1, Walk.support_copy]; exact hdisj12.symm
        · rw [dite_eq_right hb1]
          by_cases hb2 : b = j
          · exact absurd (ha2.trans hb2.symm) hab
          · rw [dite_eq_right hb2, Walk.support_copy]; exact (hmem_sub b hb1 hb2).2
      · rw [dite_eq_right ha2, Walk.support_copy]
        by_cases hb1 : b = i
        · rw [dite_eq_left hb1, Walk.support_copy]; exact (hmem_sub a ha1 ha2).1.symm
        · rw [dite_eq_right hb1]
          by_cases hb2 : b = j
          · rw [dite_eq_left hb2, Walk.support_copy]; exact (hmem_sub a ha1 ha2).2.symm
          · rw [dite_eq_right hb2, Walk.support_copy]; exact C.disj a b hab
  cover v := by
    obtain ⟨k, hk⟩ := C.cover v
    by_cases hki : k = i
    · subst hki
      have : v ∈ q1.support.toFinset ∪ q2.support.toFinset := by
        rw [hunion]; exact Finset.mem_union_left _ hk
      rcases Finset.mem_union.mp this with hv1 | hv2
      · exact ⟨k, by simp [Walk.support_copy, hv1]⟩
      · exact ⟨j, by simp [hij.symm, Walk.support_copy, hv2]⟩
    · by_cases hkj : k = j
      · subst hkj
        have : v ∈ q1.support.toFinset ∪ q2.support.toFinset := by
          rw [hunion]; exact Finset.mem_union_right _ hk
        rcases Finset.mem_union.mp this with hv1 | hv2
        · exact ⟨i, by simp [Walk.support_copy, hv1]⟩
        · exact ⟨k, by simp [hki, Walk.support_copy, hv2]⟩
      · exact ⟨k, by simp [hki, hkj, Walk.support_copy, hk]⟩

lemma replace_two_paths_length_eq {m : ℕ} (C : FullPathCover G m) {i j : Fin m} (hij : i ≠ j)
    {u1 w1 u2 w2 : V} (q1 : G.Walk u1 w1) (hq1 : q1.IsPath)
    (q2 : G.Walk u2 w2) (hq2 : q2.IsPath)
    (hdisj12 : Disjoint q1.support.toFinset q2.support.toFinset)
    (hunion : q1.support.toFinset ∪ q2.support.toFinset =
      (C.p i).support.toFinset ∪ (C.p j).support.toFinset) (k : Fin m) :
    ((replace_two_paths G C hij q1 hq1 q2 hq2 hdisj12 hunion).p k).length =
      if k = i then q1.length else if k = j then q2.length else (C.p k).length := by
  dsimp only [replace_two_paths]
  by_cases h1 : k = i
  · rw [dite_eq_left h1, Walk.length_copy, ite_eq_left h1]
  · by_cases h2 : k = j
    · rw [dite_eq_right h1, dite_eq_left h2, Walk.length_copy, ite_eq_right h1, ite_eq_left h2]
    · rw [dite_eq_right h1, dite_eq_right h2, Walk.length_copy, ite_eq_right h1, ite_eq_right h2]

lemma min_pathCover_ends_no_edges {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i j : Fin m} (hij : i ≠ j) :
    ¬ G.Adj (C.w i) (C.u j) ∧ ¬ G.Adj (C.u i) (C.w j) ∧
    ¬ G.Adj (C.u i) (C.u j) ∧ ¬ G.Adj (C.w i) (C.w j) := by
  refine ⟨fun h => hmin (merge_paths_of_end_start G hm C hij h),
          fun h => hmin (merge_paths_of_end_start G hm C hij.symm h.symm),
          fun h => ?_, fun h => ?_⟩
  · let C1 := reverse_path G C i
    exact hmin (merge_paths_of_end_start G hm C1 hij (by simpa [C1, reverse_path, hij.symm] using h))
  · let C1 := reverse_path G C j
    exact hmin (merge_paths_of_end_start G hm C1 hij (by simpa [C1, reverse_path, hij] using h))

theorem insert_into_deg_le_one_has_triangle {E : Finset V} {x : V}
    (_hx : x ∉ E)
    (hdeg : ∀ a ∈ E, ∀ b ∈ E, ∀ c ∈ E, G.Adj a b → G.Adj a c → b = c)
    (hcyc : ¬ (G.induce ((insert x E : Finset V) : Set V)).IsAcyclic) :
    ∃ a ∈ E, ∃ b ∈ E, G.Adj a b ∧ G.Adj x a ∧ G.Adj x b := by
  classical
  unfold SimpleGraph.IsAcyclic at hcyc
  push Not at hcyc
  obtain ⟨v0, c, hc⟩ := hcyc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hlen_t : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  have hidx : ∀ (i : ℕ) (hi : i < c.length),
      c.support.tail[i]'(by rw [hlen_t]; exact hi) = c.getVert (i + 1) := by
    intro i hi
    rw [List.getElem_tail]
    exact (Walk.getVert_eq_support_getElem c (by omega)).symm
  have hmod : ∀ (i : ℕ) (hi : i < c.length),
      c.support.tail[(i + c.length - 1) % c.length]'(by rw [hlen_t]; exact Nat.mod_lt _ (by omega)) =
      c.getVert i := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      have hm : (0 + c.length - 1) % c.length = c.length - 1 := by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hm]
      rw [hidx (c.length - 1) (by omega), show c.length - 1 + 1 = c.length by omega,
        Walk.getVert_length, Walk.getVert_zero]
    · have hm : (i + c.length - 1) % c.length = i - 1 := by
        rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simp only [hm]
      rw [hidx (i - 1) (by omega), show i - 1 + 1 = i by omega]
  have hv_eq : ∀ {a b : ℕ}, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b := by
    intro a b ha hb hab
    have h1 : (fun i : Fin c.support.tail.length => c.support.tail[i.val])
        ⟨(a + c.length - 1) % c.length, by rw [hlen_t]; exact Nat.mod_lt _ (by omega)⟩ =
        (fun i : Fin c.support.tail.length => c.support.tail[i.val])
        ⟨(b + c.length - 1) % c.length, by rw [hlen_t]; exact Nat.mod_lt _ (by omega)⟩ := by
      simp only [hmod a ha, hmod b hb, hab]
    have heqm : (a + c.length - 1) % c.length = (b + c.length - 1) % c.length :=
      congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) h1)
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · omega
    · subst ha0
      rw [show (0 + c.length - 1) % c.length = c.length - 1 by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
        show (b + c.length - 1) % c.length = b - 1 by
          rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at heqm
      omega
    · subst hb0
      rw [show (0 + c.length - 1) % c.length = c.length - 1 by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
        show (a + c.length - 1) % c.length = a - 1 by
          rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at heqm
      omega
    · rw [show (a + c.length - 1) % c.length = a - 1 by
          rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)],
        show (b + c.length - 1) % c.length = b - 1 by
          rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]] at heqm
      omega

  have hadj_mod : ∀ i : ℕ, G.Adj (c.getVert (i % c.length)).1 (c.getVert ((i + 1) % c.length)).1 := by
    intro i
    have hm : i % c.length < c.length := Nat.mod_lt _ (by omega)
    have hstep := c.adj_getVert_succ hm
    by_cases hlast : i % c.length + 1 = c.length
    · have hmod_next : (i + 1) % c.length = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c.length by omega)]
        rw [show i % c.length + 1 = c.length from hlast, Nat.mod_self]
      rw [hmod_next]
      rw [hlast, Walk.getVert_length] at hstep
      simpa [Walk.getVert_zero] using hstep
    · have hmod_next : (i + 1) % c.length = i % c.length + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < c.length by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hmod_next]
      exact hstep

  have hex_x : ∃ k : ℕ, k < c.length ∧ (c.getVert k).1 = x := by
    by_contra hno
    push Not at hno
    have h0E : (c.getVert 0).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert 0).2).resolve_left (hno 0 (by omega))
    have h1E : (c.getVert 1).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert 1).2).resolve_left (hno 1 (by omega))
    have hlE : (c.getVert (c.length - 1)).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert (c.length - 1)).2).resolve_left (hno (c.length - 1) (by omega))
    have h01 : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (i := 0) (by omega)
    have h0l : G.Adj (c.getVert 0).1 (c.getVert (c.length - 1)).1 := by
      have h := hadj_mod (c.length - 1)
      rw [Nat.mod_eq_of_lt (by omega), show c.length - 1 + 1 = c.length by omega,
        Nat.mod_self] at h
      exact h.symm
    have heq := hdeg _ h0E _ h1E _ hlE h01 h0l
    have := hv_eq (by omega : 1 < c.length) (by omega : c.length - 1 < c.length) (Subtype.ext heq)
    omega
  obtain ⟨k, hk_lt, hkx⟩ := hex_x

  have hlen_eq3 : c.length = 3 := by
    by_contra hne3
    have hge4 : 4 ≤ c.length := by omega
    have hne_x : ∀ t : ℕ, t < c.length → t ≠ k → (c.getVert t).1 ≠ x := fun t ht htk heq =>
      htk (hv_eq ht hk_lt (Subtype.ext (heq.trans hkx.symm)))
    have h1_lt : (k + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
    have h2_lt : (k + 2) % c.length < c.length := Nat.mod_lt _ (by omega)
    have h3_lt : (k + 3) % c.length < c.length := Nat.mod_lt _ (by omega)
    have h1_ne_k : (k + 1) % c.length ≠ k := by
      intro h
      by_cases hk1 : k + 1 < c.length
      · rw [Nat.mod_eq_of_lt hk1] at h; omega
      · rw [show k + 1 = (k + 1 - c.length) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h; omega
    have h2_ne_k : (k + 2) % c.length ≠ k := by
      intro h
      have hsub : (k + 2) % c.length = k := h
      by_cases hk2 : k + 2 < c.length
      · rw [Nat.mod_eq_of_lt hk2] at hsub; omega
      · rw [show k + 2 = (k + 2 - c.length) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hsub; omega
    have h3_ne_k : (k + 3) % c.length ≠ k := by
      intro h
      have hsub : (k + 3) % c.length = k := h
      by_cases hk3 : k + 3 < c.length
      · rw [Nat.mod_eq_of_lt hk3] at hsub; omega
      · rw [show k + 3 = (k + 3 - c.length) + c.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hsub; omega
    have h1E : (c.getVert ((k + 1) % c.length)).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert _).2).resolve_left (hne_x _ h1_lt h1_ne_k)
    have h2E : (c.getVert ((k + 2) % c.length)).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert _).2).resolve_left (hne_x _ h2_lt h2_ne_k)
    have h3E : (c.getVert ((k + 3) % c.length)).1 ∈ E :=
      (Finset.mem_insert.mp (c.getVert _).2).resolve_left (hne_x _ h3_lt h3_ne_k)
    have hadj12 : G.Adj (c.getVert ((k + 1) % c.length)).1 (c.getVert ((k + 2) % c.length)).1 := by
      simpa [show k + 1 + 1 = k + 2 by omega] using hadj_mod (k + 1)
    have hadj23 : G.Adj (c.getVert ((k + 2) % c.length)).1 (c.getVert ((k + 3) % c.length)).1 := by
      simpa [show k + 2 + 1 = k + 3 by omega] using hadj_mod (k + 2)
    have heq13 := hdeg _ h2E _ h1E _ h3E hadj12.symm hadj23
    have hidx13 := hv_eq h1_lt h3_lt (Subtype.ext heq13)
    by_cases hk3 : k + 3 < c.length
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk3] at hidx13; omega
    · by_cases hk1 : k + 1 < c.length
      · rw [Nat.mod_eq_of_lt hk1,
            show k + 3 = (k + 3 - c.length) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hidx13; omega
      · rw [show k + 1 = (k + 1 - c.length) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega),
            show k + 3 = (k + 3 - c.length) + c.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hidx13; omega

  have h1_lt : (k + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
  have h2_lt : (k + 2) % c.length < c.length := Nat.mod_lt _ (by omega)
  have h1_ne_k : (k + 1) % c.length ≠ k := by rw [hlen_eq3] at hk_lt ⊢; omega
  have h2_ne_k : (k + 2) % c.length ≠ k := by rw [hlen_eq3] at hk_lt ⊢; omega
  have hne_x : ∀ t : ℕ, t < c.length → t ≠ k → (c.getVert t).1 ≠ x := fun t ht htk heq =>
    htk (hv_eq ht hk_lt (Subtype.ext (heq.trans hkx.symm)))
  have h1E : (c.getVert ((k + 1) % c.length)).1 ∈ E :=
    (Finset.mem_insert.mp (c.getVert _).2).resolve_left (hne_x _ h1_lt h1_ne_k)
  have h2E : (c.getVert ((k + 2) % c.length)).1 ∈ E :=
    (Finset.mem_insert.mp (c.getVert _).2).resolve_left (hne_x _ h2_lt h2_ne_k)
  have hxa : G.Adj x (c.getVert ((k + 1) % c.length)).1 := by
    have h := hadj_mod k
    rw [Nat.mod_eq_of_lt hk_lt, hkx] at h
    exact h
  have hab : G.Adj (c.getVert ((k + 1) % c.length)).1 (c.getVert ((k + 2) % c.length)).1 := by
    simpa [show k + 1 + 1 = k + 2 by omega] using hadj_mod (k + 1)
  have hbx : G.Adj (c.getVert ((k + 2) % c.length)).1 x := by
    have h := hadj_mod (k + 2)
    have h3 : (k + 2 + 1) % c.length = k := by
      rw [show k + 2 + 1 = k + c.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk_lt]
    rw [h3, hkx] at h
    exact h
  exact ⟨_, h1E, _, h2E, hab, hxa, hbx.symm⟩

lemma getVert_append_left' {a b c : V} (p : G.Walk a b) (q : G.Walk b c) {i : ℕ}
    (hi : i ≤ p.length) : (p.append q).getVert i = p.getVert i := by
  induction p generalizing i with
  | nil =>
    have : i = 0 := by simpa using hi
    subst this; simp
  | cons hadj rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih q (by simpa using hi)

lemma getVert_append_right' {a b c : V} (p : G.Walk a b) (q : G.Walk b c) (i : ℕ) :
    (p.append q).getVert (p.length + i) = q.getVert i := by
  induction p with
  | nil => simp
  | cons hadj rest ih =>
    rw [Walk.length_cons, show rest.length + 1 + i = (rest.length + i) + 1 by omega]
    exact ih q

theorem cycle_reroute_start_at {u w : V} (p : G.Walk u w) (hp : p.IsPath)
    (hclose : G.Adj w u) {j : ℕ} (hj : j ≤ p.length) :
    ∃ t : V, ∃ q : G.Walk (p.getVert j) t, q.IsPath ∧ q.support.toFinset = p.support.toFinset := by
  by_cases hj0 : j = 0
  · subst hj0
    exact ⟨w, p.copy (Walk.getVert_zero p).symm rfl,
      by rw [Walk.isPath_def, Walk.support_copy]; exact hp.support_nodup,
      by rw [Walk.support_copy]⟩
  · have hnd : p.support.Nodup := hp.support_nodup
    let pref : G.Walk u (p.getVert (j - 1)) := p.takeUntil (p.getVert (j - 1))
      (Walk.getVert_mem_support p (j - 1))
    let suff : G.Walk (p.getVert j) w := p.dropUntil (p.getVert j)
      (Walk.getVert_mem_support p j)
    let q : G.Walk (p.getVert j) (p.getVert (j - 1)) :=
      suff.append (Walk.cons hclose pref)
    have htake_supp : pref.support = p.support.take j := by
      let rest1 := p.dropUntil (p.getVert (j - 1)) (Walk.getVert_mem_support p (j - 1))
      have hsplit : pref.append rest1 = p :=
        Walk.take_spec p (Walk.getVert_mem_support p (j - 1))
      have hlen : pref.length = j - 1 := by
        have hidx : pref.length ≤ p.length := by
          have := congrArg Walk.length hsplit
          rw [Walk.length_append] at this; omega
        have hget : p.getVert pref.length = p.getVert (j - 1) := by
          have h1 := getVert_append_left' G pref rest1 (le_refl pref.length)
          rw [hsplit] at h1
          simpa [Walk.getVert_length] using h1
        have h1 : (fun r : Fin p.support.length => p.support[r.val])
            ⟨pref.length, by rw [Walk.length_support]; omega⟩ =
            (fun r : Fin p.support.length => p.support[r.val])
            ⟨j - 1, by rw [Walk.length_support]; omega⟩ := by
          change p.support[pref.length]'(by rw [Walk.length_support]; omega) =
            p.support[j - 1]'(by rw [Walk.length_support]; omega)
          rw [← Walk.getVert_eq_support_getElem p hidx,
              ← Walk.getVert_eq_support_getElem p (by omega)]
          exact hget
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) h1)
      apply List.ext_getElem
      · rw [Walk.length_support, hlen, List.length_take, Walk.length_support]; omega
      · intro i h1 h2
        rw [List.getElem_take]
        have hij : i ≤ pref.length := by rw [Walk.length_support] at h1; omega
        have hl := getVert_append_left' G pref rest1 hij
        rw [hsplit] at hl
        rw [← Walk.getVert_eq_support_getElem pref hij,
            ← Walk.getVert_eq_support_getElem p (by omega)]
        exact hl.symm
    have hdrop_supp : suff.support = p.support.drop j := by
      let pref2 : G.Walk u (p.getVert j) := p.takeUntil (p.getVert j) (Walk.getVert_mem_support p j)
      have hsplit2 : pref2.append suff = p := Walk.take_spec p (Walk.getVert_mem_support p j)
      have hlen2 : pref2.length = j := by
        have hidx : pref2.length ≤ p.length := by
          have := congrArg Walk.length hsplit2
          rw [Walk.length_append] at this; omega
        have hget : p.getVert pref2.length = p.getVert j := by
          have h1 := getVert_append_left' G pref2 suff (le_refl pref2.length)
          rw [hsplit2] at h1
          simpa [Walk.getVert_length] using h1
        have h1 : (fun r : Fin p.support.length => p.support[r.val])
            ⟨pref2.length, by rw [Walk.length_support]; omega⟩ =
            (fun r : Fin p.support.length => p.support[r.val])
            ⟨j, by rw [Walk.length_support]; omega⟩ := by
          change p.support[pref2.length]'(by rw [Walk.length_support]; omega) =
            p.support[j]'(by rw [Walk.length_support]; omega)
          rw [← Walk.getVert_eq_support_getElem p hidx,
              ← Walk.getVert_eq_support_getElem p (by omega)]
          exact hget
        exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) h1)
      have hlen_s : suff.length = p.length - j := by
        have := congrArg Walk.length hsplit2
        rw [Walk.length_append, hlen2] at this; omega
      apply List.ext_getElem
      · rw [Walk.length_support, hlen_s, List.length_drop, Walk.length_support]; omega
      · intro i h1 h2
        rw [List.getElem_drop]
        have h1' : i ≤ suff.length := by rw [Walk.length_support] at h1; omega
        have hget_r := getVert_append_right' G pref2 suff i
        rw [hsplit2, hlen2] at hget_r
        rw [← Walk.getVert_eq_support_getElem suff h1',
            ← Walk.getVert_eq_support_getElem p (by omega)]
        exact hget_r.symm
    have hsupp_q : q.support = p.support.drop j ++ p.support.take j := by
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, hdrop_supp, htake_supp]
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def, hsupp_q, List.nodup_append]
      have hsplit : p.support = p.support.take j ++ p.support.drop j :=
        (List.take_append_drop j p.support).symm
      have hnd_split : (p.support.take j ++ p.support.drop j).Nodup := hsplit ▸ hnd
      rw [List.nodup_append] at hnd_split
      refine ⟨hnd_split.2.1, hnd_split.1, fun x hx y hy hxy => ?_⟩
      exact hnd_split.2.2 y hy x hx hxy.symm
    refine ⟨p.getVert (j - 1), q, hq_path, ?_⟩
    ext x
    simp only [List.mem_toFinset, hsupp_q, List.mem_append]
    rw [or_comm, ← List.mem_append, List.take_append_drop]

def endsSet {m : ℕ} (C : FullPathCover G m) : Finset V :=
  Finset.univ.image C.u ∪ Finset.univ.image C.w

lemma mem_endsSet_iff {m : ℕ} (C : FullPathCover G m) (x : V) :
    x ∈ endsSet G C ↔ (∃ i : Fin m, x = C.u i) ∨ (∃ i : Fin m, x = C.w i) := by
  simp [endsSet, eq_comm]

lemma u_ne_of_ne {m : ℕ} (C : FullPathCover G m) {i j : Fin m} (hij : i ≠ j) :
    C.u i ≠ C.u j := by
  intro h
  have h1 : C.u i ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (Walk.start_mem_support _)
  have h2 : C.u i ∈ (C.p j).support.toFinset := by
    rw [h]; exact List.mem_toFinset.mpr (Walk.start_mem_support _)
  exact Finset.disjoint_left.mp (C.disj i j hij) h1 h2

lemma w_ne_of_ne {m : ℕ} (C : FullPathCover G m) {i j : Fin m} (hij : i ≠ j) :
    C.w i ≠ C.w j := by
  intro h
  have h1 : C.w i ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (Walk.end_mem_support _)
  have h2 : C.w i ∈ (C.p j).support.toFinset := by
    rw [h]; exact List.mem_toFinset.mpr (Walk.end_mem_support _)
  exact Finset.disjoint_left.mp (C.disj i j hij) h1 h2

lemma u_ne_w_of_ne {m : ℕ} (C : FullPathCover G m) {i j : Fin m} (hij : i ≠ j) :
    C.u i ≠ C.w j := by
  intro h
  have h1 : C.u i ∈ (C.p i).support.toFinset := List.mem_toFinset.mpr (Walk.start_mem_support _)
  have h2 : C.u i ∈ (C.p j).support.toFinset := by
    rw [h]; exact List.mem_toFinset.mpr (Walk.end_mem_support _)
  exact Finset.disjoint_left.mp (C.disj i j hij) h1 h2

lemma u_eq_w_iff_len_zero {m : ℕ} (C : FullPathCover G m) (i : Fin m) :
    C.u i = C.w i ↔ (C.p i).length = 0 := by
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < (C.p i).length := Nat.pos_of_ne_zero hne
    have hnd := (C.hp i).support_nodup
    have hlen : (C.p i).support.length = (C.p i).length + 1 := Walk.length_support _
    have h0 : (C.p i).support[0]'(by omega) = C.u i := by
      have := Walk.getVert_eq_support_getElem (C.p i) (Nat.zero_le _)
      simp
    have hL : (C.p i).support[(C.p i).length]'(by omega) = C.w i := by
      have := Walk.getVert_eq_support_getElem (C.p i) (le_refl _)
      simp
    have hinj := (List.nodup_iff_injective_getElem.mp hnd)
      (a₁ := ⟨0, by omega⟩) (a₂ := ⟨(C.p i).length, by omega⟩)
      (by dsimp; rw [h0, hL, h])
    have : 0 = (C.p i).length := congrArg Fin.val hinj
    omega
  · intro h
    exact Walk.eq_of_length_eq_zero h

lemma endsSet_card_eq {m : ℕ} (C : FullPathCover G m) :
    (endsSet G C).card = m + (Finset.univ.filter (fun i : Fin m => 0 < (C.p i).length)).card := by
  let U := Finset.univ.image C.u
  let W := Finset.univ.image C.w
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      by_contra hne; exact u_ne_of_ne G C hne h), Finset.card_fin]
  have hW_sub : W \ U = (Finset.univ.filter (fun i : Fin m => 0 < (C.p i).length)).image C.w := by
    ext x
    simp only [Finset.mem_sdiff, W, U, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨i, rfl⟩, hnotU⟩
      refine ⟨i, ?_, rfl⟩
      by_contra hle; push Not at hle
      have h0 : (C.p i).length = 0 := by omega
      exact hnotU ⟨i, (u_eq_w_iff_len_zero G C i).mpr h0⟩
    · rintro ⟨i, hpos, rfl⟩
      refine ⟨⟨i, rfl⟩, ?_⟩
      rintro ⟨j, hj⟩
      by_cases hij : i = j
      · subst hij
        have h0 := (u_eq_w_iff_len_zero G C i).mp hj
        omega
      · exact u_ne_w_of_ne G C (Ne.symm hij) hj
  have hcard_sdiff : (W \ U).card =
      (Finset.univ.filter (fun i : Fin m => 0 < (C.p i).length)).card := by
    rw [hW_sub, Finset.card_image_of_injective _ (fun a b h => by
      by_contra hne; exact w_ne_of_ne G C hne h)]
  have hunion : endsSet G C = U ∪ (W \ U) := by
    change U ∪ W = U ∪ (W \ U); simp
  rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right, hU_card, hcard_sdiff]

lemma endsSet_deg_le_one {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True) :
    ∀ a ∈ endsSet G C, ∀ b ∈ endsSet G C, ∀ c ∈ endsSet G C,
      G.Adj a b → G.Adj a c → b = c := by
  intro a ha b hb c hc hab hac
  have hpair : ∀ x ∈ endsSet G C, ∀ y ∈ endsSet G C, G.Adj x y →
      ∃ i : Fin m, (x = C.u i ∧ y = C.w i) ∨ (x = C.w i ∧ y = C.u i) := by
    intro x hx y hy hxy
    rcases (mem_endsSet_iff G C x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases (mem_endsSet_iff G C y).mp hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · by_cases hij : i = j
      · subst hij; exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy (min_pathCover_ends_no_edges G hm C hmin hij).2.2.1
    · by_cases hij : i = j
      · subst hij; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact absurd hxy (min_pathCover_ends_no_edges G hm C hmin hij).2.1
    · by_cases hij : i = j
      · subst hij; exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact absurd hxy (min_pathCover_ends_no_edges G hm C hmin hij).1
    · by_cases hij : i = j
      · subst hij; exact absurd hxy (G.loopless.irrefl _)
      · exact absurd hxy (min_pathCover_ends_no_edges G hm C hmin hij).2.2.2
  obtain ⟨i, hi⟩ := hpair a ha b hb hab
  obtain ⟨j, hj⟩ := hpair a ha c hc hac
  have hij : i = j := by
    rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hj with ⟨h, _⟩ | ⟨h, _⟩
    · by_contra hne; exact u_ne_of_ne G C hne h
    · by_contra hne; exact u_ne_w_of_ne G C hne h
    · by_contra hne; exact u_ne_w_of_ne G C (Ne.symm hne) h.symm
    · by_contra hne; exact w_ne_of_ne G C hne h
  subst hij
  rcases hi with ⟨ha1, rfl⟩ | ⟨ha1, rfl⟩ <;> rcases hj with ⟨ha2, rfl⟩ | ⟨ha2, rfl⟩
  · rfl
  · exfalso; have hcw : C.u i = C.w i := ha1.symm.trans ha2; exact G.loopless.irrefl _ (hcw ▸ ha1 ▸ hab)
  · exfalso; have hcw : C.w i = C.u i := ha1.symm.trans ha2; exact G.loopless.irrefl _ (hcw ▸ ha1 ▸ hab)
  · rfl

lemma cycle_reroute_no_other_end_edge {m : ℕ} (hm : 2 ≤ m) (C : FullPathCover G m)
    (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i j : Fin m} (hij : i ≠ j) (hclose : G.Adj (C.w i) (C.u i))
    {x : V} (hx : x ∈ (C.p i).support.toFinset) :
    ¬ G.Adj x (C.u j) ∧ ¬ G.Adj x (C.w j) := by
  have hx_mem : x ∈ (C.p i).support := List.mem_toFinset.mp hx
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp hx_mem
  have hreroute := cycle_reroute_start_at G (C.p i) (C.hp i) hclose hk_le
  rcases hreroute with ⟨t, q, hq_path, hq_supp⟩
  have hno : ∀ (endv : V) (hmatch : endv = C.u j ∨ endv = C.w j), ¬ G.Adj x endv := by
    intro endv hmatch hadj
    let C1 : FullPathCover G m :=
      if h : endv = C.u j then C else reverse_path G C j
    have hu1 : C1.u j = endv := by
      dsimp only [C1]; split_ifs with h
      · exact h.symm
      · have hw : endv = C.w j := hmatch.resolve_left h
        simp [reverse_path, hw]
    have hdisj_i : ∀ r : Fin m, r ≠ i → Disjoint q.support.toFinset (C.p r).support.toFinset := by
      intro r hri; rw [hq_supp]; exact C.disj i r hri.symm
    let q' : G.Walk x t := q.copy hk_eq rfl
    have hq'_path : q'.IsPath := by
      rw [Walk.isPath_def, Walk.support_copy]; exact hq_path.support_nodup
    have hq'_supp : q'.support.toFinset = (C.p i).support.toFinset := by
      rw [Walk.support_copy, hq_supp]
    let C2 : FullPathCover G m := {
      u := fun r => if r = i then x else C1.u r
      w := fun r => if r = i then t else C1.w r
      p := fun r => if h : r = i then q'.copy (by simp [h]) (by simp [h])
                    else (C1.p r).copy (by simp [h]) (by simp [h])
      hp := fun r => by
        split_ifs with h
        · rw [Walk.isPath_def, Walk.support_copy]; exact hq'_path.support_nodup
        · rw [Walk.isPath_def, Walk.support_copy]; exact (C1.hp r).support_nodup
      disj := fun a b hab => by
        have hsupp_C1 : ∀ r, (C1.p r).support.toFinset = (C.p r).support.toFinset := by
          intro r; dsimp only [C1]; by_cases h : endv = C.u j
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]; by_cases hrj : r = j
            · subst hrj; ext v; simp [reverse_path, Walk.support_copy, Walk.support_reverse]
            · ext v; simp [reverse_path, hrj, Walk.support_copy]
        by_cases ha : a = i
        · rw [dite_eq_left ha, Walk.support_copy, hq'_supp]
          by_cases hb : b = i
          · exact absurd (ha.trans hb.symm) hab
          · rw [dite_eq_right hb, Walk.support_copy, hsupp_C1 b]
            exact C.disj i b (by rw [← ha]; exact hab)
        · rw [dite_eq_right ha, Walk.support_copy, hsupp_C1 a]
          by_cases hb : b = i
          · rw [dite_eq_left hb, Walk.support_copy, hq'_supp]
            exact C.disj a i (by rw [← hb]; exact hab)
          · rw [dite_eq_right hb, Walk.support_copy, hsupp_C1 b]
            exact C.disj a b hab
      cover := fun v => by
        have hsupp_C1 : ∀ r, (C1.p r).support.toFinset = (C.p r).support.toFinset := by
          intro r; dsimp only [C1]; by_cases h : endv = C.u j
          · rw [dite_eq_left h]
          · rw [dite_eq_right h]; by_cases hrj : r = j
            · subst hrj; ext v'; simp [reverse_path, Walk.support_copy, Walk.support_reverse]
            · ext v'; simp [reverse_path, hrj, Walk.support_copy]
        obtain ⟨r, hr⟩ := C.cover v
        refine ⟨r, ?_⟩
        split_ifs with h
        · subst h; rw [Walk.support_copy, hq'_supp]; exact hr
        · rw [Walk.support_copy, hsupp_C1 r]; exact hr
    }
    let C3 := reverse_path G C2 i
    have hmerge_adj : G.Adj (C3.w i) (C3.u j) := by
      have hw : C3.w i = x := by simp [C3, reverse_path, C2]
      have hu : C3.u j = endv := by simp [C3, reverse_path, hij.symm, C2, hu1]
      rw [hw, hu]; exact hadj
    exact hmin (merge_paths_of_end_start G hm C3 hij hmerge_adj)
  exact ⟨hno (C.u j) (Or.inl rfl), hno (C.w j) (Or.inr rfl)⟩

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

lemma splice_into_path {u0 w0 u1 w1 : V}
    (p0 : G.Walk u0 w0) (hp0 : p0.IsPath)
    (p1 : G.Walk u1 w1) (hp1 : p1.IsPath)
    (hdisj : Disjoint p0.support.toFinset p1.support.toFinset)
    {k : ℕ} (hk : k + 1 ≤ p1.length)
    (hadj_l : G.Adj (p1.getVert k) u0)
    (hadj_r : G.Adj w0 (p1.getVert (k + 1))) :
    ∃ q : G.Walk u1 w1, q.IsPath ∧
      q.support.toFinset = p1.support.toFinset ∪ p0.support.toFinset := by
  obtain ⟨pref, suff, hspec⟩ := walk_split_at G p1 hk
  let q : G.Walk u1 w1 := pref.append (Walk.cons hadj_l (p0.append (Walk.cons hadj_r suff)))
  refine ⟨q, ?_, ?_⟩
  · have hnd_p1 : (pref.support ++ suff.support).Nodup := by
      have hsp := hp1.support_nodup
      rw [hspec, Walk.support_append, Walk.support_cons, List.tail_cons] at hsp
      exact hsp
    have hsupp_q : q.support = pref.support ++ p0.support ++ suff.support := by
      simp [q, Walk.support_append, Walk.support_cons, List.append_assoc]
    rw [Walk.isPath_def, hsupp_q]
    have hpref_nd : pref.support.Nodup := (List.nodup_append.mp hnd_p1).1
    have hsuff_nd : suff.support.Nodup := (List.nodup_append.mp hnd_p1).2.1
    have hps_disj : ∀ x ∈ pref.support, ∀ y ∈ suff.support, x ≠ y := (List.nodup_append.mp hnd_p1).2.2
    rw [List.nodup_append]
    refine ⟨?_, hsuff_nd, fun x hx y hy hxy => ?_⟩
    · rw [List.nodup_append]
      refine ⟨hpref_nd, hp0.support_nodup, fun x hx y hy hxy => ?_⟩
      subst hxy
      have hx1 : x ∈ p1.support.toFinset := List.mem_toFinset.mpr (by
        rw [hspec, Walk.mem_support_append_iff]; exact Or.inl hx)
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hy) hx1
    · subst hxy
      rcases List.mem_append.mp hx with hxp | hx0
      · exact hps_disj x hxp x hy rfl
      · have hx1 : x ∈ p1.support.toFinset := List.mem_toFinset.mpr (by
          rw [hspec, Walk.mem_support_append_iff]; right
          rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hy)
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx0) hx1
  · ext v
    have hq_mem : v ∈ q.support ↔ v ∈ pref.support ∨ v ∈ p0.support ∨ v ∈ suff.support := by
      simp only [q, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons]
      constructor
      · rintro (h | rfl | h | rfl | h)
        · exact Or.inl h
        · exact Or.inl (Walk.end_mem_support pref)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inl (Walk.end_mem_support p0))
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    have hp1_mem : v ∈ p1.support ↔ v ∈ pref.support ∨ v ∈ suff.support := by
      have hsp := congrArg Walk.support hspec
      rw [Walk.support_append, Walk.support_cons, List.tail_cons] at hsp
      rw [hsp, List.mem_append]
    simp only [List.mem_toFinset, Finset.mem_union, hq_mem, hp1_mem]
    tauto

lemma exists_edge_crossing (hconn : G.Connected) {S : Finset V}
    (hS : S.Nonempty) (hSc : ∃ v : V, v ∉ S) :
    ∃ x ∈ S, ∃ z ∉ S, G.Adj x z := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ := hSc
  obtain ⟨w⟩ := hconn u v
  induction w with
  | nil => exact absurd hu hv
  | @cons a b c hab rest ih =>
    by_cases hb : b ∈ S
    · exact ih hb hv
    · exact ⟨a, hu, b, hb, hab⟩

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

lemma getVert_not_mem_endsSet {m : ℕ} (C : FullPathCover G m) (i : Fin m)
    {k : ℕ} (hk0 : 0 < k) (hkL : k < (C.p i).length) :
    (C.p i).getVert k ∉ endsSet G C := by
  intro hmem
  have hxi : (C.p i).getVert k ∈ (C.p i).support.toFinset :=
    List.mem_toFinset.mpr (Walk.getVert_mem_support (C.p i) k)
  rcases (mem_endsSet_iff G C _).mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩
  · by_cases hij : i = j
    · subst hij
      have hnd := (C.hp i).support_nodup
      have hlen : (C.p i).support.length = (C.p i).length + 1 := Walk.length_support _
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨k, by omega⟩) (a₂ := ⟨0, by omega⟩)
        (by dsimp
            rw [← Walk.getVert_eq_support_getElem (C.p i) (by omega),
                ← Walk.getVert_eq_support_getElem (C.p i) (Nat.zero_le _),
                Walk.getVert_zero, hj])
      have : k = 0 := congrArg Fin.val hinj; omega
    · exact Finset.disjoint_left.mp (C.disj i j hij) hxi
        (by rw [hj]; exact List.mem_toFinset.mpr (Walk.start_mem_support _))
  · by_cases hij : i = j
    · subst hij
      have hnd := (C.hp i).support_nodup
      have hlen : (C.p i).support.length = (C.p i).length + 1 := Walk.length_support _
      have hinj := (List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨k, by omega⟩) (a₂ := ⟨(C.p i).length, by omega⟩)
        (by dsimp
            rw [← Walk.getVert_eq_support_getElem (C.p i) (by omega),
                ← Walk.getVert_eq_support_getElem (C.p i) (le_refl _),
                Walk.getVert_length, hj])
      have : k = (C.p i).length := congrArg Fin.val hinj; omega
    · exact Finset.disjoint_left.mp (C.disj i j hij) hxi
        (by rw [hj]; exact List.mem_toFinset.mpr (Walk.end_mem_support _))

lemma mem_support_len_zero {m : ℕ} (C : FullPathCover G m) {i : Fin m}
    (h0 : (C.p i).length = 0) {v : V} (hv : v ∈ (C.p i).support.toFinset) :
    v = C.u i := by
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
  have hk0 : k = 0 := by omega
  subst hk0; rw [Walk.getVert_zero] at hk_eq; exact hk_eq.symm

lemma mem_support_len_two {m : ℕ} (C : FullPathCover G m) {i : Fin m}
    (h2 : (C.p i).length = 2) {v : V} (hv : v ∈ (C.p i).support.toFinset) :
    v = C.u i ∨ v = (C.p i).getVert 1 ∨ v = C.w i := by
  obtain ⟨k, hk_eq, hk_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hv)
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · left; simpa [Walk.getVert_zero] using hk_eq.symm
  · right; left; exact hk_eq.symm
  · right; right; rw [← h2, Walk.getVert_length] at hk_eq; exact hk_eq.symm

theorem exists_min_cover_one_long (hconn : G.Connected) {m : ℕ} (hm : 2 ≤ m)
    (C : FullPathCover G m) (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ m + 2) :
    ∃ (C' : FullPathCover G m) (i₀ : Fin m),
      0 < (C'.p i₀).length ∧ ∀ i : Fin m, i ≠ i₀ → (C'.p i).length = 0 := by
  let L : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => 0 < (C.p i).length)
  have hL_le2 : L.card ≤ 2 := by
    have hacyc := isAcyclic_of_induce_deg_le_one G (endsSet_deg_le_one G hm C hmin)
    have hbound := hf (endsSet G C) hacyc
    rw [endsSet_card_eq G C] at hbound
    change m + L.card ≤ m + 2 at hbound
    omega
  have hL_pos : 0 < L.card := by
    by_contra h0
    have hL_empty : ∀ i : Fin m, (C.p i).length = 0 := by
      intro i; by_contra hne
      have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      have : 0 < L.card := Finset.card_pos.mpr ⟨i, hiL⟩
      omega
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hS_ne : ({C.u i0} : Finset V).Nonempty := Finset.singleton_nonempty _
    have hS_ne_all : ∃ v : V, v ∉ ({C.u i0} : Finset V) :=
      ⟨C.u i1, by simp [u_ne_of_ne G C hi01.symm]⟩
    obtain ⟨x, hx, z, hz, hxz⟩ := exists_edge_crossing G hconn hS_ne hS_ne_all
    rw [Finset.mem_singleton] at hx; subst hx
    obtain ⟨j, hj⟩ := C.cover z
    have hzj : z = C.u j := mem_support_len_zero G C (hL_empty j) hj
    have hji0 : i0 ≠ j := by
      intro h; subst h; exact hz (by simp [hzj])
    exact (min_pathCover_ends_no_edges G hm C hmin hji0).2.2.1 (hzj ▸ hxz)
  have hcase : L.card = 1 ∨ L.card = 2 := by omega
  rcases hcase with hL1 | hL2
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hL1
    refine ⟨C, i₀, ?_, ?_⟩
    · have : i₀ ∈ L := by rw [hi₀]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
    · intro i hi
      by_contra hne
      have : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hi₀, Finset.mem_singleton] at this
      exact hi this
  · obtain ⟨i₀, i₁, h01, hL_eq⟩ := Finset.card_eq_two.mp hL2
    have hi₀_pos : 0 < (C.p i₀).length := by
      have : i₀ ∈ L := by rw [hL_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hi₁_pos : 0 < (C.p i₁).length := by
      have : i₁ ∈ L := by rw [hL_eq]; simp
      exact (Finset.mem_filter.mp this).2
    have hothers_zero : ∀ j : Fin m, j ≠ i₀ → j ≠ i₁ → (C.p j).length = 0 := by
      intro j hj0 hj1
      by_contra hne
      have hjL : j ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hne⟩
      rw [hL_eq] at hjL
      simp [hj0, hj1] at hjL
    have hE_card : (endsSet G C).card = m + 2 := by
      rw [endsSet_card_eq G C]; change m + L.card = m + 2; omega
    have htri : ∀ x : V, x ∉ endsSet G C →
        (G.Adj (C.w i₀) (C.u i₀) ∧ G.Adj x (C.u i₀) ∧ G.Adj x (C.w i₀)) ∨
        (G.Adj (C.w i₁) (C.u i₁) ∧ G.Adj x (C.u i₁) ∧ G.Adj x (C.w i₁)) := by
      intro x hx
      have hcard_ins : (insert x (endsSet G C)).card = m + 3 := by
        rw [Finset.card_insert_of_notMem hx, hE_card]
      have hcyc : ¬ (G.induce ((insert x (endsSet G C) : Finset V) : Set V)).IsAcyclic := by
        intro ha; have := hf _ ha; omega
      obtain ⟨a, ha, b, hb, hab, hxa, hxb⟩ :=
        insert_into_deg_le_one_has_triangle G hx (endsSet_deg_le_one G hm C hmin) hcyc
      have hpair : ∃ i : Fin m, (a = C.u i ∧ b = C.w i) ∨ (a = C.w i ∧ b = C.u i) := by
        rcases (mem_endsSet_iff G C a).mp ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        rcases (mem_endsSet_iff G C b).mp hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · by_cases hij : i = j
          · subst hij; exact absurd hab (G.loopless.irrefl _)
          · exact absurd hab (min_pathCover_ends_no_edges G hm C hmin hij).2.2.1
        · by_cases hij : i = j
          · subst hij; exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
          · exact absurd hab (min_pathCover_ends_no_edges G hm C hmin hij).2.1
        · by_cases hij : i = j
          · subst hij; exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
          · exact absurd hab (min_pathCover_ends_no_edges G hm C hmin hij).1
        · by_cases hij : i = j
          · subst hij; exact absurd hab (G.loopless.irrefl _)
          · exact absurd hab (min_pathCover_ends_no_edges G hm C hmin hij).2.2.2
      obtain ⟨i, hi⟩ := hpair
      have hi_pos : 0 < (C.p i).length := by
        by_contra hle
        have h0 : (C.p i).length = 0 := by omega
        have heq := (u_eq_w_iff_len_zero G C i).mpr h0
        rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact G.loopless.irrefl _ (heq ▸ hab)
      have hiL : i ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_pos⟩
      rw [hL_eq] at hiL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hiL
      rcases hiL with rfl | rfl
      · left; rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab.symm, hxa, hxb⟩
        · exact ⟨hab, hxb, hxa⟩
      · right; rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hab.symm, hxa, hxb⟩
        · exact ⟨hab, hxb, hxa⟩

    have hasym : ∀ (a b : Fin m), a ≠ b →
        0 < (C.p a).length → 0 < (C.p b).length →
        (∀ j : Fin m, j ≠ a → j ≠ b → (C.p j).length = 0) →
        G.Adj (C.w a) (C.u a) → ¬ G.Adj (C.w b) (C.u b) →
        (∀ x : V, x ∉ endsSet G C → G.Adj x (C.u a) ∧ G.Adj x (C.w a)) →
        ∃ (C' : FullPathCover G m) (k₀ : Fin m),
          0 < (C'.p k₀).length ∧ ∀ i : Fin m, i ≠ k₀ → (C'.p i).length = 0 := by
      intro a b hab ha_pos hb_pos hoth hclose_a hno_b hall_a
      have hb_ne1 : (C.p b).length ≠ 1 := by
        intro h1
        have hadj := (C.p b).adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero, show 0 + 1 = (C.p b).length by omega, Walk.getVert_length] at hadj
        exact hno_b hadj.symm
      have hb_lt3 : (C.p b).length < 3 := by
        by_contra hge
        have hy_notE : (C.p b).getVert 1 ∉ endsSet G C :=
          getVert_not_mem_endsSet G C b (by omega) (by omega)
        have hy'_notE : (C.p b).getVert 2 ∉ endsSet G C :=
          getVert_not_mem_endsSet G C b (by omega) (by omega)
        have hl : G.Adj ((C.p b).getVert 1) (C.u a) := (hall_a _ hy_notE).1
        have hr : G.Adj (C.w a) ((C.p b).getVert 2) := (hall_a _ hy'_notE).2.symm
        obtain ⟨q, hq_path, hq_supp⟩ :=
          splice_into_path G (C.p a) (C.hp a) (C.p b) (C.hp b) (C.disj a b hab)
            (k := 1) (by omega) hl hr
        exact hmin (merge_via_path G hm C hab.symm q hq_path (by rw [hq_supp, Finset.union_comm]))
      have hb_eq2 : (C.p b).length = 2 := by omega
      let y : V := (C.p b).getVert 1
      have hSa_ne : (C.p a).support.toFinset.Nonempty :=
        ⟨C.u a, List.mem_toFinset.mpr (Walk.start_mem_support _)⟩
      have hSa_prop : ∃ v : V, v ∉ (C.p a).support.toFinset :=
        ⟨C.u b, fun h => Finset.disjoint_left.mp (C.disj a b hab) h
          (List.mem_toFinset.mpr (Walk.start_mem_support _))⟩
      obtain ⟨x, hx, z, hz, hxz⟩ := exists_edge_crossing G hconn hSa_ne hSa_prop
      have hz_notE : z ∉ endsSet G C := by
        intro hmem
        rcases (mem_endsSet_iff G C z).mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩
        · by_cases hja : a = j
          · subst hja; rw [hj] at hz; exact hz (List.mem_toFinset.mpr (Walk.start_mem_support _))
          · exact (cycle_reroute_no_other_end_edge G hm C hmin hja hclose_a hx).1 (hj ▸ hxz)
        · by_cases hja : a = j
          · subst hja; rw [hj] at hz; exact hz (List.mem_toFinset.mpr (Walk.end_mem_support _))
          · exact (cycle_reroute_no_other_end_edge G hm C hmin hja hclose_a hx).2 (hj ▸ hxz)
      have hz_eq_y : z = y := by
        obtain ⟨j, hj⟩ := C.cover z
        by_cases hja : j = a
        · subst hja; exact absurd hj hz
        · by_cases hjb : j = b
          · subst hjb
            rcases mem_support_len_two G C hb_eq2 hj with hzu | hzy | hzw
            · exact absurd (by rw [hzu]; exact (mem_endsSet_iff G C _).mpr (Or.inl ⟨j, rfl⟩)) hz_notE
            · exact hzy
            · exact absurd (by rw [hzw]; exact (mem_endsSet_iff G C _).mpr (Or.inr ⟨j, rfl⟩)) hz_notE
          · have hzu := mem_support_len_zero G C (hoth j hja hjb) hj
            exact absurd (by rw [hzu]; exact (mem_endsSet_iff G C _).mpr (Or.inl ⟨j, rfl⟩)) hz_notE
      subst hz_eq_y
      obtain ⟨idx, hidx_eq, hidx_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hx)
      obtain ⟨t, qr, hqr_path, hqr_supp⟩ :=
        cycle_reroute_start_at G (C.p a) (C.hp a) hclose_a hidx_le
      let qr' : G.Walk x t := qr.copy hidx_eq rfl
      have hqr'_path : qr'.IsPath := by
        rw [Walk.isPath_def, Walk.support_copy]; exact hqr_path.support_nodup
      have hqr'_supp : qr'.support.toFinset = (C.p a).support.toFinset := by
        rw [Walk.support_copy, hqr_supp]
      have huy : G.Adj (C.u b) y := by
        have := (C.p b).adj_getVert_succ (i := 0) (by omega)
        simpa [Walk.getVert_zero, y] using this
      let q1 : G.Walk (C.u b) t := Walk.cons huy (Walk.cons hxz.symm qr')
      let q2 : G.Walk (C.w b) (C.w b) := Walk.nil
      have hpb_supp : (C.p b).support.toFinset = {C.u b, y, C.w b} := by
        ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact mem_support_len_two G C hb_eq2
        · rintro (rfl | rfl | rfl)
          · exact List.mem_toFinset.mpr (Walk.start_mem_support _)
          · exact List.mem_toFinset.mpr (Walk.getVert_mem_support _ 1)
          · exact List.mem_toFinset.mpr (Walk.end_mem_support _)
      have hub_ne_y : C.u b ≠ y := by
        intro h; exact hz_notE (by rw [← h]; exact (mem_endsSet_iff G C _).mpr (Or.inl ⟨b, rfl⟩))
      have hwb_ne_y : C.w b ≠ y := by
        intro h; exact hz_notE (by rw [← h]; exact (mem_endsSet_iff G C _).mpr (Or.inr ⟨b, rfl⟩))
      have hub_ne_wb : C.u b ≠ C.w b := by
        intro h; have := (u_eq_w_iff_len_zero G C b).mp h; omega
      have hq1_path : q1.IsPath := by
        rw [Walk.isPath_def]
        have hsupp : q1.support = C.u b :: y :: qr'.support := rfl
        rw [hsupp, List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, hqr'_path.support_nodup⟩
        · intro hmem; rcases List.mem_cons.mp hmem with h1 | h2
          · exact hub_ne_y h1
          · exact Finset.disjoint_left.mp (C.disj a b hab)
              (hqr'_supp ▸ List.mem_toFinset.mpr h2)
              (List.mem_toFinset.mpr (Walk.start_mem_support _))
        · intro hmem
          exact Finset.disjoint_left.mp (C.disj a b hab)
            (hqr'_supp ▸ List.mem_toFinset.mpr hmem)
            (List.mem_toFinset.mpr (Walk.getVert_mem_support _ 1))
      have hq2_path : q2.IsPath := Walk.IsPath.nil
      have hdisj12 : Disjoint q1.support.toFinset q2.support.toFinset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hvw : v = C.w b := by simpa [q2] using hv2
        subst hvw
        have hsupp1 : q1.support = C.u b :: y :: qr'.support := rfl
        have : C.w b ∈ C.u b :: y :: qr'.support := by simpa [hsupp1] using hv1
        rcases List.mem_cons.mp this with h1 | h2
        · exact hub_ne_wb h1.symm
        · rcases List.mem_cons.mp h2 with h3 | h4
          · exact hwb_ne_y h3
          · exact Finset.disjoint_left.mp (C.disj a b hab)
              (hqr'_supp ▸ List.mem_toFinset.mpr h4)
              (List.mem_toFinset.mpr (Walk.end_mem_support _))
      have hunion : q1.support.toFinset ∪ q2.support.toFinset =
          (C.p a).support.toFinset ∪ (C.p b).support.toFinset := by
        ext v; rw [hpb_supp]
        have hq1m : v ∈ q1.support.toFinset ↔ v = C.u b ∨ v = y ∨ v ∈ (C.p a).support.toFinset := by
          have hsq1 : q1.support = C.u b :: y :: qr'.support := rfl
          rw [List.mem_toFinset, hsq1, List.mem_cons, List.mem_cons, ← List.mem_toFinset, hqr'_supp]
        have hq2m : v ∈ q2.support.toFinset ↔ v = C.w b := by
          change v ∈ [C.w b].toFinset ↔ v = C.w b
          rw [List.mem_toFinset, List.mem_singleton]
        rw [Finset.mem_union, Finset.mem_union, hq1m, hq2m, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl | h) | rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rintro (h | rfl | rfl | rfl)
          · exact Or.inl (Or.inr (Or.inr h))
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inr rfl
      refine ⟨replace_two_paths G C hab q1 hq1_path q2 hq2_path hdisj12 hunion, a, ?_, ?_⟩
      · rw [replace_two_paths_length_eq G C hab q1 hq1_path q2 hq2_path hdisj12 hunion a, ite_eq_left rfl]
        simp [q1]
      · intro i hia
        rw [replace_two_paths_length_eq G C hab q1 hq1_path q2 hq2_path hdisj12 hunion i, ite_eq_right hia]
        by_cases hib : i = b
        · subst hib; rw [ite_eq_left rfl]; rfl
        · rw [ite_eq_right hib]; exact hoth i hia hib

    by_cases h0c : G.Adj (C.w i₀) (C.u i₀)
    · by_cases h1c : G.Adj (C.w i₁) (C.u i₁)
      ·
        by_cases hm3 : 3 ≤ m
        ·
          have hcard_pair : ({i₀, i₁} : Finset (Fin m)).card = 2 := by simp [h01]
          have hne_pair : (Finset.univ \ ({i₀, i₁} : Finset (Fin m))).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hcard_pair]
            omega
          obtain ⟨ℓ, hℓ⟩ := hne_pair
          have hℓ0 : ℓ ≠ i₀ := by intro h; subst h; simp at hℓ
          have hℓ1 : ℓ ≠ i₁ := by intro h; subst h; simp at hℓ
          have hS_ne : ({C.u ℓ} : Finset V).Nonempty := Finset.singleton_nonempty _
          have hS_prop : ∃ v : V, v ∉ ({C.u ℓ} : Finset V) :=
            ⟨C.u i₀, by simp [u_ne_of_ne G C hℓ0.symm]⟩
          obtain ⟨x, hx, z, hz, hxz⟩ := exists_edge_crossing G hconn hS_ne hS_prop
          rw [Finset.mem_singleton] at hx; subst hx
          obtain ⟨j, hj⟩ := C.cover z
          by_cases hj0 : j = i₀
          · subst hj0
            exact absurd hxz.symm (cycle_reroute_no_other_end_edge G hm C hmin hℓ0.symm h0c hj).1
          · by_cases hj1 : j = i₁
            · subst hj1
              exact absurd hxz.symm (cycle_reroute_no_other_end_edge G hm C hmin hℓ1.symm h1c hj).1
            · have hzu := mem_support_len_zero G C (hothers_zero j hj0 hj1) hj
              have hjℓ : ℓ ≠ j := by
                intro h; subst h; exact hz (by simp [hzu])
              exact absurd (hzu ▸ hxz) (min_pathCover_ends_no_edges G hm C hmin hjℓ).2.2.1
        ·
          have hSa_ne : (C.p i₀).support.toFinset.Nonempty :=
            ⟨C.u i₀, List.mem_toFinset.mpr (Walk.start_mem_support _)⟩
          have hSa_prop : ∃ v : V, v ∉ (C.p i₀).support.toFinset :=
            ⟨C.u i₁, fun h => Finset.disjoint_left.mp (C.disj i₀ i₁ h01) h
              (List.mem_toFinset.mpr (Walk.start_mem_support _))⟩
          obtain ⟨x, hx, z, hz, hxz⟩ := exists_edge_crossing G hconn hSa_ne hSa_prop
          obtain ⟨j, hj⟩ := C.cover z
          have hj_eq : j = i₁ := by
            by_contra hne
            have h0 : j ≠ i₀ := by intro h; subst h; exact hz hj
            have hL_all : (Finset.univ : Finset (Fin m)) = {i₀, i₁} := by
              symm; apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
              rw [Finset.card_fin, show ({i₀, i₁} : Finset (Fin m)).card = 2 by simp [h01]]
              omega
            have hj_mem : j ∈ ({i₀, i₁} : Finset (Fin m)) := by rw [← hL_all]; exact Finset.mem_univ _
            simp [h0, hne] at hj_mem
          subst hj_eq
          obtain ⟨k0, hk0_eq, hk0_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hx)
          obtain ⟨t0, q0, hq0_p, hq0_s⟩ := cycle_reroute_start_at G (C.p i₀) (C.hp i₀) h0c hk0_le
          obtain ⟨k1, hk1_eq, hk1_le⟩ := Walk.mem_support_iff_exists_getVert.mp (List.mem_toFinset.mp hj)
          obtain ⟨t1, q1, hq1_p, hq1_s⟩ := cycle_reroute_start_at G (C.p j) (C.hp j) h1c hk1_le
          let q0' : G.Walk t0 x := (q0.copy hk0_eq rfl).reverse
          let q1' : G.Walk z t1 := q1.copy hk1_eq rfl
          let merged : G.Walk t0 t1 := q0'.append (Walk.cons hxz q1')
          have hmerged_p : merged.IsPath := by
            rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append]
            refine ⟨?_, ?_, ?_⟩
            · rw [Walk.support_reverse, List.nodup_reverse, Walk.support_copy]; exact hq0_p.support_nodup
            · rw [Walk.support_copy]; exact hq1_p.support_nodup
            · intro a ha b hb hab; subst hab
              have ha0 : a ∈ (C.p i₀).support.toFinset := by
                rw [← hq0_s]; simpa [q0', Walk.support_reverse, Walk.support_copy] using ha
              have hb1 : a ∈ (C.p j).support.toFinset := by
                rw [← hq1_s]; simpa [q1', Walk.support_copy] using hb
              exact Finset.disjoint_left.mp (C.disj i₀ j h01) ha0 hb1
          have hmerged_s : merged.support.toFinset =
              (C.p i₀).support.toFinset ∪ (C.p j).support.toFinset := by
            ext v
            simp only [merged, q0', q1', List.mem_toFinset, Finset.mem_union,
              Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
              Walk.support_reverse, List.mem_reverse, Walk.support_copy, ← hq0_s, ← hq1_s]
            constructor
            · rintro (h | rfl | h)
              · exact Or.inl h
              · exact Or.inl (by rw [← List.mem_toFinset, hq0_s]; exact hx)
              · exact Or.inr h
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inr h)
          exact absurd (merge_via_path G hm C h01 merged hmerged_p hmerged_s) hmin
      ·
        exact hasym i₀ i₁ h01 hi₀_pos hi₁_pos hothers_zero h0c h1c
          (fun x hx => (htri x hx).resolve_right (fun h => h1c h.1) |>.2)
    ·
      by_cases h1c : G.Adj (C.w i₁) (C.u i₁)
      · exact hasym i₁ i₀ h01.symm hi₁_pos hi₀_pos
          (fun j h1 h0 => hothers_zero j h0 h1) h1c h0c
          (fun x hx => (htri x hx).resolve_left (fun h => h0c h.1) |>.2)
      ·
        have hlen_le1 : ∀ i : Fin m, (C.p i).length ≤ 1 := by
          intro i; by_contra hgt
          have hnotE := getVert_not_mem_endsSet G C i (k := 1) (by omega) (by omega)
          rcases htri _ hnotE with h | h
          · exact h0c h.1
          · exact h1c h.1
        have hi₀_eq1 : (C.p i₀).length = 1 := by have := hlen_le1 i₀; omega
        have hadj := (C.p i₀).adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero, show 0 + 1 = (C.p i₀).length by omega, Walk.getVert_length] at hadj
        exact absurd hadj.symm h0c

theorem one_long_ends_indep_card (hconn : G.Connected) {m : ℕ} (hm : 2 ≤ m)
    (C : FullPathCover G m) (hmin : ¬ ∃ _C' : FullPathCover G (m - 1), True)
    {i₀ : Fin m} (hpos : 0 < (C.p i₀).length)
    (hothers : ∀ i : Fin m, i ≠ i₀ → (C.p i).length = 0) :
    (endsSet G C).card = m + 1 ∧ G.IsIndepSet (endsSet G C : Set V) := by
  have hcard : (endsSet G C).card = m + 1 := by
    rw [endsSet_card_eq G C]
    have hfilt : Finset.univ.filter (fun i : Fin m => 0 < (C.p i).length) = {i₀} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi; by_contra hne; have := hothers i hne; omega
      · intro h; subst h; exact hpos
    rw [hfilt, Finset.card_singleton]
  have hno_close : ¬ G.Adj (C.w i₀) (C.u i₀) := by
    intro hclose
    have hne_s : (Finset.univ \ ({i₀} : Finset (Fin m))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_fin,
        Finset.card_singleton]; omega
    obtain ⟨ℓ, hℓ⟩ := hne_s
    have hℓ0 : ℓ ≠ i₀ := by intro h; subst h; simp at hℓ
    have hS_ne : ({C.u ℓ} : Finset V).Nonempty := Finset.singleton_nonempty _
    have hS_prop : ∃ v : V, v ∉ ({C.u ℓ} : Finset V) :=
      ⟨C.u i₀, by simp [u_ne_of_ne G C hℓ0.symm]⟩
    obtain ⟨x, hx, z, hz, hxz⟩ := exists_edge_crossing G hconn hS_ne hS_prop
    rw [Finset.mem_singleton] at hx; subst hx
    obtain ⟨j, hj⟩ := C.cover z
    by_cases hj0 : j = i₀
    · subst hj0
      exact (cycle_reroute_no_other_end_edge G hm C hmin hℓ0.symm hclose hj).1 hxz.symm
    · have hzu := mem_support_len_zero G C (hothers j hj0) hj
      have hjℓ : ℓ ≠ j := by intro h; subst h; exact hz (by simp [hzu])
      exact (min_pathCover_ends_no_edges G hm C hmin hjℓ).2.2.1 (hzu ▸ hxz)
  refine ⟨hcard, ?_⟩
  intro a ha b hb hab hadj
  rcases (mem_endsSet_iff G C a).mp ha with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
  rcases (mem_endsSet_iff G C b).mp hb with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · by_cases hij : i = j
    · subst hij; exact hab rfl
    · exact (min_pathCover_ends_no_edges G hm C hmin hij).2.2.1 hadj
  · by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = i₀
      · subst hi0; exact hno_close hadj.symm
      · have heq := (u_eq_w_iff_len_zero G C i).mpr (hothers i hi0)
        exact hab heq
    · exact (min_pathCover_ends_no_edges G hm C hmin hij).2.1 hadj
  · by_cases hij : i = j
    · subst hij
      by_cases hi0 : i = i₀
      · subst hi0; exact hno_close hadj
      · have heq := (u_eq_w_iff_len_zero G C i).mpr (hothers i hi0)
        exact hab heq.symm
    · exact (min_pathCover_ends_no_edges G hm C hmin hij).1 hadj
  · by_cases hij : i = j
    · subst hij; exact hab rfl
    · exact (min_pathCover_ends_no_edges G hm C hmin hij).2.2.2 hadj

end ForestCoverBipartiteR1Reduction
