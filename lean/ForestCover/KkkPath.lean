-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteKkkPath

open SimpleGraph

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hall_match_indep_to_part {k m : ℕ}
    (hno_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k)
    {A : Finset V} (hcardA : A.card = k)
    (hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    {u : Fin m → V} (hu_inj : Function.Injective u)
    (hu_out : ∀ j : Fin m, u j ∉ A)
    (hind_u : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (u i) (u j)) :
    ∃ a : Fin m → V, Function.Injective a ∧ (∀ j : Fin m, a j ∈ A) ∧
      (∀ j : Fin m, G.Adj (u j) (a j)) := by
  classical
  let N : Fin m → Finset V := fun j => A.filter (fun x => G.Adj (u j) x)
  have hhall : ∀ s : Finset (Fin m), s.card ≤ (s.biUnion N).card := by
    intro s
    let U : Finset V := s.biUnion N
    have hU_sub : U ⊆ A := by
      intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_filter.mp hj).1
    let su : Finset V := s.image u
    let I : Finset V := su ∪ (A \ U)
    have hdisj : Disjoint su (A \ U) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact hu_out j (Finset.mem_sdiff.mp hA).1
    have hindI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      intro x hx y hy
      simp only [I, Finset.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hij : i = j
        · subst hij; exact G.loopless.irrefl _
        · exact hind_u i j hij
      · obtain ⟨i, his, rfl⟩ := Finset.mem_image.mp hx
        intro hadj
        have hmem : y ∈ U := Finset.mem_biUnion.mpr
          ⟨i, his, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hy).1, hadj⟩⟩
        exact (Finset.mem_sdiff.mp hy).2 hmem
      · obtain ⟨j, hjs, rfl⟩ := Finset.mem_image.mp hy
        intro hadj
        have hmem : x ∈ U := Finset.mem_biUnion.mpr
          ⟨j, hjs, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hadj.symm⟩⟩
        exact (Finset.mem_sdiff.mp hx).2 hmem
      · exact hindA x (Finset.mem_sdiff.mp hx).1 y (Finset.mem_sdiff.mp hy).1
    have hcard_le : I.card ≤ k := hno_ind I hindI
    have hcard_I : I.card = s.card + (k - U.card) := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hu_inj,
        Finset.card_sdiff_of_subset hU_sub, hcardA]
    have hU_le : U.card ≤ k := hcardA ▸ Finset.card_le_card hU_sub
    show s.card ≤ U.card
    omega
  obtain ⟨a, ha_inj, ha_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hhall
  exact ⟨a, ha_inj, fun j => (Finset.mem_filter.mp (ha_mem j)).1,
    fun j => (Finset.mem_filter.mp (ha_mem j)).2⟩

lemma path_append_edge {a b c d : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath)
    (hbc : G.Adj b c)
    (hdisj : Disjoint p.support.toFinset q.support.toFinset) :
    ∃ r : G.Walk a d, r.IsPath ∧
      r.support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
  let r : G.Walk a d := p.append (Walk.cons hbc q)
  have hsupp : r.support = p.support ++ q.support := by
    simp [r, Walk.support_append]
  have hr : r.IsPath := by
    rw [Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨hp.support_nodup, hq.support_nodup, fun x hx y hy hxy => ?_⟩
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr hx) (hxy ▸ List.mem_toFinset.mpr hy)
  refine ⟨r, hr, ?_⟩
  ext x
  simp [hsupp]

lemma path_wrap_ab {a u w b : V}
    (q : G.Walk u w) (hq : q.IsPath)
    (hau : G.Adj a u) (hwb : G.Adj w b)
    (hab : a ≠ b)
    (ha_out : a ∉ q.support.toFinset)
    (hb_out : b ∉ q.support.toFinset) :
    ∃ r : G.Walk a b, r.IsPath ∧
      r.support.toFinset = insert a (insert b q.support.toFinset) := by
  have hq_snoc : ∃ q' : G.Walk u b, q'.IsPath ∧
      q'.support.toFinset = insert b q.support.toFinset := by
    let q' : G.Walk u b := q.append (Walk.cons hwb Walk.nil)
    have hsupp : q'.support = q.support ++ [b] := by
      simp [q', Walk.support_append]
    have hq'_p : q'.IsPath := by
      rw [Walk.isPath_def, hsupp, List.nodup_append]
      refine ⟨hq.support_nodup, List.nodup_singleton b, fun x hx y hy hxy => ?_⟩
      have hyb : y = b := List.mem_singleton.mp hy
      rw [hyb] at hxy
      exact hb_out (List.mem_toFinset.mpr (hxy ▸ hx))
    refine ⟨q', hq'_p, ?_⟩
    ext x
    simp [hsupp]
  obtain ⟨q', hq', hq's⟩ := hq_snoc
  let r : G.Walk a b := Walk.cons hau q'
  have ha_q' : a ∉ q'.support := by
    intro hm
    have := hq's ▸ List.mem_toFinset.mpr hm
    simp only [Finset.mem_insert] at this
    rcases this with rfl | hmem
    · exact hab rfl
    · exact ha_out hmem
  have hr : r.IsPath := by
    rw [Walk.isPath_def]
    exact List.nodup_cons.mpr ⟨ha_q', hq'.support_nodup⟩
  refine ⟨r, hr, ?_⟩
  ext x
  simp [r, Walk.support_cons, hq's]

theorem stitch_kkk_segments {k : ℕ} (hk : 1 ≤ k)
    (a b : Fin k → V)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_disj : ∀ i j : Fin k, a i ≠ b j)
    (hkk : ∀ i j : Fin k, G.Adj (a i) (b j))
    (T : Fin k → Finset V)
    (hseg : ∀ i : Fin k, ∃ r : G.Walk (a i) (b i), r.IsPath ∧
      r.support.toFinset = insert (a i) (insert (b i) (T i)))
    (hT_out_a : ∀ i j : Fin k, a j ∉ T i)
    (hT_out_b : ∀ i j : Fin k, b j ∉ T i)
    (hT_disj : ∀ i j : Fin k, i ≠ j → Disjoint (T i) (T j)) :
    ∃ r : G.Walk (a ⟨0, by omega⟩) (b ⟨k - 1, by omega⟩), r.IsPath ∧
      r.support.toFinset =
        (Finset.univ.image a ∪ Finset.univ.image b) ∪ Finset.univ.biUnion T := by
  have hprefix : ∀ (t : ℕ) (ht : t < k),
      ∃ r : G.Walk (a ⟨0, by omega⟩) (b ⟨t, ht⟩), r.IsPath ∧
        r.support.toFinset = Finset.univ.biUnion (fun i : Fin k =>
          if i.val ≤ t then insert (a i) (insert (b i) (T i)) else ∅) := by
    intro t
    induction t with
    | zero =>
      intro ht
      obtain ⟨r0, hr0, hr0s⟩ := hseg ⟨0, ht⟩
      refine ⟨r0, hr0, ?_⟩
      rw [hr0s]
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hx
        exact ⟨⟨0, ht⟩, by simp only [ite_eq_left (Nat.le_refl 0)]; exact hx⟩
      · rintro ⟨i, hi⟩
        by_cases h0 : i.val ≤ 0
        · have heq : i = ⟨0, ht⟩ := Fin.ext (by dsimp only; omega)
          rw [ite_eq_left h0, heq] at hi; exact hi
        · rw [ite_eq_right h0] at hi; exact (Finset.notMem_empty _ hi).elim
    | succ t ih =>
      intro ht
      obtain ⟨rp, hrp, hrps⟩ := ih (by omega)
      obtain ⟨rs, hrs, hrss⟩ := hseg ⟨t + 1, ht⟩
      have hdisj_ps : Disjoint rp.support.toFinset rs.support.toFinset := by
        rw [hrps, hrss]
        refine Finset.disjoint_left.mpr ?_
        intro x hxp hxs
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hxp
        by_cases hle : i.val ≤ t
        · rw [ite_eq_left hle] at hi
          have hne_i : i ≠ ⟨t + 1, ht⟩ := fun heq => by
            have := congrArg (fun z : Fin k => z.val) heq; dsimp only at this; omega
          simp only [Finset.mem_insert] at hi hxs
          rcases hi with rfl | rfl | hiT
          · rcases hxs with h | h | h
            · exact hne_i (ha_inj h)
            · exact hab_disj i ⟨t + 1, ht⟩ h
            · exact hT_out_a ⟨t + 1, ht⟩ i h
          · rcases hxs with h | h | h
            · exact hab_disj ⟨t + 1, ht⟩ i h.symm
            · exact hne_i (hb_inj h)
            · exact hT_out_b ⟨t + 1, ht⟩ i h
          · rcases hxs with rfl | rfl | hT
            · exact hT_out_a i ⟨t + 1, ht⟩ hiT
            · exact hT_out_b i ⟨t + 1, ht⟩ hiT
            · exact Finset.disjoint_left.mp (hT_disj i ⟨t + 1, ht⟩ hne_i) hiT hT
        · rw [ite_eq_right hle] at hi; exact Finset.notMem_empty _ hi
      have hlink : G.Adj (b ⟨t, by omega⟩) (a ⟨t + 1, ht⟩) := (hkk ⟨t + 1, ht⟩ ⟨t, by omega⟩).symm
      obtain ⟨r, hr, hrs⟩ := path_append_edge G rp hrp rs hrs hlink hdisj_ps
      refine ⟨r, hr, ?_⟩
      rw [hrs, hrps, hrss]
      ext x
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨i, hi⟩ | hx)
        · by_cases hle : i.val ≤ t
          · rw [ite_eq_left hle] at hi
            exact ⟨i, by rw [ite_eq_left (by omega : i.val ≤ t + 1)]; exact hi⟩
          · rw [ite_eq_right hle] at hi; exact (Finset.notMem_empty _ hi).elim
        · exact ⟨⟨t + 1, ht⟩, by rw [ite_eq_left (Nat.le_refl _)]; exact hx⟩
      · rintro ⟨i, hi⟩
        by_cases hle : i.val ≤ t + 1
        · rw [ite_eq_left hle] at hi
          by_cases hle' : i.val ≤ t
          · exact Or.inl ⟨i, by rw [ite_eq_left hle']; exact hi⟩
          · have heq : i = ⟨t + 1, ht⟩ := Fin.ext (by dsimp only; omega)
            rw [heq] at hi; exact Or.inr hi
        · rw [ite_eq_right hle] at hi; exact (Finset.notMem_empty _ hi).elim
  obtain ⟨r, hr, hrs⟩ := hprefix (k - 1) (by omega)
  refine ⟨r, hr, ?_⟩
  rw [hrs]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨i, hi⟩
    rw [ite_eq_left (by omega : i.val ≤ k - 1)] at hi
    simp only [Finset.mem_insert] at hi
    rcases hi with rfl | rfl | hiT
    · exact Or.inl (Or.inl ⟨i, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
    · exact Or.inr ⟨i, hiT⟩
  · rintro ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, hiT⟩)
    · exact ⟨i, by rw [ite_eq_left (by omega : i.val ≤ k - 1)]; simp⟩
    · exact ⟨i, by rw [ite_eq_left (by omega : i.val ≤ k - 1)]; simp⟩
    · exact ⟨i, by rw [ite_eq_left (by omega : i.val ≤ k - 1)]; simp [hiT]⟩

theorem kkk_path_cover_hamiltonian {k m : ℕ} (hk : 1 ≤ k) (hm_le : m ≤ k)
    {A B : Finset V} (hcardA : A.card = k) (hcardB : B.card = k)
    (hdisj : Disjoint A B)
    (hkk : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {u w : Fin m → V}
    (q : ∀ j : Fin m, G.Walk (u j) (w j))
    (hq : ∀ j : Fin m, (q j).IsPath)
    (hq_out_A : ∀ j : Fin m, ∀ x ∈ (q j).support.toFinset, x ∉ A)
    (hq_out_B : ∀ j : Fin m, ∀ x ∈ (q j).support.toFinset, x ∉ B)
    (hq_disj : ∀ i j : Fin m, i ≠ j →
      Disjoint (q i).support.toFinset (q j).support.toFinset)
    (hq_cover : ∀ x : V, x ∉ A → x ∉ B → ∃ j : Fin m, x ∈ (q j).support.toFinset)
    {ma mb : Fin m → V}
    (hma_inj : Function.Injective ma) (hma_mem : ∀ j : Fin m, ma j ∈ A)
    (hma_adj : ∀ j : Fin m, G.Adj (u j) (ma j))
    (hmb_inj : Function.Injective mb) (hmb_mem : ∀ j : Fin m, mb j ∈ B)
    (hmb_adj : ∀ j : Fin m, G.Adj (w j) (mb j)) :
    ∃ s t : V, ∃ r : G.Walk s t, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  classical
  let Am : Finset V := Finset.univ.image ma
  let Bm : Finset V := Finset.univ.image mb
  have hAm_sub : Am ⊆ A := by
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hma_mem j
  have hBm_sub : Bm ⊆ B := by
    intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hmb_mem j
  have hAr_card : (A \ Am).card = k - m := by
    rw [Finset.card_sdiff_of_subset hAm_sub, hcardA, Finset.card_image_of_injective _ hma_inj,
      Finset.card_univ, Fintype.card_fin]
  have hBr_card : (B \ Bm).card = k - m := by
    rw [Finset.card_sdiff_of_subset hBm_sub, hcardB, Finset.card_image_of_injective _ hmb_inj,
      Finset.card_univ, Fintype.card_fin]
  let eAr : Fin (k - m) ≃ ↥(A \ Am) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hAr_card)).symm
  let eBr : Fin (k - m) ≃ ↥(B \ Bm) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hBr_card)).symm
  let a : Fin k → V := fun i =>
    if h : i.val < m then ma ⟨i.val, h⟩ else (eAr ⟨i.val - m, by omega⟩).val
  let b : Fin k → V := fun i =>
    if h : i.val < m then mb ⟨i.val, h⟩ else (eBr ⟨i.val - m, by omega⟩).val
  have ha_mem : ∀ i : Fin k, a i ∈ A := by
    intro i; dsimp [a]; split_ifs with h
    · exact hma_mem _
    · exact (Finset.mem_sdiff.mp (eAr _).property).1
  have hb_mem : ∀ i : Fin k, b i ∈ B := by
    intro i; dsimp [b]; split_ifs with h
    · exact hmb_mem _
    · exact (Finset.mem_sdiff.mp (eBr _).property).1
  have ha_inj : Function.Injective a := by
    intro i j hij
    dsimp [a] at hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · rw [dite_eq_left hi, dite_eq_left hj] at hij
      exact Fin.ext (congrArg (fun z : Fin m => z.val) (hma_inj hij))
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      have hnot := (Finset.mem_sdiff.mp (eAr ⟨j.val - m, by omega⟩).property).2
      exact (hnot (hij ▸ Finset.mem_image_of_mem ma (Finset.mem_univ (⟨i.val, hi⟩ : Fin m)))).elim
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      have hnot := (Finset.mem_sdiff.mp (eAr ⟨i.val - m, by omega⟩).property).2
      exact (hnot (hij.symm ▸ Finset.mem_image_of_mem ma (Finset.mem_univ (⟨j.val, hj⟩ : Fin m)))).elim
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have h := congrArg (fun z : Fin (k - m) => z.val) (eAr.injective (Subtype.ext hij))
      dsimp only at h
      exact Fin.ext (by omega)
  have hb_inj : Function.Injective b := by
    intro i j hij
    dsimp [b] at hij
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · rw [dite_eq_left hi, dite_eq_left hj] at hij
      exact Fin.ext (congrArg (fun z : Fin m => z.val) (hmb_inj hij))
    · rw [dite_eq_left hi, dite_eq_right hj] at hij
      have hnot := (Finset.mem_sdiff.mp (eBr ⟨j.val - m, by omega⟩).property).2
      exact (hnot (hij ▸ Finset.mem_image_of_mem mb (Finset.mem_univ (⟨i.val, hi⟩ : Fin m)))).elim
    · rw [dite_eq_right hi, dite_eq_left hj] at hij
      have hnot := (Finset.mem_sdiff.mp (eBr ⟨i.val - m, by omega⟩).property).2
      exact (hnot (hij.symm ▸ Finset.mem_image_of_mem mb (Finset.mem_univ (⟨j.val, hj⟩ : Fin m)))).elim
    · rw [dite_eq_right hi, dite_eq_right hj] at hij
      have h := congrArg (fun z : Fin (k - m) => z.val) (eBr.injective (Subtype.ext hij))
      dsimp only at h
      exact Fin.ext (by omega)
  let T : Fin k → Finset V := fun i =>
    if h : i.val < m then (q ⟨i.val, h⟩).support.toFinset else ∅
  have hg : ∀ i : Fin k, ∃ r : G.Walk (a i) (b i), r.IsPath ∧
      r.support.toFinset = insert (a i) (insert (b i) (T i)) := by
    intro i
    by_cases h : i.val < m
    · set j : Fin m := ⟨i.val, h⟩
      have ha_eq : a i = ma j := by simp [a, h, j]
      have hb_eq : b i = mb j := by simp [b, h, j]
      have hT_eq : T i = (q j).support.toFinset := by simp [T, h, j]
      have hne_ab : ma j ≠ mb j := fun heq =>
        Finset.disjoint_left.mp hdisj (hma_mem j) (heq ▸ hmb_mem j)
      have hma_out : ma j ∉ (q j).support.toFinset := fun hm =>
        hq_out_A j (ma j) hm (hma_mem j)
      have hmb_out : mb j ∉ (q j).support.toFinset := fun hm =>
        hq_out_B j (mb j) hm (hmb_mem j)
      obtain ⟨r, hr, hrs⟩ := path_wrap_ab G (q j) (hq j) (hma_adj j).symm (hmb_adj j)
        hne_ab hma_out hmb_out
      refine ⟨r.copy ha_eq.symm hb_eq.symm,
        by rw [Walk.isPath_def, Walk.support_copy]; exact hr.support_nodup, ?_⟩
      rw [Walk.support_copy, hrs, ha_eq, hb_eq, hT_eq]
    · simp only [T, dite_eq_right h]
      have hadj : G.Adj (a i) (b i) := hkk _ (ha_mem i) _ (hb_mem i)
      refine ⟨Walk.cons hadj Walk.nil, ?_, ?_⟩
      · rw [Walk.isPath_def]
        simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_or, List.nodup_nil, and_true, not_false_eq_true]
        exact hadj.ne
      · ext z
        simp only [List.mem_toFinset, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_insert, Finset.notMem_empty]
  obtain ⟨r, hr, hrs⟩ := stitch_kkk_segments G hk a b ha_inj hb_inj
    (fun i j heq => Finset.disjoint_left.mp hdisj (ha_mem i) (heq ▸ hb_mem j))
    (fun i j => hkk _ (ha_mem i) _ (hb_mem j))
    T hg
    (fun i j => by
      dsimp [T]; split_ifs with h
      · exact fun hm => hq_out_A ⟨i.val, h⟩ (a j) hm (ha_mem j)
      · exact Finset.notMem_empty _)
    (fun i j => by
      dsimp [T]; split_ifs with h
      · exact fun hm => hq_out_B ⟨i.val, h⟩ (b j) hm (hb_mem j)
      · exact Finset.notMem_empty _)
    (fun i j hne => by
      dsimp [T]; split_ifs with hi hj
      · exact hq_disj ⟨i.val, hi⟩ ⟨j.val, hj⟩ (fun heq => by
          have := congrArg Fin.val heq; exact hne (Fin.ext this))
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _)
  refine ⟨a ⟨0, by omega⟩, b ⟨k - 1, by omega⟩, r, hr, ?_⟩
  rw [hrs]
  ext z
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
    iff_true]
  by_cases hzA : z ∈ A
  · have hA_eq : Finset.univ.image a = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ha_mem i
      · rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin, hcardA]
    exact Or.inl (Or.inl (Finset.mem_image.mp (hA_eq.symm ▸ hzA) |>.imp fun i h => h.2))
  · by_cases hzB : z ∈ B
    · have hB_eq : Finset.univ.image b = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hb_mem i
        · rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin, hcardB]
      exact Or.inl (Or.inr (Finset.mem_image.mp (hB_eq.symm ▸ hzB) |>.imp fun i h => h.2))
    · obtain ⟨j, hj⟩ := hq_cover z hzA hzB
      refine Or.inr ⟨⟨j.val, by omega⟩, ?_⟩
      simp [T, j.isLt, hj]

theorem kkk_indep_ends_hamiltonian {k m : ℕ} (hk : 1 ≤ k)
    (hno_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k)
    {A B : Finset V} (hcardA : A.card = k) (hcardB : B.card = k)
    (hdisj : Disjoint A B)
    (hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hindB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (hkk : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y)
    {u w : Fin m → V}
    (hu_inj : Function.Injective u) (hw_inj : Function.Injective w)
    (hind_u : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (u i) (u j))
    (hind_w : ∀ i j : Fin m, i ≠ j → ¬ G.Adj (w i) (w j))
    (q : ∀ j : Fin m, G.Walk (u j) (w j))
    (hq : ∀ j : Fin m, (q j).IsPath)
    (hq_out_A : ∀ j : Fin m, ∀ x ∈ (q j).support.toFinset, x ∉ A)
    (hq_out_B : ∀ j : Fin m, ∀ x ∈ (q j).support.toFinset, x ∉ B)
    (hq_disj : ∀ i j : Fin m, i ≠ j →
      Disjoint (q i).support.toFinset (q j).support.toFinset)
    (hq_cover : ∀ x : V, x ∉ A → x ∉ B → ∃ j : Fin m, x ∈ (q j).support.toFinset) :
    ∃ s t : V, ∃ r : G.Walk s t, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  have hm_le : m ≤ k := by
    have hcard := hno_ind (Finset.univ.image u) (by
      intro x hx y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hij : i = j
      · subst hij; exact G.loopless.irrefl _
      · exact hind_u i j hij)
    rw [Finset.card_image_of_injective _ hu_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  obtain ⟨ma, hma_inj, hma_mem, hma_adj⟩ := hall_match_indep_to_part G hno_ind hcardA hindA
    hu_inj (fun j => hq_out_A j (u j) (List.mem_toFinset.mpr (q j).start_mem_support)) hind_u
  obtain ⟨mb, hmb_inj, hmb_mem, hmb_adj⟩ := hall_match_indep_to_part G hno_ind hcardB hindB
    hw_inj (fun j => hq_out_B j (w j) (List.mem_toFinset.mpr (q j).end_mem_support)) hind_w
  exact kkk_path_cover_hamiltonian G hk hm_le hcardA hcardB hdisj hkk
    q hq hq_out_A hq_out_B hq_disj hq_cover
    hma_inj hma_mem hma_adj hmb_inj hmb_mem hmb_adj

end ForestCoverBipartiteKkkPath
