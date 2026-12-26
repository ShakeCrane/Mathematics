-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

open SimpleGraph
open scoped Classical

namespace ForestCoverBipartiteK1D3Q2

variable {V : Type*} [Fintype V] [DecidableEq V]

private def sep10b (a b : Fin 10) : Bool :=
  (a.val != b.val) && (a.val + 1 != b.val) && (b.val + 1 != a.val)

private def checkNoExtraS (a1i a2i : List (Fin 10)) : Bool :=
  a1i.all fun x1a => a2i.all fun x1b =>
  a1i.all fun x2a => a2i.all fun x2b =>
    if !(sep10b x1a x2a && sep10b x1a x2b && sep10b x1b x2a && sep10b x1b x2b) then true
    else
      (a2i.all fun sa => a2i.all fun sb =>
        !(sa.val != sb.val &&
          sep10b x1a sa && sep10b x1b sa && sep10b x2a sa && sep10b x2b sa &&
          sep10b x1a sb && sep10b x1b sb && sep10b x2a sb && sep10b x2b sb)) &&
      (a1i.all fun sa => a1i.all fun sb =>
        !(sa.val != sb.val &&
          sep10b x1a sa && sep10b x1b sa && sep10b x2a sa && sep10b x2b sa &&
          sep10b x1a sb && sep10b x1b sb && sep10b x2a sb && sep10b x2b sb))

theorem check_d3q2_t0r0 : checkNoExtraS [1, 3, 5, 7] [2, 4, 6, 8] = true := by rfl
theorem check_d3q2_t1r0 : checkNoExtraS [2, 4, 6, 8] [3, 5, 7] = true := by rfl
theorem check_d3q2_t1r1 : checkNoExtraS [3, 5, 7] [2, 4, 6, 8] = true := by rfl
theorem check_d3q2_t2r0 : checkNoExtraS [3, 5, 7] [1, 4, 6, 8] = true := by rfl
theorem check_d3q2_t2r1 : checkNoExtraS [1, 3, 5, 7] [4, 6, 8] = true := by rfl
theorem check_d3q2_t3r0 : checkNoExtraS [2, 4, 6, 8] [1, 5, 7] = true := by rfl
theorem check_d3q2_t3r1 : checkNoExtraS [2, 5, 7] [1, 4, 6, 8] = true := by rfl
theorem check_d3q2_t4r0 : checkNoExtraS [2, 5, 7] [1, 3, 6, 8] = true := by rfl
theorem check_d3q2_t4r1 : checkNoExtraS [1, 3, 5, 7] [2, 6, 8] = true := by rfl

private theorem sep10b_of_prop {a b : Fin 10}
    (h : a ≠ b ∧ a.val + 1 ≠ b.val ∧ b.val + 1 ≠ a.val) : sep10b a b = true := by
  simp only [sep10b, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨fun hv => h.1 (Fin.ext hv), h.2.1⟩, h.2.2⟩

theorem r3_k1_d3_q2_no_extra_singleton {G : SimpleGraph V}
    (v : Fin 10 → V) (a1i a2i : List (Fin 10))
    (hcheck : checkNoExtraS a1i a2i = true)
    (x₁ x₂ s : V)
    (hx1a : ∃ i ∈ a1i, G.Adj x₁ (v i))
    (hx1b : ∃ i ∈ a2i, G.Adj x₁ (v i))
    (hx2a : ∃ j ∈ a1i, G.Adj x₂ (v j))
    (hx2b : ∃ j ∈ a2i, G.Adj x₂ (v j))
    (h12 : ∀ i j : Fin 10, G.Adj x₁ (v i) → G.Adj x₂ (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (h1s : ∀ i k : Fin 10, G.Adj x₁ (v i) → G.Adj s (v k) →
      i ≠ k ∧ i.val + 1 ≠ k.val ∧ k.val + 1 ≠ i.val)
    (h2s : ∀ j k : Fin 10, G.Adj x₂ (v j) → G.Adj s (v k) →
      j ≠ k ∧ j.val + 1 ≠ k.val ∧ k.val + 1 ≠ j.val)
    (hs :
      (∃ sa sb : Fin 10, sa ≠ sb ∧ sa ∈ a2i ∧ sb ∈ a2i ∧ G.Adj s (v sa) ∧ G.Adj s (v sb)) ∨
      (∃ sa sb : Fin 10, sa ≠ sb ∧ sa ∈ a1i ∧ sb ∈ a1i ∧ G.Adj s (v sa) ∧ G.Adj s (v sb))) :
    False := by
  obtain ⟨x1a, hx1a_m, hax1a⟩ := hx1a
  obtain ⟨x1b, hx1b_m, hax1b⟩ := hx1b
  obtain ⟨x2a, hx2a_m, hax2a⟩ := hx2a
  obtain ⟨x2b, hx2b_m, hax2b⟩ := hx2b
  simp only [checkNoExtraS, List.all_eq_true] at hcheck
  have hc := hcheck x1a hx1a_m x1b hx1b_m x2a hx2a_m x2b hx2b_m
  simp only [sep10b_of_prop (h12 _ _ hax1a hax2a), sep10b_of_prop (h12 _ _ hax1a hax2b),
             sep10b_of_prop (h12 _ _ hax1b hax2a), sep10b_of_prop (h12 _ _ hax1b hax2b),
             Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
             Bool.and_eq_true, List.all_eq_true] at hc
  rcases hs with ⟨sa, sb, hsne, hsa_m, hsb_m, hasa, hasb⟩ | ⟨sa, sb, hsne, hsa_m, hsb_m, hasa, hasb⟩
  · have hbad := hc.1 sa hsa_m sb hsb_m
    have hne : sa.val ≠ sb.val := fun hv => hsne (Fin.ext hv)
    simp [hne,
      sep10b_of_prop (h1s _ _ hax1a hasa), sep10b_of_prop (h1s _ _ hax1b hasa),
      sep10b_of_prop (h2s _ _ hax2a hasa), sep10b_of_prop (h2s _ _ hax2b hasa),
      sep10b_of_prop (h1s _ _ hax1a hasb), sep10b_of_prop (h1s _ _ hax1b hasb),
      sep10b_of_prop (h2s _ _ hax2a hasb), sep10b_of_prop (h2s _ _ hax2b hasb)] at hbad
  · have hbad := hc.2 sa hsa_m sb hsb_m
    have hne : sa.val ≠ sb.val := fun hv => hsne (Fin.ext hv)
    simp [hne,
      sep10b_of_prop (h1s _ _ hax1a hasa), sep10b_of_prop (h1s _ _ hax1b hasa),
      sep10b_of_prop (h2s _ _ hax2a hasa), sep10b_of_prop (h2s _ _ hax2b hasa),
      sep10b_of_prop (h1s _ _ hax1a hasb), sep10b_of_prop (h1s _ _ hax1b hasb),
      sep10b_of_prop (h2s _ _ hax2a hasb), sep10b_of_prop (h2s _ _ hax2b hasb)] at hbad

theorem r3_k1_d3_q2_forest_seven {G : SimpleGraph V}
    {A₁ : Finset V} (hcard : 5 ≤ A₁.card)
    {x₁ x₂ : V} (hx1 : x₁ ∉ A₁) (hx2 : x₂ ∉ A₁)
    (hne : x₁ ≠ x₂) (hnadj : ¬ G.Adj x₁ x₂)
    (hA1 : G.IsIndepSet (A₁ : Set V))
    (hdisj : ∀ w ∈ A₁, ¬ (G.Adj x₁ w ∧ G.Adj x₂ w)) :
    ∃ F : Finset V, 7 ≤ F.card ∧ (G.induce (F : Set V)).IsAcyclic := by
  have hF_ac : (G.induce ((insert x₁ (insert x₂ A₁) : Finset V) : Set V)).IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hmem : ∀ i : ℕ, (c.getVert i).val = x₁ ∨ (c.getVert i).val = x₂ ∨ (c.getVert i).val ∈ A₁ := by
      intro i
      have h := (c.getVert i).property
      simp only [Finset.mem_coe, Finset.mem_insert] at h
      exact h
    have hadj : ∀ i : ℕ, i < c.length → G.Adj (c.getVert i).val (c.getVert (i + 1)).val :=
      fun i hi => c.adj_getVert_succ hi
    have hget_tail : ∀ j : ℕ, (hj : j < c.length) →
        c.support.tail[j]'(by simp [c.length_support]; omega) = c.getVert (j + 1) := by
      intro j hj
      rw [List.getElem_tail, Walk.getVert_eq_support_getElem c (by omega)]
    have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
    have hno_A1 : ∀ i : ℕ, 1 ≤ i → i + 1 ≤ c.length → (c.getVert i).val ∉ A₁ := by
      intro i hi1 hi2 hiA
      have hprev : G.Adj (c.getVert (i - 1)).val (c.getVert i).val := by
        have h := hadj (i - 1) (by omega)
        rwa [show i - 1 + 1 = i by omega] at h
      have hnext : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := hadj i (by omega)
      have hne_i : (c.getVert (i - 1)).val ≠ (c.getVert (i + 1)).val := by
        intro heq
        have hsub : c.getVert (i - 1) = c.getVert (i + 1) := Subtype.ext heq
        by_cases h2 : i + 1 < c.length
        · by_cases hi_eq : i = 1
          · have hsub0 : c.getVert 0 = c.getVert 2 := by simpa [hi_eq] using hsub
            have hlast2 : c.getVert c.length = c.getVert 2 :=
              (Walk.getVert_length c).trans ((Walk.getVert_zero c).symm.trans hsub0)
            have hfin := hinj (a₁ := ⟨1, by simp [c.length_support]; omega⟩)
              (a₂ := ⟨c.length - 1, by simp [c.length_support]; omega⟩)
              ((hget_tail 1 (by omega)).trans
                (hlast2.symm.trans ((congrArg c.getVert (by omega)).trans (hget_tail (c.length - 1) (by omega)).symm)))
            have : (1 : ℕ) = c.length - 1 := congrArg Fin.val hfin
            omega
          · have hfin := hinj (a₁ := ⟨i - 2, by simp [c.length_support]; omega⟩)
              (a₂ := ⟨i, by simp [c.length_support]; omega⟩)
              ((hget_tail (i - 2) (by omega)).trans
                ((congrArg c.getVert (by omega)).trans (hsub.trans (hget_tail i (by omega)).symm)))
            have : i - 2 = i := congrArg Fin.val hfin
            omega
        · have hlast : i + 1 = c.length := by omega
          have hsub0 : c.getVert (i - 1) = c.getVert c.length := by rwa [← hlast]
          have hfin := hinj (a₁ := ⟨i - 2, by simp [c.length_support]; omega⟩)
            (a₂ := ⟨c.length - 1, by simp [c.length_support]; omega⟩)
            ((hget_tail (i - 2) (by omega)).trans
              ((congrArg c.getVert (by omega)).trans (hsub0.trans ((congrArg c.getVert (by omega)).trans (hget_tail (c.length - 1) (by omega)).symm))))
          have : i - 2 = c.length - 1 := congrArg Fin.val hfin
          omega
      have hmp := hmem (i - 1)
      have hmn := hmem (i + 1)
      generalize (c.getVert (i - 1)).val = up at hmp hprev hne_i
      generalize (c.getVert i).val = ui at hiA hprev hnext
      generalize (c.getVert (i + 1)).val = un at hmn hnext hne_i
      rcases hmp with rfl | rfl | hp
      · rcases hmn with rfl | rfl | hn
        · exact hne_i rfl
        · exact hdisj ui hiA ⟨hprev, hnext.symm⟩
        · exact hA1 hiA hn (G.ne_of_adj hnext) hnext
      · rcases hmn with rfl | rfl | hn
        · exact hdisj ui hiA ⟨hnext.symm, hprev⟩
        · exact hne_i rfl
        · exact hA1 hiA hn (G.ne_of_adj hnext) hnext
      · exact hA1 hp hiA (G.ne_of_adj hprev) hprev
    have h12 := hadj 1 (by omega)
    have h1 := hmem 1
    have h2 := hmem 2
    have h1n := hno_A1 1 (by omega) (by omega)
    have h2n := hno_A1 2 (by omega) (by omega)
    generalize (c.getVert 1).val = u1 at h1 h12 h1n
    generalize (c.getVert 2).val = u2 at h2 h12 h2n
    rcases h1 with rfl | rfl | h1A
    · rcases h2 with rfl | rfl | h2A
      · exact G.loopless.irrefl _ h12
      · exact hnadj h12
      · exact h2n h2A
    · rcases h2 with rfl | rfl | h2A
      · exact hnadj h12.symm
      · exact G.loopless.irrefl _ h12
      · exact h2n h2A
    · exact h1n h1A
  have hx1_not : x₁ ∉ insert x₂ A₁ := by simp [Finset.mem_insert, hne, hx1]
  refine ⟨insert x₁ (insert x₂ A₁), ?_, hF_ac⟩
  rw [Finset.card_insert_of_notMem hx1_not, Finset.card_insert_of_notMem hx2]
  omega

end ForestCoverBipartiteK1D3Q2
