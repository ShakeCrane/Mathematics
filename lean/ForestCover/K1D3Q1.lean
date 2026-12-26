-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

open SimpleGraph
open scoped Classical

namespace ForestCoverBipartiteK1D3Q1

variable {V : Type*} [Fintype V] [DecidableEq V]

private def sep10b (a b : Fin 10) : Bool :=
  (a.val != b.val) && (a.val + 1 != b.val) && (b.val + 1 != a.val)

private def twoPairsOk (xa xb : Fin 10) (p1 p2 : List (Fin 10)) : Bool :=
  p1.all fun a => p1.all fun b =>
  p2.all fun c => p2.all fun d =>
    !(a.val != b.val && c.val != d.val &&
      sep10b xa a && sep10b xb a && sep10b xa b && sep10b xb b &&
      sep10b xa c && sep10b xb c && sep10b xa d && sep10b xb d &&
      sep10b a c && sep10b a d && sep10b b c && sep10b b d)

private def checkD3Q1NoTwoS (a1i a2i : List (Fin 10)) : Bool :=
  a1i.all fun xa => a2i.all fun xb =>
    twoPairsOk xa xb a1i a1i &&
    twoPairsOk xa xb a1i a2i &&
    twoPairsOk xa xb a2i a2i

theorem check_d3q1_t0r0 : checkD3Q1NoTwoS [1, 3, 5, 7] [2, 4, 6, 8] = true := by rfl
theorem check_d3q1_t1r0 : checkD3Q1NoTwoS [2, 4, 6, 8] [3, 5, 7] = true := by rfl
theorem check_d3q1_t1r1 : checkD3Q1NoTwoS [3, 5, 7] [2, 4, 6, 8] = true := by rfl
theorem check_d3q1_t2r0 : checkD3Q1NoTwoS [3, 5, 7] [1, 4, 6, 8] = true := by rfl
theorem check_d3q1_t2r1 : checkD3Q1NoTwoS [1, 3, 5, 7] [4, 6, 8] = true := by rfl
theorem check_d3q1_t3r0 : checkD3Q1NoTwoS [2, 4, 6, 8] [1, 5, 7] = true := by rfl
theorem check_d3q1_t3r1 : checkD3Q1NoTwoS [2, 5, 7] [1, 4, 6, 8] = true := by rfl
theorem check_d3q1_t4r0 : checkD3Q1NoTwoS [2, 5, 7] [1, 3, 6, 8] = true := by rfl
theorem check_d3q1_t4r1 : checkD3Q1NoTwoS [1, 3, 5, 7] [2, 6, 8] = true := by rfl

private theorem sep10b_of_prop {a b : Fin 10}
    (h : a ≠ b ∧ a.val + 1 ≠ b.val ∧ b.val + 1 ≠ a.val) : sep10b a b = true := by
  simp only [sep10b, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨fun hv => h.1 (Fin.ext hv), h.2.1⟩, h.2.2⟩

omit [Fintype V] [DecidableEq V] in
private theorem no_pair_in_pools {G : SimpleGraph V}
    (v : Fin 10 → V) (x s t : V)
    (xa xb : Fin 10) (p1 p2 : List (Fin 10))
    (hok : twoPairsOk xa xb p1 p2 = true)
    (haxa : G.Adj x (v xa)) (haxb : G.Adj x (v xb))
    (hxs : ∀ i j : Fin 10, G.Adj x (v i) → G.Adj s (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hxt : ∀ i j : Fin 10, G.Adj x (v i) → G.Adj t (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hst : ∀ i j : Fin 10, G.Adj s (v i) → G.Adj t (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hs : ∃ a b : Fin 10, a ≠ b ∧ a ∈ p1 ∧ b ∈ p1 ∧ G.Adj s (v a) ∧ G.Adj s (v b))
    (ht : ∃ c d : Fin 10, c ≠ d ∧ c ∈ p2 ∧ d ∈ p2 ∧ G.Adj t (v c) ∧ G.Adj t (v d)) :
    False := by
  obtain ⟨a, b, hab, ha_m, hb_m, ha, hb⟩ := hs
  obtain ⟨c, d, hcd, hc_m, hd_m, hc, hd⟩ := ht
  simp only [twoPairsOk, List.all_eq_true] at hok
  have hbad := hok a ha_m b hb_m c hc_m d hd_m
  have h1 : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
  have h2 : c.val ≠ d.val := fun hv => hcd (Fin.ext hv)
  simp [h1, h2,
    sep10b_of_prop (hxs _ _ haxa ha), sep10b_of_prop (hxs _ _ haxb ha),
    sep10b_of_prop (hxs _ _ haxa hb), sep10b_of_prop (hxs _ _ haxb hb),
    sep10b_of_prop (hxt _ _ haxa hc), sep10b_of_prop (hxt _ _ haxb hc),
    sep10b_of_prop (hxt _ _ haxa hd), sep10b_of_prop (hxt _ _ haxb hd),
    sep10b_of_prop (hst _ _ ha hc), sep10b_of_prop (hst _ _ ha hd),
    sep10b_of_prop (hst _ _ hb hc), sep10b_of_prop (hst _ _ hb hd)] at hbad

omit [Fintype V] [DecidableEq V] in

theorem r3_k1_d3_q1_s_sum_le_one {G : SimpleGraph V}
    (v : Fin 10 → V) (a1i a2i : List (Fin 10))
    (hcheck : checkD3Q1NoTwoS a1i a2i = true)
    (x s t : V)
    (hxa : ∃ i ∈ a1i, G.Adj x (v i))
    (hxb : ∃ j ∈ a2i, G.Adj x (v j))
    (hxs : ∀ i j : Fin 10, G.Adj x (v i) → G.Adj s (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hxt : ∀ i j : Fin 10, G.Adj x (v i) → G.Adj t (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hst : ∀ i j : Fin 10, G.Adj s (v i) → G.Adj t (v j) →
      i ≠ j ∧ i.val + 1 ≠ j.val ∧ j.val + 1 ≠ i.val)
    (hs :
      (∃ a b : Fin 10, a ≠ b ∧ a ∈ a1i ∧ b ∈ a1i ∧ G.Adj s (v a) ∧ G.Adj s (v b)) ∨
      (∃ a b : Fin 10, a ≠ b ∧ a ∈ a2i ∧ b ∈ a2i ∧ G.Adj s (v a) ∧ G.Adj s (v b)))
    (ht :
      (∃ c d : Fin 10, c ≠ d ∧ c ∈ a1i ∧ d ∈ a1i ∧ G.Adj t (v c) ∧ G.Adj t (v d)) ∨
      (∃ c d : Fin 10, c ≠ d ∧ c ∈ a2i ∧ d ∈ a2i ∧ G.Adj t (v c) ∧ G.Adj t (v d))) :
    False := by
  obtain ⟨xa, hxa_m, haxa⟩ := hxa
  obtain ⟨xb, hxb_m, haxb⟩ := hxb
  simp only [checkD3Q1NoTwoS, List.all_eq_true, Bool.and_eq_true] at hcheck
  obtain ⟨⟨h11, h12⟩, h22⟩ := hcheck xa hxa_m xb hxb_m
  rcases hs with hs1 | hs2 <;> rcases ht with ht1 | ht2
  · exact no_pair_in_pools v x s t xa xb a1i a1i h11 haxa haxb hxs hxt hst hs1 ht1
  · exact no_pair_in_pools v x s t xa xb a1i a2i h12 haxa haxb hxs hxt hst hs1 ht2
  · exact no_pair_in_pools v x t s xa xb a1i a2i h12 haxa haxb hxt hxs
      (fun i j h1 h2 => let h := hst j i h2 h1; ⟨h.1.symm, h.2.2, h.2.1⟩) ht1 hs2
  · exact no_pair_in_pools v x s t xa xb a2i a2i h22 haxa haxb hxs hxt hst hs2 ht2

omit [Fintype V] in

theorem r3_k1_d3_q1_forest_seven_no_nb {G : SimpleGraph V}
    {I : Finset V} (hcard : 5 ≤ I.card)
    {x y : V} (hxI : x ∉ I) (hyI : y ∉ I) (hxy : x ≠ y)
    (hI : G.IsIndepSet (I : Set V))
    (hy_no : ∀ w ∈ I, ¬ G.Adj y w) :
    ∃ F : Finset V, 7 ≤ F.card ∧ (G.induce (F : Set V)).IsAcyclic := by
  have hF_ac : (G.induce ((insert y (insert x I) : Finset V) : Set V)).IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hget_mod : ∀ k : ℕ, k = c.length → c.getVert k = c.getVert 0 := by
      intro k hk; subst hk; exact c.getVert_length.trans c.getVert_zero.symm
    have hprev_v : ∀ i : ℕ, i < c.length →
        G.Adj (c.getVert (if i = 0 then c.length - 1 else i - 1)).val (c.getVert i).val := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp only [↓reduceIte]
        have := c.adj_getVert_succ (i := c.length - 1) (by omega)
        have hv : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
          rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
        rw [hv] at this; exact this
      · simp only [hi0, ↓reduceIte]
        have := c.adj_getVert_succ (i := i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at this; exact this
    have hnext_v : ∀ i : ℕ, i < c.length →
        G.Adj (c.getVert i).val (c.getVert (if i + 1 = c.length then 0 else i + 1)).val := by
      intro i hi
      by_cases hi1 : i + 1 = c.length
      · simp only [hi1, ↓reduceIte]
        have := c.adj_getVert_succ (i := i) hi
        rw [hget_mod _ hi1] at this; exact this
      · simp only [hi1, ↓reduceIte]
        exact c.adj_getVert_succ hi
    have hinj : ∀ a b : ℕ, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b := by
      intro a b ha hb heq
      have h := List.nodup_iff_injective_getElem.mp hc.support_nodup
      have hlen_s : c.support.tail.length = c.length := by simp [Walk.length_support]
      have hget : ∀ k : ℕ, (hk : k < c.length) →
          c.support.tail[k]'(by omega) = c.getVert (k + 1) := by
        intro k hk
        simp [List.getElem_tail, Walk.getVert_eq_support_getElem, hk]
      have haux : ∀ p q : ℕ, (hp : p < c.length) → (hq : q < c.length) →
          c.support.tail[p]'(hlen_s.symm ▸ hp) = c.support.tail[q]'(hlen_s.symm ▸ hq) → p = q := by
        intro p q hp hq hpq
        have := @h ⟨p, hlen_s.symm ▸ hp⟩ ⟨q, hlen_s.symm ▸ hq⟩ hpq
        exact congrArg Fin.val this
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · exact ha0.trans hb0.symm
      · exfalso
        have hpq : c.support.tail[c.length - 1]'(by omega) = c.support.tail[b - 1]'(by omega) := by
          rw [hget _ (by omega), hget _ (by omega), hget_mod _ (by omega),
              show b - 1 + 1 = b by omega, ← ha0, heq]
        have := haux (c.length - 1) (b - 1) (by omega) (by omega) hpq; omega
      · exfalso
        have hpq : c.support.tail[a - 1]'(by omega) = c.support.tail[c.length - 1]'(by omega) := by
          rw [hget _ (by omega), hget _ (by omega), show a - 1 + 1 = a by omega,
              heq, hb0, (hget_mod _ (by omega)).symm]
          congr 1; omega
        have := haux (a - 1) (c.length - 1) (by omega) (by omega) hpq; omega
      · have hpq : c.support.tail[a - 1]'(by omega) = c.support.tail[b - 1]'(by omega) := by
          rw [hget _ (by omega), hget _ (by omega),
              show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, heq]
        have := haux (a - 1) (b - 1) (by omega) (by omega) hpq; omega
    have hmem : ∀ i : ℕ, (c.getVert i).val = y ∨ (c.getVert i).val = x ∨ (c.getVert i).val ∈ I := by
      intro i
      have h := (c.getVert i).property
      simp only [Finset.mem_coe, Finset.mem_insert] at h
      exact h
    have hne_step : ∀ i : ℕ, i < c.length → (c.getVert i).val ≠ (c.getVert (i + 1)).val := by
      intro i hi heq
      have hadj : G.Adj (c.getVert i).val (c.getVert (i + 1)).val := c.adj_getVert_succ hi
      rw [heq] at hadj
      exact G.loopless.irrefl _ hadj
    have hno_y : ∀ i : ℕ, i < c.length → (c.getVert i).val ≠ y := by
      intro i hi hyi
      let p := if i = 0 then c.length - 1 else i - 1
      let n := if i + 1 = c.length then 0 else i + 1
      have hp_lt : p < c.length := by dsimp [p]; split_ifs <;> omega
      have hn_lt : n < c.length := by dsimp [n]; split_ifs <;> omega
      have hp_ne_n : p ≠ n := by dsimp [p, n]; split_ifs <;> omega
      have hprev_eq : (c.getVert p).val = x := by
        have hstep := hprev_v i hi
        rw [hyi] at hstep
        rcases hmem p with hp | hp | hp
        · rw [hp] at hstep; exact (G.loopless.irrefl y hstep).elim
        · exact hp
        · exact (hy_no _ hp hstep.symm).elim
      have hnext_eq : (c.getVert n).val = x := by
        have hstep := hnext_v i hi
        rw [hyi] at hstep
        rcases hmem n with hn | hn | hn
        · rw [hn] at hstep; exact (G.loopless.irrefl y hstep).elim
        · exact hn
        · exact (hy_no _ hn hstep).elim
      exact hp_ne_n (hinj p n hp_lt hn_lt (Subtype.ext (hprev_eq.trans hnext_eq.symm)))
    have hex_i : ∀ i : ℕ, i < c.length → (c.getVert i).val = x ∨ (c.getVert i).val ∈ I := by
      intro i hi; exact (hmem i).resolve_left (hno_y i hi)
    have h0 := hex_i 0 (by omega)
    have h1 := hex_i 1 (by omega)
    have h2 := hex_i 2 (by omega)
    rcases h0 with h0x | h0I <;> rcases h1 with h1x | h1I <;> rcases h2 with h2x | h2I
    · exact hne_step 0 (by omega) (h0x.trans h1x.symm)
    · exact hne_step 0 (by omega) (h0x.trans h1x.symm)
    · have := hinj 0 2 (by omega) (by omega) (Subtype.ext (h0x.trans h2x.symm)); omega
    · exact hI h1I h2I (hne_step 1 (by omega)) (c.adj_getVert_succ (by omega))
    · exact hne_step 1 (by omega) (h1x.trans h2x.symm)
    · by_cases hlen3 : c.length = 3
      · have hprev : G.Adj (c.getVert 2).val (c.getVert 0).val := by
          have := c.adj_getVert_succ (i := 2) (by omega)
          have hv : c.getVert 3 = c.getVert 0 := by
            rw [← hlen3]; exact c.getVert_length.trans c.getVert_zero.symm
          rw [hv] at this; exact this
        have hne02 : (c.getVert 2).val ≠ (c.getVert 0).val := by
          intro he
          have := hinj 0 2 (by omega) (by omega) (Subtype.ext he.symm); omega
        exact hI h2I h0I hne02 hprev
      · have h3 := hex_i 3 (by omega)
        rcases h3 with h3x | h3I
        · have := hinj 1 3 (by omega) (by omega) (Subtype.ext (h1x.trans h3x.symm)); omega
        · exact hI h2I h3I (hne_step 2 (by omega)) (c.adj_getVert_succ (by omega))
    · exact hI h0I h1I (hne_step 0 (by omega)) (c.adj_getVert_succ (by omega))
    · exact hI h0I h1I (hne_step 0 (by omega)) (c.adj_getVert_succ (by omega))
  refine ⟨insert y (insert x I), ?_, hF_ac⟩
  have h1 : y ∉ insert x I := by simp [hxy.symm, hyI]
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hxI]
  omega

end ForestCoverBipartiteK1D3Q1
