-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteReduction

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isAcyclic_induce_insert_of_indep {A : Finset V} (x : V)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) :
    (G.induce ((insert x A : Finset V) : Set V)).IsAcyclic := by
  intro v c hc

  have hlen : 3 ≤ c.length := hc.three_le_length
  let u0 : ((insert x A : Finset V) : Set V) := c.getVert 0
  let u1 : ((insert x A : Finset V) : Set V) := c.getVert 1
  let u2 : ((insert x A : Finset V) : Set V) := c.getVert 2
  have hadj01 : G.Adj u0.1 u1.1 := c.adj_getVert_succ (by omega : 0 < c.length)
  have hadj12 : G.Adj u1.1 u2.1 := c.adj_getVert_succ (by omega : 1 < c.length)
  have hne02 : u0 ≠ u2 := by
    intro heq
    have hnodup := hc.support_nodup

    have h1 : c.getVert 0 = c.getVert c.length := by simp
    have hmem2 : (2 : ℕ) ≤ c.length := by omega
    have hget : c.support.tail.Nodup := hnodup

    have h2eq : c.getVert 2 = c.getVert c.length := heq.symm.trans h1
    have hlen_tail : c.support.tail.length = c.length := by simp [SimpleGraph.Walk.length_support]
    have hidx : ∀ i (hi : 1 ≤ i) (hle : i ≤ c.length),
        c.support.tail[i - 1]'(by omega) = c.getVert i := by
      intro i hi hle
      have hsup := c.getVert_eq_support_getElem (by omega : i ≤ c.length)
      rw [hsup]
      simp [List.getElem_tail]
      congr 1; omega
    have hidx_eq : (fun i : Fin c.support.tail.length => c.support.tail[i.1]) ⟨2 - 1, by omega⟩ =
        (fun i : Fin c.support.tail.length => c.support.tail[i.1]) ⟨c.length - 1, by omega⟩ := by
      dsimp only
      rw [hidx 2 (by omega) (by omega), hidx c.length (by omega) (by omega), h2eq]
    have hinj := (List.nodup_iff_injective_getElem.mp hget) hidx_eq
    have := congrArg Fin.val hinj
    dsimp only at this
    omega
  have hu0_ne_x_or_u2 : u0.1 ≠ x ∨ u2.1 ≠ x := by
    by_contra h
    push Not at h
    exact hne02 (Subtype.ext (h.1.trans h.2.symm))
  have mem_A_of_ne_x : ∀ u : ((insert x A : Finset V) : Set V), u.1 ≠ x → u.1 ∈ A := by
    intro u hux
    have hmem : u.1 ∈ insert x A := u.2
    exact (Finset.mem_insert.mp hmem).resolve_left hux
  by_cases hu1 : u1.1 = x
  ·

    let u3 : ((insert x A : Finset V) : Set V) := c.getVert 3
    have hadj23 : G.Adj u2.1 u3.1 := by
      by_cases h3 : 2 < c.length
      · exact c.adj_getVert_succ h3
      · omega
    have hu2_ne_x : u2.1 ≠ x := by
      intro h
      have hloop : G.Adj x x := by simp [hu1, h] at hadj12
      exact G.loopless.irrefl x hloop
    have hu2A : u2.1 ∈ A := mem_A_of_ne_x u2 hu2_ne_x
    have hu3_eq_x : u3.1 = x := by
      by_contra hne
      exact hind u2.1 hu2A u3.1 (mem_A_of_ne_x u3 hne) hadj23
    have hne13 : u1 ≠ u3 := by
      intro heq
      have hlen_tail : c.support.tail.length = c.length := by simp [SimpleGraph.Walk.length_support]
      have hidx : ∀ i (hi : 1 ≤ i) (hle : i ≤ c.length),
          c.support.tail[i - 1]'(by omega) = c.getVert i := by
        intro i hi hle
        rw [c.getVert_eq_support_getElem hle]
        simp [List.getElem_tail]
        congr 1; omega
      have h13 : c.getVert 1 = c.getVert 3 := heq
      have hidx_eq : (fun i : Fin c.support.tail.length => c.support.tail[i.1]) ⟨1 - 1, by omega⟩ =
          (fun i : Fin c.support.tail.length => c.support.tail[i.1]) ⟨3 - 1, by omega⟩ := by
        dsimp only
        rw [hidx 1 (by omega) (by omega), hidx 3 (by omega) (by omega), h13]
      have hinj := (List.nodup_iff_injective_getElem.mp hc.support_nodup) hidx_eq
      have := congrArg Fin.val hinj
      dsimp only at this
      omega
    exact hne13 (Subtype.ext (hu1.trans hu3_eq_x.symm))
  · have hu1A : u1.1 ∈ A := mem_A_of_ne_x u1 hu1
    have hu0_eq_x : u0.1 = x := by
      by_contra hne
      exact hind u0.1 (mem_A_of_ne_x u0 hne) u1.1 hu1A hadj01
    have hu2_eq_x : u2.1 = x := by
      by_contra hne
      exact hind u1.1 hu1A u2.1 (mem_A_of_ne_x u2 hne) hadj12
    exact hne02 (Subtype.ext (hu0_eq_x.trans hu2_eq_x.symm))

theorem exists_forest_two_mul_ge_add_two [Nontrivial V] {S : Finset V}
    (hcol : (G.induce (S : Set V)).Colorable 2) :
    ∃ T : Finset V, (G.induce (T : Set V)).IsAcyclic ∧ S.card + 2 ≤ 2 * T.card := by
  obtain ⟨c⟩ := hcol
  let A0 : Finset V := S.filter (fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = 0)
  let A1 : Finset V := S.filter (fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = 1)
  have hind0 : ∀ u ∈ A0, ∀ v ∈ A0, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hcv⟩ := (Finset.mem_filter.mp hv).2
    exact c.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (hcu.trans hcv.symm)
  have hind1 : ∀ u ∈ A1, ∀ v ∈ A1, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hcu⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hvS, hcv⟩ := (Finset.mem_filter.mp hv).2
    exact c.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (hcu.trans hcv.symm)
  have hdisj : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    obtain ⟨hvS, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    have : (0 : Fin 2) = 1 := hc0.symm.trans hc1
    omega
  have hun : A0 ∪ A1 = S := by
    ext v
    simp only [Finset.mem_union, A0, A1, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      match hcv : c ⟨v, hv⟩ with
      | 0 => exact Or.inl ⟨hv, hv, hcv⟩
      | 1 => exact Or.inr ⟨hv, hv, hcv⟩
  have hcard : A0.card + A1.card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  rcases le_or_gt A1.card A0.card with hle | hlt
  · by_cases h1 : A1.Nonempty
    · obtain ⟨x, hx⟩ := h1
      have hx_not : x ∉ A0 := Finset.disjoint_right.mp hdisj hx
      refine ⟨insert x A0, isAcyclic_induce_insert_of_indep G x hind0, ?_⟩
      rw [Finset.card_insert_of_notMem hx_not]
      omega
    · have hA1_0 : A1.card = 0 := Finset.not_nonempty_iff_eq_empty.mp h1 ▸ rfl
      by_cases hA0_le1 : A0.card ≤ 1
      · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
        have hpair : ∀ u ∈ ({x} : Finset V), ∀ v ∈ ({x} : Finset V), ¬ G.Adj u v := by
          intro u hu v hv
          simp only [Finset.mem_singleton] at hu hv
          rw [hu, hv]; exact G.loopless.irrefl x
        refine ⟨insert y {x}, isAcyclic_induce_insert_of_indep G y hpair, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxy]), Finset.card_singleton]
        omega
      · refine ⟨A0, ?_, by omega⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A0.card)
        have hset : insert x A0 = A0 := Finset.insert_eq_of_mem hx
        rw [← hset]
        exact isAcyclic_induce_insert_of_indep G x hind0
  · by_cases h0 : A0.Nonempty
    · obtain ⟨x, hx⟩ := h0
      have hx_not : x ∉ A1 := Finset.disjoint_left.mp hdisj hx
      refine ⟨insert x A1, isAcyclic_induce_insert_of_indep G x hind1, ?_⟩
      rw [Finset.card_insert_of_notMem hx_not]
      omega
    · have hA0_0 : A0.card = 0 := Finset.not_nonempty_iff_eq_empty.mp h0 ▸ rfl
      by_cases hA1_le1 : A1.card ≤ 1
      · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
        have hpair : ∀ u ∈ ({x} : Finset V), ∀ v ∈ ({x} : Finset V), ¬ G.Adj u v := by
          intro u hu v hv
          simp only [Finset.mem_singleton] at hu hv
          rw [hu, hv]; exact G.loopless.irrefl x
        refine ⟨insert y {x}, isAcyclic_induce_insert_of_indep G y hpair, ?_⟩
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxy]), Finset.card_singleton]
        omega
      · refine ⟨A1, ?_, by omega⟩
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
        have hset : insert x A1 = A1 := Finset.insert_eq_of_mem hx
        rw [← hset]
        exact isAcyclic_induce_insert_of_indep G x hind1

theorem bipartite_add_two_le_two_mul_forest [Nontrivial V] :
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    b + 2 ≤ 2 * f := by
  classical
  dsimp only
  let Sb : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
  let Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hSb_ne : Sb.Nonempty := ⟨0, ∅, rfl, ⟨fun x => by exact (Finset.notMem_empty _ x.2).elim, by
    intro u; exact (Finset.notMem_empty _ u.2).elim⟩⟩
  have hSb_bdd : BddAbove Sb := ⟨Fintype.card V, by
    rintro m ⟨S, rfl, _⟩; exact S.card_le_univ⟩
  have hSf_bdd : BddAbove Sf := ⟨Fintype.card V, by
    rintro k ⟨T, rfl, _⟩; exact T.card_le_univ⟩
  have hmem_b : sSup Sb ∈ Sb := Nat.sSup_mem hSb_ne hSb_bdd
  obtain ⟨S, hScard, hScol⟩ := hmem_b
  obtain ⟨T, hTacyc, hTineq⟩ := exists_forest_two_mul_ge_add_two G hScol
  have hf_ge : T.card ≤ sSup Sf := le_csSup hSf_bdd ⟨T, rfl, hTacyc⟩
  calc sSup Sb + 2 = S.card + 2 := by rw [hScard]
    _ ≤ 2 * T.card := hTineq
    _ ≤ 2 * sSup Sf := Nat.mul_le_mul_left 2 hf_ge

theorem forestCoverBipartite_of_p_le_one [Nontrivial V]
    {p : ℕ} (hp : p ≤ 1) :
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  have h := bipartite_add_two_le_two_mul_forest G
  dsimp only at h ⊢
  omega

theorem forestCoverBipartite_of_p_le_two_odd_b [Nontrivial V]
    {p : ℕ} (hp : p ≤ 2)
    (hodd : Odd (sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2})) :
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  have h := bipartite_add_two_le_two_mul_forest G
  dsimp only at h ⊢
  obtain ⟨k, hk⟩ := hodd
  omega

theorem forestCoverBipartite_p_eq_two_obstruction [Nontrivial V]
    (hfail :
      let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
      2 * f < 2 + b + 1) :
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    ∃ k : ℕ, b = 2 * k ∧ f = k + 1 := by
  have h := bipartite_add_two_le_two_mul_forest G
  dsimp only at h hfail ⊢
  refine ⟨sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} / 2, ?_, ?_⟩ <;> omega

theorem isAcyclic_induce_insert_two_of_common_nbr_le_one {A : Finset V} {x y : V}
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (_hxy : x ≠ y) (hnonadj : ¬ G.Adj x y)
    (hcn : (A.filter (fun a => G.Adj x a ∧ G.Adj y a)).card ≤ 1) :
    (G.induce ((insert x (insert y A) : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hget_ne : ∀ i j : ℕ, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      c.getVert i ≠ c.getVert j := by
    intro i j hi1 hile hj1 hjle hij heq
    have hlen_tail : c.support.tail.length = c.length := by simp [SimpleGraph.Walk.length_support]
    have hidx : ∀ t (ht1 : 1 ≤ t) (htle : t ≤ c.length),
        c.support.tail[t - 1]'(by omega) = c.getVert t := by
      intro t ht1 htle
      rw [c.getVert_eq_support_getElem htle]
      simp [List.getElem_tail]
      congr 1; omega
    have hidx_eq : (fun t : Fin c.support.tail.length => c.support.tail[t.1]) ⟨i - 1, by omega⟩ =
        (fun t : Fin c.support.tail.length => c.support.tail[t.1]) ⟨j - 1, by omega⟩ := by
      dsimp only
      rw [hidx i hi1 hile, hidx j hj1 hjle, heq]
    have hinj := (List.nodup_iff_injective_getElem.mp hc.support_nodup) hidx_eq
    have := congrArg Fin.val hinj
    dsimp only at this
    omega

  have hside : ∀ u w : ((insert x (insert y A) : Finset V) : Set V), G.Adj u.1 w.1 →
      ((u.1 = x ∨ u.1 = y) ↔ ¬ (w.1 = x ∨ w.1 = y)) := by
    intro u w hadj
    constructor
    · rintro (hu | hu) (hw | hw)
      · exact G.loopless.irrefl x (by simp [hu, hw] at hadj)
      · exact hnonadj (by simp [hu, hw] at hadj; exact hadj)
      · exact hnonadj (by simp [hu, hw] at hadj; exact hadj.symm)
      · exact G.loopless.irrefl y (by simp [hu, hw] at hadj)
    · intro hnw
      by_contra hnu
      have hmem_u := Finset.mem_insert.mp (Finset.mem_coe.mp u.2)
      have hmem_w := Finset.mem_insert.mp (Finset.mem_coe.mp w.2)
      have huA : u.1 ∈ A := by
        rcases hmem_u with hu | hu'
        · exact absurd (Or.inl hu) hnu
        · rcases Finset.mem_insert.mp hu' with hu | huA
          · exact absurd (Or.inr hu) hnu
          · exact huA
      have hwA : w.1 ∈ A := by
        rcases hmem_w with hw | hw'
        · exact absurd (Or.inl hw) hnw
        · rcases Finset.mem_insert.mp hw' with hw | hwA
          · exact absurd (Or.inr hw) hnw
          · exact hwA
      exact hind u.1 huA w.1 hwA hadj
  have h_no_three : ¬ (c.length = 3) := by
    intro h3
    have h01 := hside (c.getVert 0) (c.getVert 1) (c.adj_getVert_succ (by omega))
    have h12 := hside (c.getVert 1) (c.getVert 2) (c.adj_getVert_succ (by omega))
    have h23 := hside (c.getVert 2) (c.getVert 3) (c.adj_getVert_succ (by omega))
    have h03 : c.getVert 0 = c.getVert 3 := by rw [← h3]; simp
    rw [← h03] at h23
    by_cases h0 : (c.getVert 0).1 = x ∨ (c.getVert 0).1 = y
    · have h1 := h01.mp h0
      have h2 : (c.getVert 2).1 = x ∨ (c.getVert 2).1 = y := by by_contra h; exact h1 (h12.mpr h)
      exact h23.mp h2 h0
    · have h1 : (c.getVert 1).1 = x ∨ (c.getVert 1).1 = y := by by_contra h; exact h0 (h01.mpr h)
      have h2 := h12.mp h1
      exact h2 (h23.mpr h0)
  have hlen4 : 4 ≤ c.length := by omega
  let u1 := c.getVert 1
  let u2 := c.getVert 2
  let u3 := c.getVert 3
  let u4 := c.getVert 4
  have h12 := hside u1 u2 (c.adj_getVert_succ (by omega))
  have h23 := hside u2 u3 (c.adj_getVert_succ (by omega))
  have h34 := hside u3 u4 (c.adj_getVert_succ (by omega))
  have hne13 : u1.1 ≠ u3.1 := fun h => hget_ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
  have hne24 : u2.1 ≠ u4.1 := fun h => hget_ne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
  have hadj12 : G.Adj u1.1 u2.1 := c.adj_getVert_succ (by omega)
  have hadj23 : G.Adj u2.1 u3.1 := c.adj_getVert_succ (by omega)
  have hadj34 : G.Adj u3.1 u4.1 := c.adj_getVert_succ (by omega)
  have mem_A_of_not_xy : ∀ u : ((insert x (insert y A) : Finset V) : Set V),
      ¬ (u.1 = x ∨ u.1 = y) → u.1 ∈ A := by
    intro u hnu
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp u.2) with hu | hu'
    · exact absurd (Or.inl hu) hnu
    · rcases Finset.mem_insert.mp hu' with hu | huA
      · exact absurd (Or.inr hu) hnu
      · exact huA
  have hcn_card : ∀ a1 a2 : V, a1 ∈ A → a2 ∈ A → a1 ≠ a2 →
      G.Adj x a1 → G.Adj y a1 → G.Adj x a2 → G.Adj y a2 → False := by
    intro a1 a2 ha1 ha2 hne hx1 hy1 hx2 hy2
    have hsub : ({a1, a2} : Finset V) ⊆ A.filter (fun a => G.Adj x a ∧ G.Adj y a) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨ha1, hx1, hy1⟩
      · exact Finset.mem_filter.mpr ⟨ha2, hx2, hy2⟩
    have hc2 := Finset.card_le_card hsub
    rw [Finset.card_pair hne] at hc2
    omega
  by_cases h1 : u1.1 = x ∨ u1.1 = y
  · have h2 : ¬ (u2.1 = x ∨ u2.1 = y) := h12.mp h1
    have h3 : u3.1 = x ∨ u3.1 = y := by
      by_contra h3n; exact h2 (h23.mpr h3n)
    have h4 : ¬ (u4.1 = x ∨ u4.1 = y) := h34.mp h3
    have hu2A : u2.1 ∈ A := mem_A_of_not_xy u2 h2
    have hu4A : u4.1 ∈ A := mem_A_of_not_xy u4 h4
    have hlen_le4 : c.length ≤ 4 := by
      by_contra hgt
      have h45 := hside u4 (c.getVert 5) (c.adj_getVert_succ (by omega))
      have h5xy : (c.getVert 5).1 = x ∨ (c.getVert 5).1 = y := by
        by_contra h5n; exact h4 (h45.mpr h5n)
      have hne15 : u1.1 ≠ (c.getVert 5).1 :=
        fun h => hget_ne 1 5 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
      have hne35 : u3.1 ≠ (c.getVert 5).1 :=
        fun h => hget_ne 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
      rcases h1 with h1x | h1y <;> rcases h3 with h3x | h3y <;> rcases h5xy with h5x | h5y
      · exact hne13 (h1x.trans h3x.symm)
      · exact hne13 (h1x.trans h3x.symm)
      · exact hne15 (h1x.trans h5x.symm)
      · exact hne35 (h3y.trans h5y.symm)
      · exact hne35 (h3x.trans h5x.symm)
      · exact hne15 (h1y.trans h5y.symm)
      · exact hne13 (h1y.trans h3y.symm)
      · exact hne13 (h1y.trans h3y.symm)
    have hlen_eq4 : c.length = 4 := by omega
    have hu40 : u4 = c.getVert 0 := by dsimp [u4]; rw [← hlen_eq4]; simp
    have hadj41 : G.Adj u4.1 u1.1 := by
      rw [hu40]
      exact c.adj_getVert_succ (by omega : 0 < c.length)
    rcases h1 with h1x | h1y <;> rcases h3 with h3x | h3y
    · exact hne13 (h1x.trans h3x.symm)
    · exact hcn_card u2.1 u4.1 hu2A hu4A hne24
        (by simpa [h1x] using hadj12) (by simpa [h3y] using hadj23.symm)
        (by simpa [h1x] using hadj41.symm) (by simpa [h3y] using hadj34)
    · exact hcn_card u2.1 u4.1 hu2A hu4A hne24
        (by simpa [h3x] using hadj23.symm) (by simpa [h1y] using hadj12)
        (by simpa [h3x] using hadj34) (by simpa [h1y] using hadj41.symm)
    · exact hne13 (h1y.trans h3y.symm)
  · have h2 : u2.1 = x ∨ u2.1 = y := by by_contra h; exact h1 (h12.mpr h)
    have h3 : ¬ (u3.1 = x ∨ u3.1 = y) := h23.mp h2
    have h4 : u4.1 = x ∨ u4.1 = y := by by_contra h; exact h3 (h34.mpr h)
    have hu1A : u1.1 ∈ A := mem_A_of_not_xy u1 h1
    have hu3A : u3.1 ∈ A := mem_A_of_not_xy u3 h3
    have hlen_le4 : c.length ≤ 4 := by
      by_contra hgt
      have hne5 : c.length ≠ 5 := by
        intro h5
        have h45 := hside u4 (c.getVert 5) (c.adj_getVert_succ (by omega))
        have h05 : c.getVert 0 = c.getVert 5 := by rw [← h5]; simp
        have h01 := hside (c.getVert 0) u1 (c.adj_getVert_succ (by omega))
        have h0xy : (c.getVert 0).1 = x ∨ (c.getVert 0).1 = y := h01.mpr h1
        rw [h05] at h0xy
        exact h45.mp h4 h0xy
      have h45 := hside u4 (c.getVert 5) (c.adj_getVert_succ (by omega))
      have h56 := hside (c.getVert 5) (c.getVert 6) (c.adj_getVert_succ (by omega))
      have h5n : ¬ ((c.getVert 5).1 = x ∨ (c.getVert 5).1 = y) := h45.mp h4
      have h6xy : (c.getVert 6).1 = x ∨ (c.getVert 6).1 = y := by by_contra h; exact h5n (h56.mpr h)
      have hne24' : u2.1 ≠ u4.1 := hne24
      have hne26 : u2.1 ≠ (c.getVert 6).1 :=
        fun h => hget_ne 2 6 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
      have hne46 : u4.1 ≠ (c.getVert 6).1 :=
        fun h => hget_ne 4 6 (by omega) (by omega) (by omega) (by omega) (by omega) (Subtype.ext h)
      rcases h2 with h2x | h2y <;> rcases h4 with h4x | h4y <;> rcases h6xy with h6x | h6y
      · exact hne24' (h2x.trans h4x.symm)
      · exact hne24' (h2x.trans h4x.symm)
      · exact hne26 (h2x.trans h6x.symm)
      · exact hne46 (h4y.trans h6y.symm)
      · exact hne46 (h4x.trans h6x.symm)
      · exact hne26 (h2y.trans h6y.symm)
      · exact hne24' (h2y.trans h4y.symm)
      · exact hne24' (h2y.trans h4y.symm)
    have hlen_eq4 : c.length = 4 := by omega
    have hu40 : u4 = c.getVert 0 := by dsimp [u4]; rw [← hlen_eq4]; simp
    have hadj41 : G.Adj u4.1 u1.1 := by
      rw [hu40]
      exact c.adj_getVert_succ (by omega : 0 < c.length)
    rcases h2 with h2x | h2y <;> rcases h4 with h4x | h4y
    · exact hne24 (h2x.trans h4x.symm)
    · exact hcn_card u1.1 u3.1 hu1A hu3A hne13
        (by simpa [h2x] using hadj12.symm) (by simpa [h4y] using hadj41)
        (by simpa [h2x] using hadj23) (by simpa [h4y] using hadj34.symm)
    · exact hcn_card u1.1 u3.1 hu1A hu3A hne13
        (by simpa [h4x] using hadj41) (by simpa [h2y] using hadj12.symm)
        (by simpa [h4x] using hadj34.symm) (by simpa [h2y] using hadj23)
    · exact hne24 (h2y.trans h4y.symm)

theorem bipartite_balanced_and_common_nbr_ge_two_of_f_le
    {k : ℕ} (hk : 2 ≤ k)
    (hf : sSup {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic} ≤ k + 1)
    {S : Finset V} (hScard : S.card = 2 * k)
    (col : (G.induce (S : Set V)).Coloring (Fin 2)) :
    let A : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 0 else False)
    let B : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 1 else False)
    A.card = k ∧ B.card = k ∧
    ∀ x ∈ B, ∀ y ∈ B, x ≠ y → 2 ≤ (A.filter (fun a => G.Adj x a ∧ G.Adj y a)).card := by
  dsimp only
  set A : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 0 else False)
  set B : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 1 else False)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨hvS, hc0⟩ := Finset.mem_filter.mp hvA
    obtain ⟨_, hc1⟩ := Finset.mem_filter.mp hvB
    simp only [hvS, ↓reduceDIte] at hc0 hc1
    exact Fin.zero_ne_one (hc0.symm.trans hc1)
  have hunion : A ∪ B = S := by
    ext v
    simp only [Finset.mem_union, A, B, Finset.mem_filter]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      have h01 : col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 := by
        rcases col ⟨v, hv⟩ with ⟨val, hlt⟩
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h01 with h | h
      · exact Or.inl ⟨hv, by simp [hv, h]⟩
      · exact Or.inr ⟨hv, by simp [hv, h]⟩
  have hsum : A.card + B.card = 2 * k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
  have hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hcv⟩ := Finset.mem_filter.mp hv
    simp only [huS, hvS, ↓reduceDIte] at hcu hcv
    exact col.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (hcu.trans hcv.symm)
  have hBind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨huS, hcu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvS, hcv⟩ := Finset.mem_filter.mp hv
    simp only [huS, hvS, ↓reduceDIte] at hcu hcv
    exact col.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (hcu.trans hcv.symm)
  set Sf : Set ℕ := {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic}
  have hSf_bdd : BddAbove Sf := ⟨Fintype.card V, by
    rintro m ⟨T, rfl, _⟩; exact Finset.card_le_univ T⟩
  have hA_le : A.card ≤ k := by
    by_contra hgt
    by_cases hB : B.Nonempty
    · obtain ⟨b, hbB⟩ := hB
      have hbA : b ∉ A := fun hbA => Finset.disjoint_left.mp hdisj hbA hbB
      have hTacyc := isAcyclic_induce_insert_of_indep G b hAind
      have hTcard : (insert b A).card = A.card + 1 := Finset.card_insert_of_notMem hbA
      have hle : A.card + 1 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert b A, hTcard, hTacyc⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hB
      have hB0 : B.card = 0 := by rw [hB]; rfl
      have hA_nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haA⟩ := hA_nonempty
      have hTacyc : (G.induce (A : Set V)).IsAcyclic := by
        have h1 := isAcyclic_induce_insert_of_indep G a hAind
        rwa [Finset.insert_eq_of_mem haA] at h1
      have hle : A.card ≤ sSup Sf := le_csSup hSf_bdd ⟨A, rfl, hTacyc⟩
      omega
  have hB_le : B.card ≤ k := by
    by_contra hgt
    by_cases hA : A.Nonempty
    · obtain ⟨a, haA⟩ := hA
      have haB : a ∉ B := fun haB => Finset.disjoint_left.mp hdisj haA haB
      have hTacyc := isAcyclic_induce_insert_of_indep G a hBind
      have hTcard : (insert a B).card = B.card + 1 := Finset.card_insert_of_notMem haB
      have hle : B.card + 1 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert a B, hTcard, hTacyc⟩
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      have hA0 : A.card = 0 := by rw [hA]; rfl
      have hB_nonempty : B.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨b, hbB⟩ := hB_nonempty
      have hTacyc : (G.induce (B : Set V)).IsAcyclic := by
        have h1 := isAcyclic_induce_insert_of_indep G b hBind
        rwa [Finset.insert_eq_of_mem hbB] at h1
      have hle : B.card ≤ sSup Sf := le_csSup hSf_bdd ⟨B, rfl, hTacyc⟩
      omega
  have hA_eq : A.card = k := by omega
  have hB_eq : B.card = k := by omega
  refine ⟨hA_eq, hB_eq, ?_⟩
  intro x hxB y hyB hxy
  by_contra hlt
  have hcn : (A.filter (fun a => G.Adj x a ∧ G.Adj y a)).card ≤ 1 := by omega
  have hnonadj : ¬ G.Adj x y := hBind x hxB y hyB
  have hTacyc := isAcyclic_induce_insert_two_of_common_nbr_le_one G hAind hxy hnonadj hcn
  have hxA : x ∉ A := fun hxA => Finset.disjoint_left.mp hdisj hxA hxB
  have hyA : y ∉ A := fun hyA => Finset.disjoint_left.mp hdisj hyA hyB
  have hx_not_yA : x ∉ insert y A := by
    simp only [Finset.mem_insert, not_or]; exact ⟨hxy, hxA⟩
  have hTcard : (insert x (insert y A)).card = k + 2 := by
    rw [Finset.card_insert_of_notMem hx_not_yA, Finset.card_insert_of_notMem hyA, hA_eq]
  have hle : k + 2 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert x (insert y A), hTcard, hTacyc⟩
  omega

theorem forestCoverBipartite_of_p_le_two_c4_free [Nontrivial V]
    {p : ℕ} (hp : p ≤ 2)
    (hc4 : ∀ x y : V, x ≠ y → (Finset.univ.filter (fun a => G.Adj x a ∧ G.Adj y a)).card ≤ 1)
    (hb4 : 4 ≤ sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}) :
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  dsimp only
  by_contra hlt
  have hfail :
      2 * sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} <
      2 + sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} + 1 := by
    omega
  obtain ⟨k, hbk, hfk⟩ := forestCoverBipartite_p_eq_two_obstruction G hfail
  have hk2 : 2 ≤ k := by omega
  set Sb : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
  have hSb_nonempty : Sb.Nonempty := ⟨0, ∅, rfl, ⟨SimpleGraph.Coloring.mk (fun v => False.elim (by simpa using v.2)) (fun {a} => False.elim (by simpa using a.2))⟩⟩
  have hSb_bdd : BddAbove Sb := ⟨Fintype.card V, by rintro m ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have hmem : sSup Sb ∈ Sb := Nat.sSup_mem hSb_nonempty hSb_bdd
  obtain ⟨S, hScard, ⟨col⟩⟩ := hmem
  have hScard' : S.card = 2 * k := hScard.trans hbk
  have hf_le : sSup {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic} ≤ k + 1 := by
    omega
  obtain ⟨_, hBcard, hcn⟩ := bipartite_balanced_and_common_nbr_ge_two_of_f_le G hk2 hf_le hScard' col
  set A : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 0 else False)
  set B : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 1 else False)
  have hB2 : 1 < B.card := by omega
  obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp hB2
  have h2le := hcn x hxB y hyB hxy
  have hle1 : (A.filter (fun a => G.Adj x a ∧ G.Adj y a)).card ≤
      (Finset.univ.filter (fun a => G.Adj x a ∧ G.Adj y a)).card := by
    apply Finset.card_le_card
    intro a ha
    have ha' := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha'.2⟩
  have h1 := hc4 x y hxy
  omega

theorem complete_of_forest_le_two
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 2) :
    ∀ u v : V, u ≠ v → G.Adj u v := by
  intro u v huv
  by_contra hnotadj
  set Slen : Set ℕ := {k : ℕ | ∃ w : G.Walk u v, w.length = k}
  have hSlen_ne : Slen.Nonempty := by
    obtain ⟨w⟩ := hconn u v
    exact ⟨w.length, w, rfl⟩
  have hmem : sInf Slen ∈ Slen := Nat.sInf_mem hSlen_ne
  obtain ⟨w0, hw0_len⟩ := hmem
  cases w0 with
  | nil => exact huv rfl
  | cons hadj01 w1 =>
    rename_i x1
    cases w1 with
    | nil => exact hnotadj hadj01
    | cons hadj12 w2 =>
      rename_i x2
      have hne01 : u ≠ x1 := hadj01.ne
      have hne12 : x1 ≠ x2 := hadj12.ne
      have hne02 : u ≠ x2 := by
        intro heq
        subst heq
        have hle : sInf Slen ≤ w2.length := Nat.sInf_le ⟨w2, rfl⟩
        simp only [SimpleGraph.Walk.length_cons] at hw0_len
        omega
      have hnotadj02 : ¬ G.Adj u x2 := by
        intro hadj02
        have hle : sInf Slen ≤ (SimpleGraph.Walk.cons hadj02 w2).length :=
          Nat.sInf_le ⟨SimpleGraph.Walk.cons hadj02 w2, rfl⟩
        simp only [SimpleGraph.Walk.length_cons] at hle hw0_len
        omega
      let A : Finset V := {u, x2}
      have hAind : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
        intro a ha b hb
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless.irrefl _
        · exact hnotadj02
        · exact fun h => hnotadj02 h.symm
        · exact G.loopless.irrefl _
      have hTacyc : (G.induce ((insert x1 A : Finset V) : Set V)).IsAcyclic :=
        isAcyclic_induce_insert_of_indep G x1 hAind
      have hx1A : x1 ∉ A := by
        simp only [A, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne01.symm, hne12⟩
      have hTcard : (insert x1 A).card = 3 := by
        rw [Finset.card_insert_of_notMem hx1A, Finset.card_pair hne02]
      set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
      have hSf_bdd : BddAbove Sf := ⟨Fintype.card V, by rintro m ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
      have hle : 3 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert x1 A, hTcard, hTacyc⟩
      omega

private theorem exists_path_of_nodup_complete
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    ∀ (l : List V), l.Nodup → (hl : l ≠ []) →
      ∃ (x y : V) (w : G.Walk x y), w.IsPath ∧ w.support = l := by
  intro l
  induction l with
  | nil => intro _ h; exact False.elim (h rfl)
  | cons a rest ih =>
    intro hnodup _
    cases rest with
    | nil =>
      exact ⟨a, a, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b tail =>
      have hnodup_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have ha_notmem : a ∉ b :: tail := (List.nodup_cons.mp hnodup).1
      obtain ⟨x, y, w, hw_path, hw_sup⟩ := ih hnodup_rest (List.cons_ne_nil b tail)
      have hx : x = b := by
        cases w with
        | nil => simp only [SimpleGraph.Walk.support_nil] at hw_sup; exact (List.cons.inj hw_sup).1
        | cons _ _ => simp only [SimpleGraph.Walk.support_cons] at hw_sup; exact (List.cons.inj hw_sup).1
      subst hx
      have hab : a ≠ x := fun h => ha_notmem (h ▸ List.mem_cons_self)
      have hadj : G.Adj a x := hcomp a x hab
      refine ⟨a, y, SimpleGraph.Walk.cons hadj w, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hw_path, by rwa [hw_sup]⟩
      · simp [SimpleGraph.Walk.support_cons, hw_sup]

theorem pathCover_le_one_of_complete [Nontrivial V]
    (hcomp : ∀ u v : V, u ≠ v → G.Adj u v) :
    sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} ≤ 1 := by
  have hl_ne : (Finset.univ : Finset V).toList ≠ [] := by
    intro h
    have hcard : (Finset.univ : Finset V).card = 0 := by
      rw [← Finset.length_toList, h]; rfl
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    exact absurd hcard (by simp [hpos.ne'])
  obtain ⟨x, y, w, hw_path, hw_sup⟩ :=
    exists_path_of_nodup_complete G hcomp (Finset.univ : Finset V).toList
      (Finset.nodup_toList _) hl_ne
  apply Nat.sInf_le
  refine ⟨{Finset.univ}, Finset.card_singleton _, ?_, ?_, ?_⟩
  · intro S hS T hT hne
    simp only [Finset.mem_singleton] at hS hT
    exact False.elim (hne (hS.trans hT.symm))
  · intro v
    exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩
  · intro S hS
    simp only [Finset.mem_singleton] at hS
    subst hS
    refine ⟨x, y, w, hw_path, ?_⟩
    rw [hw_sup, Finset.toList_toFinset]

theorem forestCoverBipartite_of_forest_le_two [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 2) :
    let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  have hcomp := complete_of_forest_le_two G hconn hf
  have hp1 := pathCover_le_one_of_complete G hcomp
  exact forestCoverBipartite_of_p_le_one G hp1

theorem forestCoverBipartite_of_p_le_two_c4_free_connected [Nontrivial V]
    (hconn : G.Connected)
    (hc4 : ∀ x y : V, x ≠ y → (Finset.univ.filter (fun a => G.Adj x a ∧ G.Adj y a)).card ≤ 1)
    (hp : sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} ≤ 2) :
    let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  dsimp only
  by_cases hf2 : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 2
  · exact forestCoverBipartite_of_forest_le_two G hconn hf2
  · by_cases hb4 : 4 ≤ sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    · exact forestCoverBipartite_of_p_le_two_c4_free G hp hc4 hb4
    · omega

theorem exterior_adj_both_parts_of_f_le {k : ℕ} (hk : 2 ≤ k)
    (hf : sSup {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic} ≤ k + 1)
    {S : Finset V} (hScard : S.card = 2 * k)
    (col : (G.induce (S : Set V)).Coloring (Fin 2)) :
    let A : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 0 else False)
    let B : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 1 else False)
    ∀ z : V, z ∉ S → (∃ a ∈ A, G.Adj z a) ∧ (∃ b ∈ B, G.Adj z b) := by
  intro A B z hzS
  obtain ⟨hAcard, hBcard, _⟩ :=
    bipartite_balanced_and_common_nbr_ge_two_of_f_le G hk hf hScard col
  change A.card = k at hAcard
  change B.card = k at hBcard
  set Sf : Set ℕ := {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic}
  have hSf_bdd : BddAbove Sf :=
    ⟨Fintype.card V, by rintro m ⟨T, rfl, _⟩; exact Finset.card_le_univ T⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    have h0 : col ⟨v, (Finset.mem_filter.mp hvA).1⟩ = 0 := by
      have := (Finset.mem_filter.mp hvA).2
      simpa [(Finset.mem_filter.mp hvA).1] using this
    have h1 : col ⟨v, (Finset.mem_filter.mp hvB).1⟩ = 1 := by
      have := (Finset.mem_filter.mp hvB).2
      simpa [(Finset.mem_filter.mp hvB).1] using this
    exact absurd (h0.symm.trans h1) (by decide)
  have hAind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have h0u : col ⟨u, huS⟩ = 0 := by simpa [huS] using (Finset.mem_filter.mp hu).2
    have h0v : col ⟨v, hvS⟩ = 0 := by simpa [hvS] using (Finset.mem_filter.mp hv).2
    exact col.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (h0u.trans h0v.symm)
  have hBind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    have huS := (Finset.mem_filter.mp hu).1
    have hvS := (Finset.mem_filter.mp hv).1
    have h1u : col ⟨u, huS⟩ = 1 := by simpa [huS] using (Finset.mem_filter.mp hu).2
    have h1v : col ⟨v, hvS⟩ = 1 := by simpa [hvS] using (Finset.mem_filter.mp hv).2
    exact col.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (h1u.trans h1v.symm)
  have hzA : z ∉ A := fun h => hzS (Finset.mem_filter.mp h).1
  have hzB : z ∉ B := fun h => hzS (Finset.mem_filter.mp h).1
  constructor
  · by_contra hno
    have hno' : ∀ a ∈ A, ¬ G.Adj z a := fun a ha hadj => hno ⟨a, ha, hadj⟩
    have hAz_ind : ∀ u ∈ insert z A, ∀ v ∈ insert z A, ¬ G.Adj u v := by
      intro u hu v hv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huA <;> rcases hv with rfl | hvA
      · exact G.loopless.irrefl _
      · exact hno' v hvA
      · exact fun h => hno' u huA h.symm
      · exact hAind u huA v hvA
    obtain ⟨b0, hb0B⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hb0_not : b0 ∉ insert z A := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => hzB (h ▸ hb0B), fun h => Finset.disjoint_left.mp hdisj h hb0B⟩
    have hTacyc := isAcyclic_induce_insert_of_indep G b0 hAz_ind
    have hTcard : (insert b0 (insert z A)).card = k + 2 := by
      rw [Finset.card_insert_of_notMem hb0_not, Finset.card_insert_of_notMem hzA, hAcard]
    have hle : k + 2 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert b0 (insert z A), hTcard, hTacyc⟩
    omega
  · by_contra hno
    have hno' : ∀ b ∈ B, ¬ G.Adj z b := fun b hb hadj => hno ⟨b, hb, hadj⟩
    have hBz_ind : ∀ u ∈ insert z B, ∀ v ∈ insert z B, ¬ G.Adj u v := by
      intro u hu v hv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact G.loopless.irrefl _
      · exact hno' v hvB
      · exact fun h => hno' u huB h.symm
      · exact hBind u huB v hvB
    obtain ⟨a0, ha0A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have ha0_not : a0 ∉ insert z B := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨fun h => hzA (h ▸ ha0A), fun h => Finset.disjoint_left.mp hdisj ha0A h⟩
    have hTacyc := isAcyclic_induce_insert_of_indep G a0 hBz_ind
    have hTcard : (insert a0 (insert z B)).card = k + 2 := by
      rw [Finset.card_insert_of_notMem ha0_not, Finset.card_insert_of_notMem hzB, hBcard]
    have hle : k + 2 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert a0 (insert z B), hTcard, hTacyc⟩
    omega

theorem k_eq_two_complete_bipartite_of_f_le
    (hf : sSup {m : ℕ | ∃ T : Finset V, T.card = m ∧ (G.induce (T : Set V)).IsAcyclic} ≤ 3)
    {S : Finset V} (hScard : S.card = 4)
    (col : (G.induce (S : Set V)).Coloring (Fin 2)) :
    let A : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 0 else False)
    let B : Finset V := S.filter (fun v => if hv : v ∈ S then col ⟨v, hv⟩ = 1 else False)
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
  intro A B a haA b hbB
  obtain ⟨hAcard, hBcard, hcn⟩ :=
    bipartite_balanced_and_common_nbr_ge_two_of_f_le G (k := 2) (by omega) hf hScard col
  change A.card = 2 at hAcard
  change B.card = 2 at hBcard
  obtain ⟨b', hb'B, hbb'⟩ : ∃ b' ∈ B, b ≠ b' := by
    have h1 : 1 < B.card := by omega
    obtain ⟨x, hxB, y, hyB, hxy⟩ := Finset.one_lt_card.mp h1
    by_cases hbx : b = x
    · exact ⟨y, hyB, hbx ▸ hxy⟩
    · exact ⟨x, hxB, hbx⟩
  have h2le := hcn b hbB b' hb'B hbb'
  change 2 ≤ (A.filter (fun u => G.Adj b u ∧ G.Adj b' u)).card at h2le
  have hsub : A.filter (fun u => G.Adj b u ∧ G.Adj b' u) ⊆ A := Finset.filter_subset _ A
  have heq : A.filter (fun u => G.Adj b u ∧ G.Adj b' u) = A :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have ha_in : a ∈ A.filter (fun u => G.Adj b u ∧ G.Adj b' u) := heq.symm ▸ haA
  exact ((Finset.mem_filter.mp ha_in).2.1).symm

theorem indep_le_two_of_connected_forest_le_three
    (hconn : G.Connected)
    (hcard : 4 ≤ Fintype.card V)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 3)
    {I : Finset V} (hIind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ 2 := by
  by_contra hgt
  have hI3 : 3 ≤ I.card := by omega
  obtain ⟨I', hI'_sub, hI'_card⟩ := Finset.exists_subset_card_eq hI3
  have hI'_ind : ∀ u ∈ I', ∀ v ∈ I', ¬ G.Adj u v :=
    fun u hu v hv => hIind u (hI'_sub hu) v (hI'_sub hv)

  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (by omega : 0 < I'.card)
  have hne_univ : I' ≠ Finset.univ := by
    intro heq
    have := congrArg Finset.card heq
    rw [Finset.card_univ, hI'_card] at this
    omega
  obtain ⟨v0, hv0⟩ : ∃ v0 : V, v0 ∉ I' := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_of_forall hall)

  obtain ⟨w⟩ := hconn u0 v0
  have hex_edge : ∃ x : V, x ∉ I' ∧ ∃ a ∈ I', G.Adj x a := by
    have hwalk : ∀ {a b : V} (_ : G.Walk a b), a ∈ I' → b ∉ I' →
        ∃ x : V, x ∉ I' ∧ ∃ y ∈ I', G.Adj x y := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact False.elim (hb ha)
      | cons hadj rest ih =>
        rename_i a' c b'
        intro ha hb
        by_cases hc : c ∈ I'
        · exact ih hc hb
        · exact ⟨c, hc, a', ha, hadj.symm⟩
    exact hwalk w hu0 hv0
  obtain ⟨x, hxI', _, _, _⟩ := hex_edge
  have hTacyc := isAcyclic_induce_insert_of_indep G x hI'_ind
  have hTcard : (insert x I').card = 4 := by
    rw [Finset.card_insert_of_notMem hxI', hI'_card]
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hSf_bdd : BddAbove Sf :=
    ⟨Fintype.card V, by rintro m ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have hle : 4 ≤ sSup Sf := le_csSup hSf_bdd ⟨insert x I', hTcard, hTacyc⟩
  omega

private theorem walk_of_isChain_nodup :
    ∀ (l : List V), l.Nodup → l.IsChain G.Adj → (hl : l ≠ []) →
      ∃ (x y : V) (w : G.Walk x y), w.IsPath ∧ w.support = l := by
  intro l
  induction l with
  | nil => intro _ _ h; exact False.elim (h rfl)
  | cons a rest ih =>
    intro hnodup hchain _
    cases rest with
    | nil =>
      exact ⟨a, a, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
    | cons b tail =>
      have hnodup_rest : (b :: tail).Nodup := (List.nodup_cons.mp hnodup).2
      have ha_notmem : a ∉ b :: tail := (List.nodup_cons.mp hnodup).1
      have hab : G.Adj a b := (List.isChain_cons_cons.mp hchain).1
      have hchain_rest : (b :: tail).IsChain G.Adj := (List.isChain_cons_cons.mp hchain).2
      obtain ⟨x, y, w, hw_path, hw_sup⟩ := ih hnodup_rest hchain_rest (List.cons_ne_nil b tail)
      have hx : x = b := by
        cases w with
        | nil => simp only [SimpleGraph.Walk.support_nil] at hw_sup; exact (List.cons.inj hw_sup).1
        | cons _ _ => simp only [SimpleGraph.Walk.support_cons] at hw_sup; exact (List.cons.inj hw_sup).1
      subst hx
      refine ⟨a, y, SimpleGraph.Walk.cons hab w, ?_, ?_⟩
      · rw [SimpleGraph.Walk.cons_isPath_iff]
        exact ⟨hw_path, by rwa [hw_sup]⟩
      · simp [SimpleGraph.Walk.support_cons, hw_sup]

private theorem isChain_reverse_of_symm {l : List V} (h : l.IsChain G.Adj) :
    l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hadj => hadj.symm)

theorem pathCover_le_one_of_connected_indep_le_two [Nontrivial V]
    (hconn : G.Connected)
    (hα : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 2) :
    sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} ≤ 1 := by
  set Sl : Set ℕ := {m : ℕ | ∃ l : List V, l.length = m ∧ l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj}
  have hSl_ne : Sl.Nonempty := by
    obtain ⟨v0⟩ := (inferInstance : Nonempty V)
    exact ⟨1, [v0], rfl, List.cons_ne_nil v0 [], List.nodup_singleton v0, List.isChain_singleton v0⟩
  have hSl_bdd : BddAbove Sl := by
    refine ⟨Fintype.card V, ?_⟩
    rintro m ⟨l, rfl, _, hnodup, _⟩
    exact hnodup.length_le_card
  obtain ⟨P, hPlen, hPne, hPnd, hPch⟩ := Nat.sSup_mem hSl_ne hSl_bdd

  have hmax : ∀ Q : List V, Q ≠ [] → Q.Nodup → Q.IsChain G.Adj → Q.length ≤ P.length := by
    intro Q hQne hQnd hQch
    rw [hPlen]
    exact le_csSup hSl_bdd ⟨Q, rfl, hQne, hQnd, hQch⟩
  have hPcover : ∀ v : V, v ∈ P := by
    by_contra hmiss
    push Not at hmiss
    obtain ⟨v0, hv0⟩ := hmiss

    have hex_edge : ∃ u : V, u ∉ P ∧ ∃ vi ∈ P, G.Adj u vi := by
      have hwalk : ∀ {a b : V} (_ : G.Walk a b), a ∈ P → b ∉ P →
          ∃ u : V, u ∉ P ∧ ∃ vi ∈ P, G.Adj u vi := by
        intro a b p
        induction p with
        | nil => intro ha hb; exact False.elim (hb ha)
        | cons hadj rest ih =>
          rename_i a' c b'
          intro ha hb
          by_cases hc : c ∈ P
          · exact ih hc hb
          · exact ⟨c, hc, a', ha, hadj.symm⟩
      obtain ⟨w⟩ := hconn (P.head hPne) v0
      exact hwalk w (List.head_mem hPne) hv0
    obtain ⟨u, huP, vi, hviP, huvi⟩ := hex_edge
    let v_start := P.head hPne
    let v_end := P.getLast hPne
    have hnot_start : ¬ G.Adj u v_start := by
      intro h
      have hQch : (u :: P).IsChain G.Adj := by
        cases P with
        | nil => exact False.elim (hPne rfl)
        | cons a t => exact List.isChain_cons_cons.mpr ⟨h, hPch⟩
      have hQnd : (u :: P).Nodup := List.nodup_cons.mpr ⟨huP, hPnd⟩
      have := hmax (u :: P) (List.cons_ne_nil u P) hQnd hQch
      simp at this
    have hnot_end : ¬ G.Adj u v_end := by
      intro h
      have hQch : (u :: P.reverse).IsChain G.Adj := by
        have hr := isChain_reverse_of_symm G hPch
        cases hPr : P.reverse with
        | nil =>
          have := congrArg List.length hPr
          simp [List.length_eq_zero_iff.mp (by simpa using this)] at hPne
        | cons a t =>
          have ha : a = v_end := by
            have hhead : P.reverse.head (by rw [hPr]; exact List.cons_ne_nil a t) = a := by
              simp [hPr]
            rw [← hhead, List.head_reverse]
          exact List.isChain_cons_cons.mpr ⟨ha ▸ h, hPr ▸ hr⟩
      have hQnd : (u :: P.reverse).Nodup :=
        List.nodup_cons.mpr ⟨by simpa using huP, List.nodup_reverse.mpr hPnd⟩
      have := hmax (u :: P.reverse) (List.cons_ne_nil u _) hQnd hQch
      simp at this
    have hstart_ne_end : v_start ≠ v_end := by
      intro heq
      have hlen1 : P.length = 1 := by
        cases P with
        | nil => exact False.elim (hPne rfl)
        | cons a t =>
          cases t with
          | nil => rfl
          | cons b s =>
            exfalso
            have hnd := List.nodup_cons.mp hPnd
            have hlast_mem : (b :: s).getLast (List.cons_ne_nil b s) ∈ b :: s :=
              List.getLast_mem (List.cons_ne_nil b s)
            change a = (a :: b :: s).getLast (List.cons_ne_nil _ _) at heq
            rw [List.getLast_cons (List.cons_ne_nil b s)] at heq
            exact hnd.1 (heq ▸ hlast_mem)
      cases P with
      | nil => exact False.elim (hPne rfl)
      | cons a t =>
        have ht : t = [] := by
          simp only [List.length_cons] at hlen1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst ht
        simp only [List.mem_singleton] at hviP
        subst hviP
        exact hnot_start huvi
    have hstart_adj_end : G.Adj v_start v_end := by
      by_contra hnot_se
      let I : Finset V := {u, v_start, v_end}
      have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
        intro x hx y hy
        simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hnot_start
        · exact hnot_end
        · exact fun h => hnot_start h.symm
        · exact G.loopless.irrefl _
        · exact hnot_se
        · exact fun h => hnot_end h.symm
        · exact fun h => hnot_se h.symm
        · exact G.loopless.irrefl _
      have hcard_le := hα I hIind
      have hu_ne_s : u ≠ v_start := fun h => huP (h ▸ List.head_mem hPne)
      have hu_ne_e : u ≠ v_end := fun h => huP (h ▸ List.getLast_mem hPne)
      have hcard3 : I.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu_ne_s, hu_ne_e]),
            Finset.card_pair hstart_ne_end]
      omega

    obtain ⟨pre, suf, hPeq⟩ := List.append_of_mem hviP

    have hpre_ne : pre ≠ [] := by
      intro hpre0
      subst hpre0
      simp only [List.nil_append] at hPeq
      have : vi = v_start := by simp [v_start, hPeq]
      exact hnot_start (this ▸ huvi)

    have hsuf_ne : suf ≠ [] := by
      intro hsuf0
      subst hsuf0
      have : vi = v_end := by
        simp only [v_end, hPeq, List.getLast_append_of_ne_nil _ (List.cons_ne_nil vi [])]
        rfl
      exact hnot_end (this ▸ huvi)

    let L1 : List V := (pre ++ [vi]).reverse
    let L2 : List V := suf.reverse
    let Q : List V := u :: (L1 ++ L2)
    have hL1_ch : L1.IsChain G.Adj := by
      apply isChain_reverse_of_symm G
      have hch' : ((pre ++ [vi]) ++ suf).IsChain G.Adj := by
        simpa [List.append_assoc, hPeq] using hPch
      exact (List.isChain_append.mp hch').1
    have hL2_ch : L2.IsChain G.Adj := by
      apply isChain_reverse_of_symm G
      have hch' : (pre ++ (vi :: suf)).IsChain G.Adj := by simpa [hPeq] using hPch
      exact (List.isChain_append.mp hch').2.1.tail
    have hL1_head : L1.head (by simp [L1]) = vi := by
      simp [L1]
    have hL1_last : L1.getLast (by simp [L1]) = v_start := by
      simp only [L1, List.getLast_reverse, v_start, hPeq]
      rw [List.head_append_of_ne_nil hpre_ne, List.head_append_of_ne_nil hpre_ne]
    have hL2_head : L2.head (by simp [L2, hsuf_ne]) = v_end := by
      simp only [L2, List.head_reverse, v_end, hPeq]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil vi suf), List.getLast_cons hsuf_ne]
    have hL12_ch : (L1 ++ L2).IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hL1_ch, hL2_ch, ?_⟩
      intro a ha b hb
      have ha' : a = v_start := by
        rw [List.getLast?_eq_some_getLast (by simp [L1])] at ha
        exact (Option.mem_some_iff.mp ha).symm.trans hL1_last
      have hb' : b = v_end := by
        rw [List.head?_eq_some_head (by simp [L2, hsuf_ne])] at hb
        exact (Option.mem_some_iff.mp hb).symm.trans hL2_head
      rw [ha', hb']
      exact hstart_adj_end
    have hQch : Q.IsChain G.Adj := by
      change (u :: (L1 ++ L2)).IsChain G.Adj
      cases h : L1 ++ L2 with
      | nil => exact List.isChain_singleton u
      | cons c cs =>
        have hc : c = vi := by
          have hne_L1 : L1 ≠ [] := by simp [L1]
          have hne_12 : L1 ++ L2 ≠ [] := by simp [h]
          have hh : (L1 ++ L2).head hne_12 = L1.head hne_L1 :=
            List.head_append_of_ne_nil hne_L1
          rw [← hL1_head, ← hh]
          simp [h]
        exact List.isChain_cons_cons.mpr ⟨hc ▸ huvi, h ▸ hL12_ch⟩
    have hQperm : (L1 ++ L2).Perm P := by
      rw [hPeq]
      have hp1 : L1.Perm (pre ++ [vi]) := List.reverse_perm _
      have hp2 : L2.Perm suf := List.reverse_perm _
      simpa [List.append_assoc] using hp1.append hp2
    have hQnd : Q.Nodup := List.nodup_cons.mpr ⟨by simpa [hQperm.mem_iff] using huP, hQperm.nodup_iff.mpr hPnd⟩
    have hQlen : Q.length = P.length + 1 := by
      simp [Q, hQperm.length_eq]
    have := hmax Q (List.cons_ne_nil u _) hQnd hQch
    omega
  obtain ⟨x, y, w, hw_path, hw_sup⟩ := walk_of_isChain_nodup G P hPnd hPch hPne
  apply Nat.sInf_le
  refine ⟨{Finset.univ}, Finset.card_singleton _, ?_, ?_, ?_⟩
  · intro S hS T hT hne
    simp only [Finset.mem_singleton] at hS hT
    exact False.elim (hne (hS.trans hT.symm))
  · intro v
    exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩
  · intro S hS
    simp only [Finset.mem_singleton] at hS
    subst hS
    refine ⟨x, y, w, hw_path, ?_⟩
    ext v
    simp [hw_sup, hPcover v]

theorem forestCoverBipartite_of_forest_le_three [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 3) :
    let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  by_cases hcard : 4 ≤ Fintype.card V
  · have hα : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 2 :=
      fun _ hI => indep_le_two_of_connected_forest_le_three G hconn hcard hf hI
    have hp1 := pathCover_le_one_of_connected_indep_le_two G hconn hα
    exact forestCoverBipartite_of_p_le_one G hp1
  · have hle3 : Fintype.card V ≤ 3 := by omega
    by_cases hf2 : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 2
    · exact forestCoverBipartite_of_forest_le_two G hconn hf2
    ·
      have hf3 : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} = 3 := by
        omega
      have hb3 : sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} ≤ 3 := by
        apply csSup_le
        · exact ⟨0, ∅, rfl, ⟨SimpleGraph.Coloring.mk (fun v => False.elim (by simpa using v.2))
            (fun {a} => False.elim (by simpa using a.2))⟩⟩
        · rintro m ⟨S, rfl, _⟩
          exact (Finset.card_le_univ S).trans hle3

      have hα : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 2 := by
        intro I hI
        by_contra hgt
        have hI_le : I.card ≤ Fintype.card V := Finset.card_le_univ I
        have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by omega)
        obtain ⟨u, v, huv⟩ := exists_pair_ne V
        obtain ⟨w⟩ := hconn u v
        cases w with
        | nil => exact huv rfl
        | cons hadj _ =>
          exact hI u (hIuniv ▸ Finset.mem_univ u) _ (hIuniv ▸ Finset.mem_univ _) hadj
      have hp1 := pathCover_le_one_of_connected_indep_le_two G hconn hα
      exact forestCoverBipartite_of_p_le_one G hp1

end ForestCoverBipartiteReduction
