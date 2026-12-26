-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isAcyclic_induce_insert_of_indep {A : Finset V} (x : V)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) :
    (G.induce ((insert x A : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  let u0 := c.getVert 0
  let u1 := c.getVert 1
  let u2 := c.getVert 2
  have hadj01 : G.Adj u0.1 u1.1 := c.adj_getVert_succ (by omega : 0 < c.length)
  have hadj12 : G.Adj u1.1 u2.1 := c.adj_getVert_succ (by omega : 1 < c.length)
  have hne01 : u0 ≠ u1 := fun h => G.loopless.irrefl u0.1 (h ▸ hadj01)
  have hne12 : u1 ≠ u2 := fun h => G.loopless.irrefl u1.1 (h ▸ hadj12)
  have hne02 : u0 ≠ u2 := by
    intro h
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen_s]; omega
    by_cases hlen3 : c.length = 3
    · have hA2 : c.support.tail[1]'(by omega) = u2 := by
        rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
      have hA3 : c.support.tail[2]'(by omega) = u0 := by
        rw [List.getElem_tail]
        have heq3 : c.getVert 3 = u0 := by
          dsimp [u0]
          rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm.trans heq3
      have heq : (⟨1, by omega⟩ : Fin c.support.tail.length) = ⟨2, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA2, hA3, h])
      have hv : (1 : ℕ) = 2 := congrArg Fin.val heq
      omega
    · have hA0 : c.support[0]'(by omega) = u0 := (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
      have hA2 : c.support.tail[1]'(by omega) = u2 := by
        rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
      have hAL : c.support.tail[c.length - 1]'(by omega) = u0 := by
        have hget := SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : c.length ≤ c.length)
        rw [List.getElem_tail]
        have hidx : c.length - 1 + 1 = c.length := by omega
        have heqL : c.getVert c.length = u0 := by
          dsimp [u0]
          rw [SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simp only [hidx]
        exact hget.symm.trans heqL
      have heq : (⟨1, by omega⟩ : Fin c.support.tail.length) = ⟨c.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA2, hAL, h])
      have hv : (1 : ℕ) = c.length - 1 := congrArg Fin.val heq
      omega
  have h0_mem : u0.1 = x ∨ u0.1 ∈ A := Finset.mem_insert.mp u0.2
  have h1_mem : u1.1 = x ∨ u1.1 ∈ A := Finset.mem_insert.mp u1.2
  have h2_mem : u2.1 = x ∨ u2.1 ∈ A := Finset.mem_insert.mp u2.2
  rcases h1_mem with h1x | h1A
  · rcases h0_mem with h0x | h0A
    · exact hne01 (Subtype.ext (h0x.trans h1x.symm))
    · rcases h2_mem with h2x | h2A
      · exact hne12 (Subtype.ext (h1x.trans h2x.symm))
      · by_cases h3 : 3 < c.length
        · let u3 := c.getVert 3
          have hadj23 : G.Adj u2.1 u3.1 := c.adj_getVert_succ (by omega : 2 < c.length)
          rcases Finset.mem_insert.mp u3.2 with h3x | h3A
          · have hnodup : c.support.tail.Nodup := hc.support_nodup
            have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
            have htail_len : c.support.tail.length = c.length := by
              rw [List.length_tail, hlen_s]; omega
            have hA1 : c.support.tail[0]'(by omega) = u1 := by
              rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
            have hA3 : c.support.tail[2]'(by omega) = u3 := by
              rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
            have heq : (⟨0, by omega⟩ : Fin c.support.tail.length) = ⟨2, by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hnodup)
                (by simp [hA1, hA3, Subtype.ext (h1x.trans h3x.symm)])
            have hv : (0 : ℕ) = 2 := congrArg Fin.val heq
            omega
          · exact hind u2.1 h2A u3.1 h3A hadj23
        · have hlen3 : c.length = 3 := by omega
          have hadj20 : G.Adj u2.1 u0.1 := by
            have := c.adj_getVert_succ (by omega : 2 < c.length)
            have h30 : c.getVert 3 = u0 := by
              dsimp [u0]
              rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
            simpa [h30] using this
          exact hind u2.1 h2A u0.1 h0A hadj20
  · rcases h0_mem with h0x | h0A
    · rcases h2_mem with h2x | h2A
      · exact hne02 (Subtype.ext (h0x.trans h2x.symm))
      · exact hind u1.1 h1A u2.1 h2A hadj12
    · exact hind u0.1 h0A u1.1 h1A hadj01

theorem indep_add_one_le_forest [Nontrivial V]
    (hconn : G.Connected) {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card + 1 ≤ sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} := by
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hbdd : BddAbove Sf := ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have hne_univ : I ≠ Finset.univ := by
    intro huniv
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact huv rfl
    | @cons _ z _ hadj _ =>
      exact hI u (huniv ▸ Finset.mem_univ u) z (huniv ▸ Finset.mem_univ z) hadj
  have hex : ∃ x : V, x ∉ I := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hx⟩ := hex
  have hle := le_csSup hbdd ⟨insert x I, rfl, isAcyclic_induce_insert_of_indep G x hI⟩
  rw [Finset.card_insert_of_notMem hx] at hle
  exact hle

theorem indep_le_four_of_connected_forest_le_five [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ 4 := by
  have := indep_add_one_le_forest G hconn hI
  omega

theorem bipartite_add_two_le_two_mul_forest [Nontrivial V] (hconn : G.Connected) :
    sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} + 2 ≤
      2 * sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} := by
  set Sb : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
  set f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hne_b : Sb.Nonempty := ⟨0, ∅, rfl, ⟨SimpleGraph.Coloring.mk
    (fun v => False.elim (by simpa using v.2))
    (by intro v; exact False.elim (by simpa using v.2))⟩⟩
  have hle_b : sSup Sb ≤ 2 * f - 2 := by
    refine csSup_le hne_b ?_
    rintro m ⟨S, rfl, ⟨col⟩⟩
    let A : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 0)
    let B : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 1)
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp hvA
      obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvB
      exact absurd (h0.symm.trans h1) (by decide)
    have hunionAB : A ∪ B = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        rcases (show col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 by have := col ⟨v, hv⟩; omega) with h0 | h1
        · exact Or.inl ⟨hv, hv, h0⟩
        · exact Or.inr ⟨hv, hv, h1⟩
    have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨_, huS, hu0⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hvS, hv0⟩ := Finset.mem_filter.mp hv
      exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu0.trans hv0.symm)
    have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨_, huS, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hvS, hv1⟩ := Finset.mem_filter.mp hv
      exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu1.trans hv1.symm)
    have hAf : A.card + 1 ≤ f := indep_add_one_le_forest G hconn hindA
    have hBf : B.card + 1 ≤ f := indep_add_one_le_forest G hconn hindB
    have hcard : S.card = A.card + B.card := by
      rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB]
    omega
  have hf1 : 1 ≤ f := by
    have := indep_add_one_le_forest G hconn (I := ∅) (by simp)
    simpa using this
  omega

theorem bipartite_parts_of_forest_le_five [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {S : Finset V} (hcol : (G.induce (S : Set V)).Colorable 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.card ≤ 4 ∧ B.card ≤ 4 ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) := by
  obtain ⟨col⟩ := hcol
  let A : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 0)
  let B : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 1)
  have hdisjAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp hvA
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvB
    exact absurd (h0.symm.trans h1) (by decide)
  have hunionAB : A ∪ B = S := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv
      rcases (show col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 by have := col ⟨v, hv⟩; omega) with h0 | h1
      · exact Or.inl ⟨hv, hv, h0⟩
      · exact Or.inr ⟨hv, hv, h1⟩
  have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨_, huS, hu0⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hvS, hv0⟩ := Finset.mem_filter.mp hv
    exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu0.trans hv0.symm)
  have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
    intro u hu v hv hadj
    obtain ⟨_, huS, hu1⟩ := Finset.mem_filter.mp hu
    obtain ⟨_, hvS, hv1⟩ := Finset.mem_filter.mp hv
    exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu1.trans hv1.symm)
  exact ⟨A, B, hdisjAB, hunionAB,
    indep_le_four_of_connected_forest_le_five G hconn hf hindA,
    indep_le_four_of_connected_forest_le_five G hconn hf hindB,
    hindA, hindB⟩

theorem bipartite_eq_eight_parts_four_four [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {S : Finset V} (hS : S.card = 8) (hcol : (G.induce (S : Set V)).Colorable 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.card = 4 ∧ B.card = 4 ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) := by
  obtain ⟨A, B, hdisj, hunion, hA4, hB4, hindA, hindB⟩ :=
    bipartite_parts_of_forest_le_five G hconn hf hcol
  have hsum : A.card + B.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS]
  exact ⟨A, B, hdisj, hunion, by omega, by omega, hindA, hindB⟩

theorem bipartite_eq_seven_parts_four_three [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {S : Finset V} (hS : S.card = 7) (hcol : (G.induce (S : Set V)).Colorable 2) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧ A.card = 4 ∧ B.card = 3 ∧
      (∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) ∧
      (∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) := by
  obtain ⟨A, B, hdisj, hunion, hA4, hB4, hindA, hindB⟩ :=
    bipartite_parts_of_forest_le_five G hconn hf hcol
  have hsum : A.card + B.card = 7 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS]
  by_cases hAeq : A.card = 4
  · exact ⟨A, B, hdisj, hunion, hAeq, by omega, hindA, hindB⟩
  · exact ⟨B, A, hdisj.symm, Finset.union_comm B A ▸ hunion, by omega, by omega, hindB, hindA⟩

theorem path_append_cons_of_disjoint {a b c d : V}
    (w1 : G.Walk a b) (w2 : G.Walk c d)
    (h1 : w1.IsPath) (h2 : w2.IsPath)
    (hdisj : Disjoint w1.support.toFinset w2.support.toFinset)
    (hadj : G.Adj b c) :
    (w1.append (SimpleGraph.Walk.cons hadj w2)).IsPath ∧
      (w1.append (SimpleGraph.Walk.cons hadj w2)).support.toFinset =
        w1.support.toFinset ∪ w2.support.toFinset := by
  have hsupp_eq : (w1.append (SimpleGraph.Walk.cons hadj w2)).support = w1.support ++ w2.support := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def, hsupp_eq, List.nodup_append]
    refine ⟨h1.support_nodup, h2.support_nodup, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hy2)
  · rw [hsupp_eq, List.toFinset_append]

theorem pigeonhole_insert_into_eight_path {s t u v : V}
    (w : G.Walk s t) (hw : w.IsPath) (hw8 : w.support.toFinset.card = 8)
    (q : G.Walk u v) (hq : q.IsPath)
    (hdisj : Disjoint w.support.toFinset q.support.toFinset)
    (hdeg10 : 10 ≤ (w.support.toFinset.filter (G.Adj u)).card +
        (w.support.toFinset.filter (G.Adj v)).card) :
    ∃ w' : G.Walk s t, w'.IsPath ∧
      w'.support.toFinset = w.support.toFinset ∪ q.support.toFinset := by
  have hlen : w.length = 7 := by
    have h1 : w.support.toFinset.card = w.support.length := List.toFinset_card_of_nodup hw.support_nodup
    have h2 : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    omega
  cases w with
  | nil => simp at hlen
  | @cons _ v1 _ e01 w1 =>
    cases w1 with
    | nil => simp at hlen
    | @cons _ v2 _ e12 w2 =>
      cases w2 with
      | nil => simp at hlen
      | @cons _ v3 _ e23 w3 =>
        cases w3 with
        | nil => simp at hlen
        | @cons _ v4 _ e34 w4 =>
          cases w4 with
          | nil => simp at hlen
          | @cons _ v5 _ e45 w5 =>
            cases w5 with
            | nil => simp at hlen
            | @cons _ v6 _ e56 w6 =>
              cases w6 with
              | nil => simp at hlen
              | @cons _ _ _ e67 w7 =>
                cases w7 with
                | cons _ _ => simp at hlen
                | nil =>
                  have hnodup := hw.support_nodup
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true] at hnodup
                  rcases hnodup with ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
                    ⟨h12, h13, h14, h15, h16, h17⟩,
                    ⟨h23, h24, h25, h26, h27⟩,
                    ⟨h34, h35, h36, h37⟩,
                    ⟨h45, h46, h47⟩,
                    ⟨h56, h57⟩,
                    h67, _⟩
                  have hcard_ind : ∀ (P : V → Prop) [DecidablePred P],
                      (({s, v1, v2, v3, v4, v5, v6, t} : Finset V).filter P).card =
                        (if P s then 1 else 0) + (if P v1 then 1 else 0) +
                        (if P v2 then 1 else 0) + (if P v3 then 1 else 0) +
                        (if P v4 then 1 else 0) + (if P v5 then 1 else 0) +
                        (if P v6 then 1 else 0) + (if P t then 1 else 0) := by
                    intro P _
                    have n0 : s ∉ ({v1, v2, v3, v4, v5, v6, t} : Finset V) := by simp [h01, h02, h03, h04, h05, h06, h07]
                    have n1 : v1 ∉ ({v2, v3, v4, v5, v6, t} : Finset V) := by simp [h12, h13, h14, h15, h16, h17]
                    have n2 : v2 ∉ ({v3, v4, v5, v6, t} : Finset V) := by simp [h23, h24, h25, h26, h27]
                    have n3 : v3 ∉ ({v4, v5, v6, t} : Finset V) := by simp [h34, h35, h36, h37]
                    have n4 : v4 ∉ ({v5, v6, t} : Finset V) := by simp [h45, h46, h47]
                    have n5 : v5 ∉ ({v6, t} : Finset V) := by simp [h56, h57]
                    have n6 : v6 ∉ ({t} : Finset V) := by simp [h67]
                    rw [Finset.card_filter, Finset.sum_insert n0, Finset.sum_insert n1,
                      Finset.sum_insert n2, Finset.sum_insert n3, Finset.sum_insert n4,
                      Finset.sum_insert n5, Finset.sum_insert n6, Finset.sum_singleton]
                    omega
                  have hsupp_eq : (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12
                      (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34
                        (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56
                          (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil))))))).support.toFinset =
                      ({s, v1, v2, v3, v4, v5, v6, t} : Finset V) := by
                    simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
                  rw [hsupp_eq] at hdeg10 hdisj ⊢
                  rw [hcard_ind (G.Adj u), hcard_ind (G.Adj v)] at hdeg10
                  have splice : ∀ {a b : V} (pL : G.Walk s a) (pR : G.Walk b t),
                      pL.IsPath → pR.IsPath →
                      pL.support.toFinset ∪ pR.support.toFinset = ({s, v1, v2, v3, v4, v5, v6, t} : Finset V) →
                      Disjoint pL.support.toFinset pR.support.toFinset →
                      G.Adj a u → G.Adj v b →
                      ∃ w' : G.Walk s t, w'.IsPath ∧
                        w'.support.toFinset = ({s, v1, v2, v3, v4, v5, v6, t} : Finset V) ∪ q.support.toFinset := by
                    intro a b pL pR hpL hpR hunion hdisjLR hau hvb
                    have hdisjLq : Disjoint pL.support.toFinset q.support.toFinset :=
                      Disjoint.mono_left (hunion ▸ Finset.subset_union_left) hdisj
                    have hdisjRq : Disjoint pR.support.toFinset q.support.toFinset :=
                      Disjoint.mono_left (hunion ▸ Finset.subset_union_right) hdisj
                    obtain ⟨hpLq, hsLq⟩ := path_append_cons_of_disjoint G pL q hpL hq hdisjLq hau
                    have hdisjLqR : Disjoint (pL.append (SimpleGraph.Walk.cons hau q)).support.toFinset
                        pR.support.toFinset := by
                      rw [hsLq]
                      exact Finset.disjoint_union_left.mpr ⟨hdisjLR, hdisjRq.symm⟩
                    obtain ⟨hpAll, hsAll⟩ := path_append_cons_of_disjoint G
                      (pL.append (SimpleGraph.Walk.cons hau q)) pR hpLq hpR hdisjLqR hvb
                    refine ⟨_, hpAll, ?_⟩
                    rw [hsAll, hsLq, Finset.union_right_comm, hunion]
                  have pair_le : ∀ {x y : V}, ¬ (G.Adj u x ∧ G.Adj v y) →
                      (if G.Adj u x then 1 else 0) + (if G.Adj v y then 1 else 0) ≤ 1 := by
                    intro x y h
                    split_ifs with ha hb
                    · exact False.elim (h ⟨ha, hb⟩)
                    · omega
                    · omega
                    · omega
                  have hpig : (G.Adj u s ∧ G.Adj v v1) ∨ (G.Adj u v1 ∧ G.Adj v v2) ∨
                      (G.Adj u v2 ∧ G.Adj v v3) ∨ (G.Adj u v3 ∧ G.Adj v v4) ∨
                      (G.Adj u v4 ∧ G.Adj v v5) ∨ (G.Adj u v5 ∧ G.Adj v v6) ∨
                      (G.Adj u v6 ∧ G.Adj v t) := by
                    by_contra hno
                    push Not at hno
                    rcases hno with ⟨h0, h1, h2, h3, h4, h5, h6⟩
                    have := pair_le (x := s) (y := v1) (fun ⟨a, b⟩ => h0 a b)
                    have := pair_le (x := v1) (y := v2) (fun ⟨a, b⟩ => h1 a b)
                    have := pair_le (x := v2) (y := v3) (fun ⟨a, b⟩ => h2 a b)
                    have := pair_le (x := v3) (y := v4) (fun ⟨a, b⟩ => h3 a b)
                    have := pair_le (x := v4) (y := v5) (fun ⟨a, b⟩ => h4 a b)
                    have := pair_le (x := v5) (y := v6) (fun ⟨a, b⟩ => h5 a b)
                    have := pair_le (x := v6) (y := t) (fun ⟨a, b⟩ => h6 a b)
                    have ha7 : (if G.Adj u t then 1 else 0) ≤ 1 := by split_ifs <;> omega
                    have hb0 : (if G.Adj v s then 1 else 0) ≤ 1 := by split_ifs <;> omega
                    omega
                  rcases hpig with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
                  · refine splice SimpleGraph.Walk.nil
                      (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34
                        (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56 (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil))))))
                      SimpleGraph.Walk.IsPath.nil ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                      exact ⟨⟨h12, h13, h14, h15, h16, h17⟩, ⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2; subst hz1
                      rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h01 rfl | exact h02 rfl | exact h03 rfl | exact h04 rfl | exact h05 rfl | exact h06 rfl | exact h07 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 SimpleGraph.Walk.nil)
                      (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45
                        (SimpleGraph.Walk.cons e56 (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil))))) ?_ ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact h01
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                      exact ⟨⟨h23, h24, h25, h26, h27⟩, ⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2
                      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h02 rfl | exact h03 rfl | exact h04 rfl | exact h05 rfl | exact h06 rfl | exact h07 rfl | exact h12 rfl | exact h13 rfl | exact h14 rfl | exact h15 rfl | exact h16 rfl | exact h17 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 SimpleGraph.Walk.nil))
                      (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45
                        (SimpleGraph.Walk.cons e56 (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil)))) ?_ ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h01, h02⟩, h12⟩
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
                      exact ⟨⟨h34, h35, h36, h37⟩, ⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2
                      rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl | rfl | rfl <;> first | exact h03 rfl | exact h04 rfl | exact h05 rfl | exact h06 rfl | exact h07 rfl | exact h13 rfl | exact h14 rfl | exact h15 rfl | exact h16 rfl | exact h17 rfl | exact h23 rfl | exact h24 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23 SimpleGraph.Walk.nil)))
                      (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56 (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil))) ?_ ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h45, h46, h47⟩, ⟨h56, h57⟩, h67⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2
                      rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl | rfl <;> first | exact h04 rfl | exact h05 rfl | exact h06 rfl | exact h07 rfl | exact h14 rfl | exact h15 rfl | exact h16 rfl | exact h17 rfl | exact h24 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl | exact h34 rfl | exact h35 rfl | exact h36 rfl | exact h37 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34 SimpleGraph.Walk.nil))))
                      (SimpleGraph.Walk.cons e56 (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil)) ?_ ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h56, h57⟩, h67⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2
                      rcases hz1 with rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl <;> first | exact h05 rfl | exact h06 rfl | exact h07 rfl | exact h15 rfl | exact h16 rfl | exact h17 rfl | exact h25 rfl | exact h26 rfl | exact h27 rfl | exact h35 rfl | exact h36 rfl | exact h37 rfl | exact h45 rfl | exact h46 rfl | exact h47 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil)))))
                      (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil) ?_ ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact h67
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2
                      rcases hz1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl <;> first | exact h06 rfl | exact h07 rfl | exact h16 rfl | exact h17 rfl | exact h26 rfl | exact h27 rfl | exact h36 rfl | exact h37 rfl | exact h46 rfl | exact h47 rfl | exact h56 rfl | exact h57 rfl
                  · refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56 SimpleGraph.Walk.nil))))))
                      SimpleGraph.Walk.nil ?_ SimpleGraph.Walk.IsPath.nil ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                    · rw [SimpleGraph.Walk.isPath_def]; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]; exact ⟨⟨h01, h02, h03, h04, h05, h06⟩, ⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩, ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56⟩
                    · ext z; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                    · rw [Finset.disjoint_left]; intro z hz1 hz2; simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz1 hz2; subst hz2
                      rcases hz1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h07 rfl | exact h17 rfl | exact h27 rfl | exact h37 rfl | exact h47 rfl | exact h57 rfl | exact h67 rfl

theorem forestCoverBipartite_of_forest_le_five_of_tight_cases [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} = 5)
    (hp_indep : ∀ (hp2 : 2 ≤ sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}),
      ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
        sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
          (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
          (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
          ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} + 1 ≤ I.card)
    (h_p2_b8 : sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} = 2 →
      sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} = 8 → False)
    (h_p3_b78 : sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} = 3 →
      7 ≤ sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} → False) :
    let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  intro p b f
  have hb2f : b + 2 ≤ 2 * f := bipartite_add_two_le_two_mul_forest G hconn
  by_cases hp1 : p ≤ 1
  · omega
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨I, hindI, hIge⟩ := hp_indep hp2
    have hIle4 : I.card ≤ 4 := indep_le_four_of_connected_forest_le_five G hconn (by omega) hindI
    have hp_le3 : p ≤ 3 := by omega
    by_cases hp_eq2 : p = 2
    · by_cases hb7 : b ≤ 7
      · omega
      · exact False.elim (h_p2_b8 hp_eq2 (by omega))
    · have hp_eq3 : p = 3 := by omega
      by_cases hb6 : b ≤ 6
      · omega
      · exact False.elim (h_p3_b78 hp_eq3 (by omega))

theorem isAcyclic_induce_pair_of_indep_of_deg_le_one {I : Finset V} (x y : V)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hnxy : ¬ G.Adj x y)
    (hdeg : ∀ u ∈ I, ∀ v ∈ I, G.Adj x u → G.Adj x v → u = v) :
    (G.induce ((insert x (insert y I) : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hx_not_in_c : ∀ k : ℕ, k ≤ c.length → (c.getVert k).1 ≠ x := by
    intro k hk hkx
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen_s]; omega

    let i := if k = c.length then 0 else k
    have hi_lt : i < c.length := by dsimp [i]; split_ifs <;> omega
    have hci : (c.getVert i).1 = x := by
      dsimp [i]
      split_ifs with hkl
      · simpa [hkl, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using hkx
      · exact hkx
    let prev := if i = 0 then c.length - 1 else i - 1
    let nxt := if i + 1 = c.length then 0 else i + 1
    have hprev_lt : prev < c.length := by dsimp [prev]; split_ifs <;> omega
    have hnxt_lt : nxt < c.length := by dsimp [nxt]; split_ifs <;> omega
    have hprev_ne_nxt : prev ≠ nxt := by dsimp [prev, nxt]; split_ifs <;> omega
    have hadj_nxt : G.Adj x (c.getVert nxt).1 := by
      have h1 : G.Adj (c.getVert i).1 (c.getVert (i + 1)).1 := c.adj_getVert_succ hi_lt
      dsimp [nxt]
      split_ifs with hi1
      · have h0 : c.getVert (i + 1) = c.getVert 0 := by
          rw [hi1, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [hci, h0] using h1
      · simpa [hci] using h1
    have hadj_prev : G.Adj x (c.getVert prev).1 := by
      have h1 : G.Adj (c.getVert prev).1 (c.getVert (prev + 1)).1 := c.adj_getVert_succ hprev_lt
      have hp1 : c.getVert (prev + 1) = c.getVert i := by
        dsimp [prev]
        split_ifs with hi0
        · have : c.length - 1 + 1 = c.length := by omega
          rw [this, SimpleGraph.Walk.getVert_length, hi0, SimpleGraph.Walk.getVert_zero]
        · congr 1; omega
      rw [hp1, hci] at h1
      exact SimpleGraph.Adj.symm h1
    have hp_mem : (c.getVert prev).1 ∈ I := by
      rcases Finset.mem_insert.mp (c.getVert prev).2 with hx | hyI
      · rw [hx] at hadj_prev; exact False.elim (G.loopless.irrefl x hadj_prev)
      · rcases Finset.mem_insert.mp hyI with hy | hI
        · rw [hy] at hadj_prev; exact False.elim (hnxy hadj_prev)
        · exact hI
    have hn_mem : (c.getVert nxt).1 ∈ I := by
      rcases Finset.mem_insert.mp (c.getVert nxt).2 with hx | hyI
      · rw [hx] at hadj_nxt; exact False.elim (G.loopless.irrefl x hadj_nxt)
      · rcases Finset.mem_insert.mp hyI with hy | hI
        · rw [hy] at hadj_nxt; exact False.elim (hnxy hadj_nxt)
        · exact hI
    have hpn_eq : c.getVert prev = c.getVert nxt :=
      Subtype.ext (hdeg _ hp_mem _ hn_mem hadj_prev hadj_nxt)

    let tp := if prev = 0 then c.length - 1 else prev - 1
    let tn := if nxt = 0 then c.length - 1 else nxt - 1
    have htp_lt : tp < c.support.tail.length := by dsimp [tp]; split_ifs <;> omega
    have htn_lt : tn < c.support.tail.length := by dsimp [tn]; split_ifs <;> omega
    have get_shift : ∀ j (hj : j < c.length),
        c.support.tail[if j = 0 then c.length - 1 else j - 1]'(by split_ifs <;> omega) = c.getVert j := by
      intro j hj
      rw [List.getElem_tail]
      split_ifs with hj0
      · have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hidx]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : c.length ≤ c.length),
          SimpleGraph.Walk.getVert_length, hj0, SimpleGraph.Walk.getVert_zero]
      · have hidx : j - 1 + 1 = j := by omega
        simp only [hidx]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : j ≤ c.length)).symm
    have heq_idx : (⟨tp, htp_lt⟩ : Fin c.support.tail.length) = ⟨tn, htn_lt⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by
        dsimp only
        rw [get_shift prev hprev_lt, get_shift nxt hnxt_lt, hpn_eq])
    have hv : tp = tn := congrArg Fin.val heq_idx
    dsimp [tp, tn] at hv
    split_ifs at hv <;> omega

  have hmem_sub : ∀ u : {w : V // w ∈ (insert x (insert y I) : Finset V)},
      u.1 ≠ x → u.1 ∈ (insert y I : Finset V) := by
    intro u hne
    rcases Finset.mem_insert.mp u.2 with hx | h
    · exact False.elim (hne hx)
    · exact h
  have hv_ne : v.1 ≠ x := by simpa using hx_not_in_c 0 (Nat.zero_le _)
  let φ : (G.induce ((insert y I : Finset V) : Set V)) →g
      (G.induce ((insert x (insert y I) : Finset V) : Set V)) :=
    { toFun := fun u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      map_rel' := fun h => h }
  let liftWalk : ∀ {a b : {w : V // w ∈ (insert x (insert y I) : Finset V)}}
      (w : (G.induce ((insert x (insert y I) : Finset V) : Set V)).Walk a b),
      (ha : a.1 ≠ x) → (hb : b.1 ≠ x) →
      (∀ k : ℕ, k ≤ w.length → (w.getVert k).1 ≠ x) →
      {w' : (G.induce ((insert y I : Finset V) : Set V)).Walk
          ⟨a.1, hmem_sub a ha⟩ ⟨b.1, hmem_sub b hb⟩ //
        w'.map φ = w} := by
    intro a b w
    induction w with
    | nil =>
      intro ha hb _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons p q r e rest ih =>
      intro ha hb hall
      have hq_ne : q.1 ≠ x := by simpa using hall 1 (by simp)
      have hrest : ∀ k, k ≤ rest.length → (rest.getVert k).1 ≠ x := fun k hk => by
        simpa using hall (k + 1) (by simp; omega)
      obtain ⟨r', hr'⟩ := ih hq_ne hb hrest
      exact ⟨SimpleGraph.Walk.cons (show (G.induce ((insert y I : Finset V) : Set V)).Adj
        ⟨p.1, hmem_sub p ha⟩ ⟨q.1, hmem_sub q hq_ne⟩ from e) r', by
        exact congrArg (SimpleGraph.Walk.cons e) hr'⟩
  obtain ⟨c', hc'⟩ := liftWalk c hv_ne hv_ne hx_not_in_c
  have hc'_cyc : c'.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · have hnd : (c'.map φ).edges.Nodup := hc' ▸ hc.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at hnd
      exact List.Nodup.of_map _ hnd
    · have hlen_eq : c'.length = c.length := by rw [← hc', SimpleGraph.Walk.length_map]
      intro hnil
      have h0 : c.length = 0 := by rw [← hlen_eq, hnil]; rfl
      exact hc.ne_nil (by
        cases c with
        | nil => rfl
        | cons _ _ => simp at h0)
    · have hnd : (c'.map φ).support.tail.Nodup := hc' ▸ hc.support_nodup
      rw [SimpleGraph.Walk.support_map] at hnd
      have hmap_tail : (c'.support.map φ).tail = c'.support.tail.map φ := by
        cases c'.support with
        | nil => rfl
        | cons _ _ => rfl
      rw [hmap_tail] at hnd
      exact List.Nodup.of_map φ hnd
  exact isAcyclic_induce_insert_of_indep G y hind _ hc'_cyc

theorem bip_four_four_min_deg_ge_two [Nontrivial V]
    (_hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {a : V} (ha : a ∈ A) :
    2 ≤ (B.filter (G.Adj a)).card := by
  by_contra hlt
  have hle1 : (B.filter (G.Adj a)).card ≤ 1 := by omega
  have hdeg : ∀ u ∈ B, ∀ v ∈ B, G.Adj a u → G.Adj a v → u = v := by
    intro u hu v hv hau hav
    by_contra hne
    have hsub : ({u, v} : Finset V) ⊆ B.filter (G.Adj a) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨hu, hau⟩
      · rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_filter.mpr ⟨hv, hav⟩
    have hc2 : 2 ≤ (B.filter (G.Adj a)).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (B.filter (G.Adj a)).card := Finset.card_le_card hsub
    omega
  have hA_erase : (A.erase a).card = 3 := by rw [Finset.card_erase_of_mem ha, hA]
  obtain ⟨a', ha'⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a).card)
  have ha'A : a' ∈ A := Finset.mem_of_mem_erase ha'
  have hne_aa' : a ≠ a' := (Finset.ne_of_mem_erase ha').symm
  have hacyc : (G.induce ((insert a (insert a' B) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_pair_of_indep_of_deg_le_one G a a' hindB (hindA a ha a' ha'A) hdeg
  have ha_not : a ∉ insert a' B := by
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hne_aa' rfl
    · exact Finset.disjoint_left.mp hdisj ha h
  have ha'_not : a' ∉ B := Finset.disjoint_left.mp hdisj ha'A
  have hcard6 : (insert a (insert a' B) : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem ha'_not, hB]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
    ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have h6le := le_csSup hbdd ⟨insert a (insert a' B), hcard6, hacyc⟩
  omega

theorem ext_has_neighbor_both_parts_of_k44 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    (∃ a ∈ A, G.Adj x a) ∧ (∃ b ∈ B, G.Adj x b) := by
  constructor
  · by_contra hno
    push Not at hno
    have hind : ∀ u ∈ insert x A, ∀ v ∈ insert x A, ¬ G.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huA <;>
        rcases Finset.mem_insert.mp hv with rfl | hvA
      · exact G.loopless.irrefl _ hadj
      · exact hno v hvA hadj
      · exact hno u huA (SimpleGraph.Adj.symm hadj)
      · exact hindA u huA v hvA hadj
    have hle := indep_le_four_of_connected_forest_le_five G hconn hf hind
    rw [Finset.card_insert_of_notMem hxA, hA] at hle
    omega
  · by_contra hno
    push Not at hno
    have hind : ∀ u ∈ insert x B, ∀ v ∈ insert x B, ¬ G.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huB <;>
        rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact G.loopless.irrefl _ hadj
      · exact hno v hvB hadj
      · exact hno u huB (SimpleGraph.Adj.symm hadj)
      · exact hindB u huB v hvB hadj
    have hle := indep_le_four_of_connected_forest_le_five G hconn hf hind
    rw [Finset.card_insert_of_notMem hxB, hB] at hle
    omega

theorem ext_deg_A_le_one_forces_all_B [Nontrivial V]
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B)
    (hdA : (A.filter (G.Adj x)).card ≤ 1) :
    ∀ b ∈ B, G.Adj x b := by
  intro b hb
  by_contra hnxb
  have hdeg : ∀ u ∈ A, ∀ v ∈ A, G.Adj x u → G.Adj x v → u = v := by
    intro u hu v hv hxu hxv
    by_contra hne
    have hsub : ({u, v} : Finset V) ⊆ A.filter (G.Adj x) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨hu, hxu⟩
      · rw [Finset.mem_singleton.mp hz]
        exact Finset.mem_filter.mpr ⟨hv, hxv⟩
    have hc2 : 2 ≤ (A.filter (G.Adj x)).card := by
      calc 2 = ({u, v} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ (A.filter (G.Adj x)).card := Finset.card_le_card hsub
    omega
  have hacyc : (G.induce ((insert x (insert b A) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_pair_of_indep_of_deg_le_one G x b hindA hnxb hdeg
  have hxb : x ≠ b := fun h => hxB (h ▸ hb)
  have hb_not : b ∉ A := Finset.disjoint_right.mp hdisj hb
  have hx_not : x ∉ insert b A := by
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hxb rfl
    · exact hxA h
  have hcard6 : (insert x (insert b A) : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hb_not, hA]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
    ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have h6le := le_csSup hbdd ⟨insert x (insert b A), hcard6, hacyc⟩
  omega

theorem ext_deg_ge_four_and_two_two_of_k44 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    4 ≤ (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card ∧
      ((A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card = 4 →
        (A.filter (G.Adj x)).card = 2 ∧ (B.filter (G.Adj x)).card = 2) := by
  obtain ⟨⟨a, haA, hxa⟩, ⟨b, hbB, hxb⟩⟩ :=
    ext_has_neighbor_both_parts_of_k44 G hconn hf hA hB hindA hindB hxA hxB
  have hdA_pos : 1 ≤ (A.filter (G.Adj x)).card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, hxa⟩⟩
  have hdB_pos : 1 ≤ (B.filter (G.Adj x)).card :=
    Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, hxb⟩⟩
  have h5_of_A1 : (A.filter (G.Adj x)).card = 1 → (B.filter (G.Adj x)).card = 4 := by
    intro h1
    have hall := ext_deg_A_le_one_forces_all_B G hf hdisj hA hindA hxA hxB (by omega)
    have hfilt : B.filter (G.Adj x) = B := Finset.filter_true_of_mem hall
    rw [hfilt, hB]
  have h5_of_B1 : (B.filter (G.Adj x)).card = 1 → (A.filter (G.Adj x)).card = 4 := by
    intro h1
    have hall := ext_deg_A_le_one_forces_all_B G hf hdisj.symm hB hindB hxB hxA (by omega)
    have hfilt : A.filter (G.Adj x) = A := Finset.filter_true_of_mem hall
    rw [hfilt, hA]
  constructor
  · by_cases hA1 : (A.filter (G.Adj x)).card = 1
    · have := h5_of_A1 hA1; omega
    · by_cases hB1 : (B.filter (G.Adj x)).card = 1
      · have := h5_of_B1 hB1; omega
      · omega
  · intro hsum
    by_cases hA1 : (A.filter (G.Adj x)).card = 1
    · have := h5_of_A1 hA1; omega
    · by_cases hB1 : (B.filter (G.Adj x)).card = 1
      · have := h5_of_B1 hB1; omega
      · omega

theorem isAcyclic_induce_pair_of_indep_of_inter_le_one {I : Finset V} (x y : V)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (hnxy : ¬ G.Adj x y)
    (hinter : ∀ u ∈ I, ∀ v ∈ I, G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v) :
    (G.induce ((insert x (insert y I) : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hlen_s]; omega

  have no_adj_xy : ∀ u w : V, (u = x ∨ u = y) → (w = x ∨ w = y) → ¬ G.Adj u w := by
    rintro u w (rfl | rfl) (rfl | rfl) hadj
    · exact G.loopless.irrefl _ hadj
    · exact hnxy hadj
    · exact hnxy (SimpleGraph.Adj.symm hadj)
    · exact G.loopless.irrefl _ hadj
  have get_shift : ∀ j (hj : j < c.length),
      c.support.tail[if j = 0 then c.length - 1 else j - 1]'(by split_ifs <;> omega) = c.getVert j := by
    intro j hj
    rw [List.getElem_tail]
    split_ifs with hj0
    · have hidx : c.length - 1 + 1 = c.length := by omega
      simp only [hidx]
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : c.length ≤ c.length),
        SimpleGraph.Walk.getVert_length, hj0, SimpleGraph.Walk.getVert_zero]
    · have hidx : j - 1 + 1 = j := by omega
      simp only [hidx]
      exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : j ≤ c.length)).symm

  have idx_inj : ∀ j1 j2 : ℕ, j1 < c.length → j2 < c.length →
      c.getVert j1 = c.getVert j2 → j1 = j2 := by
    intro j1 j2 h1 h2 heq
    let t1 := if j1 = 0 then c.length - 1 else j1 - 1
    let t2 := if j2 = 0 then c.length - 1 else j2 - 1
    have ht1 : t1 < c.support.tail.length := by dsimp [t1]; split_ifs <;> omega
    have ht2 : t2 < c.support.tail.length := by dsimp [t2]; split_ifs <;> omega
    have hfin : (⟨t1, ht1⟩ : Fin c.support.tail.length) = ⟨t2, ht2⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by
        dsimp only; rw [get_shift j1 h1, get_shift j2 h2, heq])
    have hv : t1 = t2 := congrArg Fin.val hfin
    dsimp [t1, t2] at hv
    split_ifs at hv <;> omega

  have mem_xy_or_I : ∀ j, ((c.getVert j).1 = x ∨ (c.getVert j).1 = y) ∨ (c.getVert j).1 ∈ I := by
    intro j
    rcases Finset.mem_insert.mp (c.getVert j).2 with hx | h
    · exact Or.inl (Or.inl hx)
    · rcases Finset.mem_insert.mp h with hy | hI
      · exact Or.inl (Or.inr hy)
      · exact Or.inr hI

  have hxy_step : ∀ j, j < c.length →
      (((c.getVert j).1 = x ∨ (c.getVert j).1 = y) → (c.getVert (j + 1)).1 ∈ I) ∧
      ((c.getVert j).1 ∈ I → ((c.getVert (j + 1)).1 = x ∨ (c.getVert (j + 1)).1 = y)) := by
    intro j hj
    have hadj : G.Adj (c.getVert j).1 (c.getVert (j + 1)).1 := c.adj_getVert_succ hj
    constructor
    · intro hxy
      rcases mem_xy_or_I (j + 1) with hxy' | hI
      · exact False.elim (no_adj_xy _ _ hxy hxy' hadj)
      · exact hI
    · intro hI
      rcases mem_xy_or_I (j + 1) with hxy' | hI'
      · exact hxy'
      · exact False.elim (hind _ hI _ hI' hadj)

  have hxy_at_0_or_1 : ∃ s : ℕ, s ≤ 1 ∧ ((c.getVert s).1 = x ∨ (c.getVert s).1 = y) := by
    rcases mem_xy_or_I 0 with h0 | h0I
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, (hxy_step 0 (by omega)).2 h0I⟩
  obtain ⟨s, hs1, hsxy⟩ := hxy_at_0_or_1

  have hlen4 : 4 ≤ c.length := by
    by_contra hlt3
    have hl3 : c.length = 3 := by omega
    have h1 := hxy_step 0 (by omega)
    have h2 := hxy_step 1 (by omega)
    have h3 := hxy_step 2 (by omega)
    have h30 : c.getVert 3 = c.getVert 0 := by
      rw [← hl3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rcases mem_xy_or_I 0 with h0 | h0I
    · have h1I : (c.getVert 1).1 ∈ I := h1.1 h0
      have h2xy : (c.getVert 2).1 = x ∨ (c.getVert 2).1 = y := h2.2 h1I
      have h3I : (c.getVert 3).1 ∈ I := h3.1 h2xy
      rw [h30] at h3I
      have hadj01 : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
      exact hind _ h3I _ h1I hadj01
    · have h1xy : (c.getVert 1).1 = x ∨ (c.getVert 1).1 = y := h1.2 h0I
      have h2I : (c.getVert 2).1 ∈ I := h2.1 h1xy
      have h3xy : (c.getVert 3).1 = x ∨ (c.getVert 3).1 = y := h3.2 h2I
      rw [h30] at h3xy
      have hadj01 : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
      exact no_adj_xy _ _ h3xy h1xy hadj01

  have hs1_I : (c.getVert (s + 1)).1 ∈ I := (hxy_step s (by omega)).1 hsxy
  have hs2_xy : (c.getVert (s + 2)).1 = x ∨ (c.getVert (s + 2)).1 = y :=
    (hxy_step (s + 1) (by omega)).2 hs1_I
  have hs3_I : (c.getVert (s + 3)).1 ∈ I := (hxy_step (s + 2) (by omega)).1 hs2_xy
  have hs_ne : (c.getVert s).1 ≠ (c.getVert (s + 2)).1 :=
    fun heq => by
      have := idx_inj s (s + 2) (by omega) (by omega) (Subtype.ext heq)
      omega
  have hxy_pair : ((c.getVert s).1 = x ∧ (c.getVert (s + 2)).1 = y) ∨
      ((c.getVert s).1 = y ∧ (c.getVert (s + 2)).1 = x) := by
    rcases hsxy with hx | hy <;> rcases hs2_xy with hx2 | hy2
    · exact False.elim (hs_ne (hx.trans hx2.symm))
    · exact Or.inl ⟨hx, hy2⟩
    · exact Or.inr ⟨hy, hx2⟩
    · exact False.elim (hs_ne (hy.trans hy2.symm))
  have hlen_eq4 : c.length = 4 := by
    by_contra hne4
    have hge5 : 5 ≤ c.length := by omega
    have hs4_xy : (c.getVert (s + 4)).1 = x ∨ (c.getVert (s + 4)).1 = y :=
      (hxy_step (s + 3) (by omega)).2 hs3_I
    have hs4_lt : s + 4 < c.length := by
      by_contra hnotlt
      have hs1_eq : s = 1 := by omega
      have hl5 : c.length = 5 := by omega
      have h0I : (c.getVert 0).1 ∈ I := by
        have h1 := c.adj_getVert_succ (by omega : 0 < c.length)
        rcases mem_xy_or_I 0 with h0 | h0I
        · exact False.elim (no_adj_xy _ _ h0 (by simpa [hs1_eq] using hsxy) h1)
        · exact h0I
      have hwrap : c.getVert 5 = c.getVert 0 := by
        rw [← hl5, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      have h4_adj_0 : G.Adj (c.getVert 4).1 (c.getVert 0).1 := by
        simpa [hwrap] using c.adj_getVert_succ (by omega : 4 < c.length)
      have h4I : (c.getVert 4).1 ∈ I := by simpa [hs1_eq] using hs3_I
      exact hind _ h4I _ h0I h4_adj_0
    have hv04 : (c.getVert s).1 ≠ (c.getVert (s + 4)).1 :=
      fun heq => by have := idx_inj s (s + 4) (by omega) hs4_lt (Subtype.ext heq); omega
    have hv24 : (c.getVert (s + 2)).1 ≠ (c.getVert (s + 4)).1 :=
      fun heq => by have := idx_inj (s + 2) (s + 4) (by omega) hs4_lt (Subtype.ext heq); omega
    rcases hxy_pair with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases hs4_xy with hc4 | hc4
    · exact hv04 (ha.trans hc4.symm)
    · exact hv24 (hb.trans hc4.symm)
    · exact hv24 (hb.trans hc4.symm)
    · exact hv04 (ha.trans hc4.symm)

  let u := (c.getVert 0).1
  let v1 := (c.getVert 1).1
  let v2 := (c.getVert 2).1
  let v3 := (c.getVert 3).1
  have e01 : G.Adj u v1 := c.adj_getVert_succ (by omega)
  have e12 : G.Adj v1 v2 := c.adj_getVert_succ (by omega)
  have e23 : G.Adj v2 v3 := c.adj_getVert_succ (by omega)
  have e30 : G.Adj v3 u := by
    have h := c.adj_getVert_succ (by omega : 3 < c.length)
    have hw : c.getVert 4 = c.getVert 0 := by
      rw [← hlen_eq4, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rw [hw] at h
    exact h
  have h02_ne : u ≠ v2 := fun h => by
    have := idx_inj 0 2 (by omega) (by omega) (Subtype.ext h); omega
  have h13_ne : v1 ≠ v3 := fun h => by
    have := idx_inj 1 3 (by omega) (by omega) (Subtype.ext h); omega
  rcases mem_xy_or_I 0 with h0xy | h0I
  · have h1I : v1 ∈ I := (hxy_step 0 (by omega)).1 h0xy
    have h2xy : v2 = x ∨ v2 = y := (hxy_step 1 (by omega)).2 h1I
    have h3I : v3 ∈ I := (hxy_step 2 (by omega)).1 h2xy
    rcases h0xy with hx | hy <;> rcases h2xy with hx2 | hy2
    · exact h02_ne (hx.trans hx2.symm)
    · exact h13_ne (hinter v1 h1I v3 h3I (hx ▸ e01) (hy2 ▸ SimpleGraph.Adj.symm e12)
        (hx ▸ SimpleGraph.Adj.symm e30) (hy2 ▸ e23))
    · exact h13_ne (hinter v1 h1I v3 h3I (hx2 ▸ SimpleGraph.Adj.symm e12) (hy ▸ e01)
        (hx2 ▸ e23) (hy ▸ SimpleGraph.Adj.symm e30))
    · exact h02_ne (hy.trans hy2.symm)
  · have h1xy : v1 = x ∨ v1 = y := (hxy_step 0 (by omega)).2 h0I
    have h2I : v2 ∈ I := (hxy_step 1 (by omega)).1 h1xy
    have h3xy : v3 = x ∨ v3 = y := (hxy_step 2 (by omega)).2 h2I
    rcases h1xy with hx | hy <;> rcases h3xy with hx3 | hy3
    · exact h13_ne (hx.trans hx3.symm)
    · exact h02_ne (hinter u h0I v2 h2I (hx ▸ SimpleGraph.Adj.symm e01) (hy3 ▸ e30)
        (hx ▸ e12) (hy3 ▸ SimpleGraph.Adj.symm e23))
    · exact h02_ne (hinter u h0I v2 h2I (hx3 ▸ e30) (hy ▸ SimpleGraph.Adj.symm e01)
        (hx3 ▸ SimpleGraph.Adj.symm e23) (hy ▸ e12))
    · exact h13_ne (hy.trans hy3.symm)

theorem ext_deg_A_eq_two_no_miss_to_non_nb_B [Nontrivial V]
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    {x a b : V} (hxA : x ∉ A) (hxB : x ∉ B)
    (hdA : (A.filter (G.Adj x)).card = 2)
    (haA : a ∈ A) (hxa : G.Adj x a)
    (hbB : b ∈ B) (hnxb : ¬ G.Adj x b)
    (hnab : ¬ G.Adj a b) : False := by
  have hinter : ∀ u ∈ A, ∀ v ∈ A, G.Adj x u → G.Adj b u → G.Adj x v → G.Adj b v → u = v := by
    intro u hu v hv hxu hbu hxv hbv
    by_contra hne
    have hna_u : u ≠ a := fun h => hnab (SimpleGraph.Adj.symm (h ▸ hbu))
    have hna_v : v ≠ a := fun h => hnab (SimpleGraph.Adj.symm (h ▸ hbv))
    have hsub : ({a, u, v} : Finset V) ⊆ A.filter (G.Adj x) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact Finset.mem_filter.mpr ⟨haA, hxa⟩
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_filter.mpr ⟨hu, hxu⟩
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_filter.mpr ⟨hv, hxv⟩
    have hc3 : 3 ≤ (A.filter (G.Adj x)).card := by
      have ha_not : a ∉ ({u, v} : Finset V) := by
        simp [hna_u.symm, hna_v.symm]
      calc 3 = ({a, u, v} : Finset V).card := by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hne]
        _ ≤ (A.filter (G.Adj x)).card := Finset.card_le_card hsub
    omega
  have hacyc : (G.induce ((insert x (insert b A) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_pair_of_indep_of_inter_le_one G x b hindA hnxb hinter
  have hb_not : b ∉ A := Finset.disjoint_right.mp hdisj hbB
  have hx_not : x ∉ insert b A := by
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hxB hbB
    · exact hxA h
  have hcard6 : (insert x (insert b A) : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hb_not, hA]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
    ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have h6le := le_csSup hbdd ⟨insert x (insert b A), hcard6, hacyc⟩
  omega

theorem isAcyclic_induce_insert_of_deg_le_one {S : Finset V} (x : V)
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hdeg : ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → u = v) :
    (G.induce ((insert x S : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hx_not_in_c : ∀ k : ℕ, k ≤ c.length → (c.getVert k).1 ≠ x := by
    intro k hk hkx
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen_s]; omega
    let i := if k = c.length then 0 else k
    have hi_lt : i < c.length := by dsimp [i]; split_ifs <;> omega
    have hci : (c.getVert i).1 = x := by
      dsimp [i]
      split_ifs with hkl
      · simpa [hkl, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero] using hkx
      · exact hkx
    let prev := if i = 0 then c.length - 1 else i - 1
    let nxt := if i + 1 = c.length then 0 else i + 1
    have hprev_lt : prev < c.length := by dsimp [prev]; split_ifs <;> omega
    have hnxt_lt : nxt < c.length := by dsimp [nxt]; split_ifs <;> omega
    have hprev_ne_nxt : prev ≠ nxt := by dsimp [prev, nxt]; split_ifs <;> omega
    have hadj_nxt : G.Adj x (c.getVert nxt).1 := by
      have h1 : G.Adj (c.getVert i).1 (c.getVert (i + 1)).1 := c.adj_getVert_succ hi_lt
      dsimp [nxt]
      split_ifs with hi1
      · have h0 : c.getVert (i + 1) = c.getVert 0 := by
          rw [hi1, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        simpa [hci, h0] using h1
      · simpa [hci] using h1
    have hadj_prev : G.Adj x (c.getVert prev).1 := by
      have h1 : G.Adj (c.getVert prev).1 (c.getVert (prev + 1)).1 := c.adj_getVert_succ hprev_lt
      have hp1 : c.getVert (prev + 1) = c.getVert i := by
        dsimp [prev]
        split_ifs with hi0
        · have : c.length - 1 + 1 = c.length := by omega
          rw [this, SimpleGraph.Walk.getVert_length, hi0, SimpleGraph.Walk.getVert_zero]
        · congr 1; omega
      rw [hp1, hci] at h1
      exact SimpleGraph.Adj.symm h1
    have hp_mem : (c.getVert prev).1 ∈ S := by
      rcases Finset.mem_insert.mp (c.getVert prev).2 with hx | hmem
      · rw [hx] at hadj_prev; exact False.elim (G.loopless.irrefl x hadj_prev)
      · exact hmem
    have hn_mem : (c.getVert nxt).1 ∈ S := by
      rcases Finset.mem_insert.mp (c.getVert nxt).2 with hx | hmem
      · rw [hx] at hadj_nxt; exact False.elim (G.loopless.irrefl x hadj_nxt)
      · exact hmem
    have hpn_eq : c.getVert prev = c.getVert nxt :=
      Subtype.ext (hdeg _ hp_mem _ hn_mem hadj_prev hadj_nxt)
    let tp := if prev = 0 then c.length - 1 else prev - 1
    let tn := if nxt = 0 then c.length - 1 else nxt - 1
    have htp_lt : tp < c.support.tail.length := by dsimp [tp]; split_ifs <;> omega
    have htn_lt : tn < c.support.tail.length := by dsimp [tn]; split_ifs <;> omega
    have get_shift : ∀ j (hj : j < c.length),
        c.support.tail[if j = 0 then c.length - 1 else j - 1]'(by split_ifs <;> omega) = c.getVert j := by
      intro j hj
      rw [List.getElem_tail]
      split_ifs with hj0
      · have hidx : c.length - 1 + 1 = c.length := by omega
        simp only [hidx]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : c.length ≤ c.length),
          SimpleGraph.Walk.getVert_length, hj0, SimpleGraph.Walk.getVert_zero]
      · have hidx : j - 1 + 1 = j := by omega
        simp only [hidx]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega : j ≤ c.length)).symm
    have heq_idx : (⟨tp, htp_lt⟩ : Fin c.support.tail.length) = ⟨tn, htn_lt⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by
        dsimp only
        rw [get_shift prev hprev_lt, get_shift nxt hnxt_lt, hpn_eq])
    have hv : tp = tn := congrArg Fin.val heq_idx
    dsimp [tp, tn] at hv
    split_ifs at hv <;> omega
  have hmem_sub : ∀ u : {w : V // w ∈ (insert x S : Finset V)}, u.1 ≠ x → u.1 ∈ S := by
    intro u hne
    rcases Finset.mem_insert.mp u.2 with hx | h
    · exact False.elim (hne hx)
    · exact h
  have hv_ne : v.1 ≠ x := by simpa using hx_not_in_c 0 (Nat.zero_le _)
  let φ : (G.induce (S : Set V)) →g (G.induce ((insert x S : Finset V) : Set V)) :=
    { toFun := fun u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩
      map_rel' := fun h => h }
  let liftWalk : ∀ {a b : {w : V // w ∈ (insert x S : Finset V)}}
      (w : (G.induce ((insert x S : Finset V) : Set V)).Walk a b),
      (ha : a.1 ≠ x) → (hb : b.1 ≠ x) →
      (∀ k : ℕ, k ≤ w.length → (w.getVert k).1 ≠ x) →
      {w' : (G.induce (S : Set V)).Walk ⟨a.1, hmem_sub a ha⟩ ⟨b.1, hmem_sub b hb⟩ //
        w'.map φ = w} := by
    intro a b w
    induction w with
    | nil =>
      intro _ _ _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons p q r e rest ih =>
      intro ha hb hall
      have hq_ne : q.1 ≠ x := by simpa using hall 1 (by simp)
      have hrest : ∀ k, k ≤ rest.length → (rest.getVert k).1 ≠ x := fun k hk => by
        simpa using hall (k + 1) (by simp; omega)
      obtain ⟨r', hr'⟩ := ih hq_ne hb hrest
      exact ⟨SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj
        ⟨p.1, hmem_sub p ha⟩ ⟨q.1, hmem_sub q hq_ne⟩ from e) r',
        congrArg (SimpleGraph.Walk.cons e) hr'⟩
  obtain ⟨c', hc'⟩ := liftWalk c hv_ne hv_ne hx_not_in_c
  have hc'_cyc : c'.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · have hnd : (c'.map φ).edges.Nodup := hc' ▸ hc.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at hnd
      exact List.Nodup.of_map _ hnd
    · have hlen_eq : c'.length = c.length := by rw [← hc', SimpleGraph.Walk.length_map]
      intro hnil
      have h0 : c.length = 0 := by rw [← hlen_eq, hnil]; rfl
      exact hc.ne_nil (by
        cases c with
        | nil => rfl
        | cons _ _ => simp at h0)
    · have hnd : (c'.map φ).support.tail.Nodup := hc' ▸ hc.support_nodup
      rw [SimpleGraph.Walk.support_map] at hnd
      have hmap_tail : (c'.support.map φ).tail = c'.support.tail.map φ := by
        cases c'.support with
        | nil => rfl
        | cons _ _ => rfl
      rw [hmap_tail] at hnd
      exact List.Nodup.of_map φ hnd
  exact hS _ hc'_cyc

theorem no_q3_case1_in_forest_le_five [Nontrivial V]
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {x a1 a3 a4 b3 b4 : V}
    (hx_a1 : x ≠ a1) (hx_a3 : x ≠ a3) (hx_a4 : x ≠ a4) (hx_b3 : x ≠ b3) (hx_b4 : x ≠ b4)
    (ha1_a3 : a1 ≠ a3) (ha1_a4 : a1 ≠ a4) (ha1_b3 : a1 ≠ b3) (ha1_b4 : a1 ≠ b4)
    (ha3_a4 : a3 ≠ a4) (ha3_b3 : a3 ≠ b3) (ha3_b4 : a3 ≠ b4)
    (ha4_b3 : a4 ≠ b3) (ha4_b4 : a4 ≠ b4) (hb3_b4 : b3 ≠ b4)
    (hna13 : ¬ G.Adj a1 a3) (hna14 : ¬ G.Adj a1 a4) (hna34 : ¬ G.Adj a3 a4)
    (hnb34 : ¬ G.Adj b3 b4)
    (hna3b3 : ¬ G.Adj a3 b3) (hna4b4 : ¬ G.Adj a4 b4)
    (hnxa3 : ¬ G.Adj x a3) (hnxa4 : ¬ G.Adj x a4) (hnxb3 : ¬ G.Adj x b3) (hnxb4 : ¬ G.Adj x b4) :
    False := by
  let S3 : Finset V := {a1, b3, b4}
  let S4 : Finset V := insert a4 S3
  let S5 : Finset V := insert a3 S4
  let S6 : Finset V := insert x S5
  have hS3 : (G.induce (S3 : Set V)).IsAcyclic := by
    have : S3 = insert a1 ({b3, b4} : Finset V) := rfl
    rw [this]
    refine isAcyclic_induce_insert_of_indep G a1 ?_
    intro u hu v hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact hnb34 hadj
    · exact hnb34 (SimpleGraph.Adj.symm hadj)
    · exact G.loopless.irrefl _ hadj
  have hS4 : (G.induce (S4 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G a4 hS3 ?_
    intro u hu v hv h4u h4v
    have is_b3 : ∀ w ∈ S3, G.Adj a4 w → w = b3 := by
      intro w hw h4w
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact False.elim (hna14 (SimpleGraph.Adj.symm h4w))
      · rfl
      · exact False.elim (hna4b4 h4w)
    exact (is_b3 u hu h4u).trans (is_b3 v hv h4v).symm
  have hS5 : (G.induce (S5 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G a3 hS4 ?_
    intro u hu v hv h3u h3v
    have is_b4 : ∀ w ∈ S4, G.Adj a3 w → w = b4 := by
      intro w hw h3w
      simp only [S4, S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact False.elim (hna34 h3w)
      · exact False.elim (hna13 (SimpleGraph.Adj.symm h3w))
      · exact False.elim (hna3b3 h3w)
      · rfl
    exact (is_b4 u hu h3u).trans (is_b4 v hv h3v).symm
  have hS6 : (G.induce (S6 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G x hS5 ?_
    intro u hu v hv hxu hxv
    have is_a1 : ∀ w ∈ S5, G.Adj x w → w = a1 := by
      intro w hw hxw
      simp only [S5, S4, S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnxa3 hxw)
      · exact False.elim (hnxa4 hxw)
      · rfl
      · exact False.elim (hnxb3 hxw)
      · exact False.elim (hnxb4 hxw)
    exact (is_a1 u hu hxu).trans (is_a1 v hv hxv).symm
  have hcard6 : S6.card = 6 := by
    simp only [S6, S5, S4, S3]
    rw [Finset.card_insert_of_notMem (by simp [hx_a3, hx_a4, hx_a1, hx_b3, hx_b4]),
      Finset.card_insert_of_notMem (by simp [ha3_a4, ha1_a3.symm, ha3_b3, ha3_b4]),
      Finset.card_insert_of_notMem (by simp [ha1_a4.symm, ha4_b3, ha4_b4]),
      Finset.card_insert_of_notMem (by simp [ha1_b3, ha1_b4]),
      Finset.card_pair hb3_b4]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
    ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have h6le := le_csSup hbdd ⟨S6, hcard6, hS6⟩
  omega

theorem ext_deg_ge_five_of_q3 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hmatchA : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)
    (hmatchB : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj a b)
    (hmatchA_inj : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b ∈ B, ¬ G.Adj a1 b → ¬ G.Adj a2 b → a1 = a2)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    5 ≤ (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card := by
  obtain ⟨hge4, h22⟩ := ext_deg_ge_four_and_two_two_of_k44 G hconn hf hdisj hA hB hindA hindB hxA hxB
  by_contra hlt5
  have heq4 : (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card = 4 := by omega
  obtain ⟨hdA2, hdB2⟩ := h22 heq4

  obtain ⟨a1, ha1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (A.filter (G.Adj x)).card)
  obtain ⟨ha1A, hxa1⟩ := Finset.mem_filter.mp ha1_mem

  let MA := A.filter (fun u => ¬ G.Adj x u)
  let MB := B.filter (fun u => ¬ G.Adj x u)
  have hMA_card : MA.card = 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := G.Adj x)
    dsimp only [MA]; omega
  have hMB_card : MB.card = 2 := by
    have hsum := Finset.card_filter_add_card_filter_not (s := B) (p := G.Adj x)
    dsimp only [MB]; omega
  obtain ⟨a3, a4, ha34, hMA_eq⟩ := Finset.card_eq_two.mp hMA_card
  have ha3_mem : a3 ∈ MA := by rw [hMA_eq]; simp
  have ha4_mem : a4 ∈ MA := by rw [hMA_eq]; simp
  obtain ⟨ha3A, hnxa3⟩ := Finset.mem_filter.mp ha3_mem
  obtain ⟨ha4A, hnxa4⟩ := Finset.mem_filter.mp ha4_mem

  obtain ⟨b3, hb3B, hna3b3⟩ := hmatchA a3 ha3A
  obtain ⟨b4, hb4B, hna4b4⟩ := hmatchA a4 ha4A
  have hb34 : b3 ≠ b4 := fun h => ha34 (hmatchA_inj a3 ha3A a4 ha4A b3 hb3B hna3b3 (h ▸ hna4b4))

  have hnxb3 : ¬ G.Adj x b3 := by
    intro hxb3
    exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj.symm hB hindB hxB hxA hdB2 hb3B hxb3
      ha3A hnxa3 (fun h => hna3b3 (SimpleGraph.Adj.symm h))
  have hnxb4 : ¬ G.Adj x b4 := by
    intro hxb4
    exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj.symm hB hindB hxB hxA hdB2 hb4B hxb4
      ha4A hnxa4 (fun h => hna4b4 (SimpleGraph.Adj.symm h))

  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hx_ne : ∀ u, u ∈ A ∨ u ∈ B → x ≠ u := by
    rintro u (h | h) rfl
    · exact hxA h
    · exact hxB h
  exact no_q3_case1_in_forest_le_five G hf
    (hx_ne a1 (Or.inl ha1A)) (hx_ne a3 (Or.inl ha3A)) (hx_ne a4 (Or.inl ha4A))
    (hx_ne b3 (Or.inr hb3B)) (hx_ne b4 (Or.inr hb4B))
    (fun h => hnxa3 (h ▸ hxa1)) (fun h => hnxa4 (h ▸ hxa1))
    (hAB a1 ha1A b3 hb3B) (hAB a1 ha1A b4 hb4B)
    ha34 (hAB a3 ha3A b3 hb3B) (hAB a3 ha3A b4 hb4B)
    (hAB a4 ha4A b3 hb3B) (hAB a4 ha4A b4 hb4B) hb34
    (hindA a1 ha1A a3 ha3A) (hindA a1 ha1A a4 ha4A) (hindA a3 ha3A a4 ha4A)
    (hindB b3 hb3B b4 hb4B) hna3b3 hna4b4
    hnxa3 hnxa4 hnxb3 hnxb4

theorem no_p3_sub1_in_forest_le_five [Nontrivial V]
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {x a0 b0 b1 b2 b3 : V}
    (hx_a0 : x ≠ a0) (hx_b0 : x ≠ b0) (hx_b1 : x ≠ b1) (hx_b2 : x ≠ b2) (hx_b3 : x ≠ b3)
    (ha0_b0 : a0 ≠ b0) (ha0_b1 : a0 ≠ b1) (ha0_b2 : a0 ≠ b2) (ha0_b3 : a0 ≠ b3)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3)
    (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) (hb23 : b2 ≠ b3)
    (hnb01 : ¬ G.Adj b0 b1) (hnb02 : ¬ G.Adj b0 b2) (hnb03 : ¬ G.Adj b0 b3)
    (hnb12 : ¬ G.Adj b1 b2) (hnb13 : ¬ G.Adj b1 b3) (hnb23 : ¬ G.Adj b2 b3)
    (hna0b0 : ¬ G.Adj a0 b0) (hna0b1 : ¬ G.Adj a0 b1)
    (hnxb2 : ¬ G.Adj x b2) (hnxb3 : ¬ G.Adj x b3) : False := by
  let S3 : Finset V := {a0, b2, b3}
  let S4 : Finset V := insert x S3
  let S5 : Finset V := insert b1 S4
  let S6 : Finset V := insert b0 S5
  have hS3 : (G.induce (S3 : Set V)).IsAcyclic := by
    have : S3 = insert a0 ({b2, b3} : Finset V) := rfl
    rw [this]
    refine isAcyclic_induce_insert_of_indep G a0 ?_
    intro u hu v hv hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact hnb23 hadj
    · exact hnb23 (SimpleGraph.Adj.symm hadj)
    · exact G.loopless.irrefl _ hadj
  have hS4 : (G.induce (S4 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G x hS3 ?_
    intro u hu v hv hxu hxv
    have is_a0 : ∀ w ∈ S3, G.Adj x w → w = a0 := by
      intro w hw hxw
      simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · rfl
      · exact False.elim (hnxb2 hxw)
      · exact False.elim (hnxb3 hxw)
    exact (is_a0 u hu hxu).trans (is_a0 v hv hxv).symm
  have hS5 : (G.induce (S5 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G b1 hS4 ?_
    intro u hu v hv h1u h1v
    have is_x : ∀ w ∈ S4, G.Adj b1 w → w = x := by
      intro w hw h1w
      simp only [S4, S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · rfl
      · exact False.elim (hna0b1 (SimpleGraph.Adj.symm h1w))
      · exact False.elim (hnb12 h1w)
      · exact False.elim (hnb13 h1w)
    exact (is_x u hu h1u).trans (is_x v hv h1v).symm
  have hS6 : (G.induce (S6 : Set V)).IsAcyclic := by
    refine isAcyclic_induce_insert_of_deg_le_one G b0 hS5 ?_
    intro u hu v hv h0u h0v
    have is_x : ∀ w ∈ S5, G.Adj b0 w → w = x := by
      intro w hw h0w
      simp only [S5, S4, S3, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl
      · exact False.elim (hnb01 h0w)
      · rfl
      · exact False.elim (hna0b0 (SimpleGraph.Adj.symm h0w))
      · exact False.elim (hnb02 h0w)
      · exact False.elim (hnb03 h0w)
    exact (is_x u hu h0u).trans (is_x v hv h0v).symm
  have hcard6 : S6.card = 6 := by
    simp only [S6, S5, S4, S3]
    rw [Finset.card_insert_of_notMem (by simp [hb01, hx_b0.symm, ha0_b0.symm, hb02, hb03]),
      Finset.card_insert_of_notMem (by simp [hx_b1.symm, ha0_b1.symm, hb12, hb13]),
      Finset.card_insert_of_notMem (by simp [hx_a0, hx_b2, hx_b3]),
      Finset.card_insert_of_notMem (by simp [ha0_b2, ha0_b3]),
      Finset.card_pair hb23]
  have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
    ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have h6le := le_csSup hbdd ⟨S6, hcard6, hS6⟩
  omega

theorem ext_deg_ge_five_of_p3 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {a0 b0 b1 : V} (ha0A : a0 ∈ A) (hb0B : b0 ∈ B) (hb1B : b1 ∈ B) (hb01 : b0 ≠ b1)
    (hna0b0 : ¬ G.Adj a0 b0) (hna0b1 : ¬ G.Adj a0 b1)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    5 ≤ (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card := by
  obtain ⟨hge4, h22⟩ := ext_deg_ge_four_and_two_two_of_k44 G hconn hf hdisj hA hB hindA hindB hxA hxB
  by_contra hlt5
  have heq4 : (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card = 4 := by omega
  obtain ⟨hdA2, hdB2⟩ := h22 heq4
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
  have hx_ne : ∀ u, u ∈ A ∨ u ∈ B → x ≠ u := by
    rintro u (h | h) rfl
    · exact hxA h
    · exact hxB h
  by_cases hxa0 : G.Adj x a0
  ·
    have hxb0 : G.Adj x b0 := by
      by_contra h
      exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj hA hindA hxA hxB hdA2
        ha0A hxa0 hb0B h hna0b0
    have hxb1 : G.Adj x b1 := by
      by_contra h
      exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj hA hindA hxA hxB hdA2
        ha0A hxa0 hb1B h hna0b1
    let MB := B.filter (fun u => ¬ G.Adj x u)
    have hMB_card : MB.card = 2 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := B) (p := G.Adj x)
      dsimp only [MB]; omega
    obtain ⟨b2, b3, hb23, hMB_eq⟩ := Finset.card_eq_two.mp hMB_card
    obtain ⟨hb2B, hnxb2⟩ := Finset.mem_filter.mp (by rw [hMB_eq]; simp : b2 ∈ MB)
    obtain ⟨hb3B, hnxb3⟩ := Finset.mem_filter.mp (by rw [hMB_eq]; simp : b3 ∈ MB)
    exact no_p3_sub1_in_forest_le_five G hf
      (hx_ne a0 (Or.inl ha0A)) (hx_ne b0 (Or.inr hb0B)) (hx_ne b1 (Or.inr hb1B))
      (hx_ne b2 (Or.inr hb2B)) (hx_ne b3 (Or.inr hb3B))
      (hAB a0 ha0A b0 hb0B) (hAB a0 ha0A b1 hb1B) (hAB a0 ha0A b2 hb2B) (hAB a0 ha0A b3 hb3B)
      hb01 (fun h => hnxb2 (h ▸ hxb0)) (fun h => hnxb3 (h ▸ hxb0))
      (fun h => hnxb2 (h ▸ hxb1)) (fun h => hnxb3 (h ▸ hxb1)) hb23
      (hindB b0 hb0B b1 hb1B) (hindB b0 hb0B b2 hb2B) (hindB b0 hb0B b3 hb3B)
      (hindB b1 hb1B b2 hb2B) (hindB b1 hb1B b3 hb3B) (hindB b2 hb2B b3 hb3B)
      hna0b0 hna0b1 hnxb2 hnxb3
  ·
    have hnxb0 : ¬ G.Adj x b0 := by
      intro hxb0
      exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj.symm hB hindB hxB hxA hdB2
        hb0B hxb0 ha0A hxa0 (fun h => hna0b0 (SimpleGraph.Adj.symm h))
    have hnxb1 : ¬ G.Adj x b1 := by
      intro hxb1
      exact ext_deg_A_eq_two_no_miss_to_non_nb_B G hf hdisj.symm hB hindB hxB hxA hdB2
        hb1B hxb1 ha0A hxa0 (fun h => hna0b1 (SimpleGraph.Adj.symm h))
    let MA := A.filter (fun u => ¬ G.Adj x u)
    have hMA_card : MA.card = 2 := by
      have hsum := Finset.card_filter_add_card_filter_not (s := A) (p := G.Adj x)
      dsimp only [MA]; omega
    have ha0_MA : a0 ∈ MA := Finset.mem_filter.mpr ⟨ha0A, hxa0⟩
    have hMA_e : (MA.erase a0).card = 1 := by rw [Finset.card_erase_of_mem ha0_MA, hMA_card]
    obtain ⟨a3, ha3_mem⟩ := Finset.card_pos.mp (by omega : 0 < (MA.erase a0).card)
    have ha3_MA : a3 ∈ MA := Finset.mem_of_mem_erase ha3_mem
    have ha30 : a3 ≠ a0 := Finset.ne_of_mem_erase ha3_mem
    obtain ⟨ha3A, hnxa3⟩ := Finset.mem_filter.mp ha3_MA
    obtain ⟨b2, hb2_mem⟩ := Finset.card_pos.mp (by omega : 0 < (B.filter (G.Adj x)).card)
    obtain ⟨hb2B, hxb2⟩ := Finset.mem_filter.mp hb2_mem
    have hb20 : b2 ≠ b0 := fun h => hnxb0 (h ▸ hxb2)
    have hb21 : b2 ≠ b1 := fun h => hnxb1 (h ▸ hxb2)
    let S2 : Finset V := {a3, b2}
    let S3 : Finset V := insert b1 S2
    let S4 : Finset V := insert b0 S3
    let S5 : Finset V := insert a0 S4
    let S6 : Finset V := insert x S5
    have hS2 : (G.induce (S2 : Set V)).IsAcyclic := by
      have : S2 = insert a3 ({b2} : Finset V) := rfl
      rw [this]
      refine isAcyclic_induce_insert_of_indep G a3 ?_
      intro u hu v hv hadj
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at hadj
      exact G.loopless.irrefl _ hadj
    have hS3 : (G.induce (S3 : Set V)).IsAcyclic := by
      refine isAcyclic_induce_insert_of_deg_le_one G b1 hS2 ?_
      intro u hu v hv h1u h1v
      have is_a3 : ∀ w ∈ S2, G.Adj b1 w → w = a3 := by
        intro w hw h1w
        simp only [S2, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · rfl
        · exact False.elim (hindB b1 hb1B w hb2B h1w)
      exact (is_a3 u hu h1u).trans (is_a3 v hv h1v).symm
    have hS4 : (G.induce (S4 : Set V)).IsAcyclic := by
      refine isAcyclic_induce_insert_of_deg_le_one G b0 hS3 ?_
      intro u hu v hv h0u h0v
      have is_a3 : ∀ w ∈ S3, G.Adj b0 w → w = a3 := by
        intro w hw h0w
        simp only [S3, S2, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact False.elim (hindB b0 hb0B w hb1B h0w)
        · rfl
        · exact False.elim (hindB b0 hb0B w hb2B h0w)
      exact (is_a3 u hu h0u).trans (is_a3 v hv h0v).symm
    have hS5 : (G.induce (S5 : Set V)).IsAcyclic := by
      refine isAcyclic_induce_insert_of_deg_le_one G a0 hS4 ?_
      intro u hu v hv h0u h0v
      have is_b2 : ∀ w ∈ S4, G.Adj a0 w → w = b2 := by
        intro w hw h0w
        simp only [S4, S3, S2, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl
        · exact False.elim (hna0b0 h0w)
        · exact False.elim (hna0b1 h0w)
        · exact False.elim (hindA a0 ha0A w ha3A h0w)
        · rfl
      exact (is_b2 u hu h0u).trans (is_b2 v hv h0v).symm
    have hS6 : (G.induce (S6 : Set V)).IsAcyclic := by
      refine isAcyclic_induce_insert_of_deg_le_one G x hS5 ?_
      intro u hu v hv hxu hxv
      have is_b2 : ∀ w ∈ S5, G.Adj x w → w = b2 := by
        intro w hw hxw
        simp only [S5, S4, S3, S2, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact False.elim (hxa0 hxw)
        · exact False.elim (hnxb0 hxw)
        · exact False.elim (hnxb1 hxw)
        · exact False.elim (hnxa3 hxw)
        · rfl
      exact (is_b2 u hu hxu).trans (is_b2 v hv hxv).symm
    have hcard6 : S6.card = 6 := by
      simp only [S6, S5, S4, S3, S2]
      rw [Finset.card_insert_of_notMem (by simp [hx_ne a0 (Or.inl ha0A), hx_ne b0 (Or.inr hb0B),
            hx_ne b1 (Or.inr hb1B), hx_ne a3 (Or.inl ha3A), hx_ne b2 (Or.inr hb2B)]),
        Finset.card_insert_of_notMem (by simp [hAB a0 ha0A b0 hb0B, hAB a0 ha0A b1 hb1B,
            ha30.symm, hAB a0 ha0A b2 hb2B]),
        Finset.card_insert_of_notMem (by simp [hb01, (hAB a3 ha3A b0 hb0B).symm, hb20.symm]),
        Finset.card_insert_of_notMem (by simp [(hAB a3 ha3A b1 hb1B).symm, hb21.symm]),
        Finset.card_pair (hAB a3 ha3A b2 hb2B)]
    have hbdd : BddAbove {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} :=
      ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
    have h6le := le_csSup hbdd ⟨S6, hcard6, hS6⟩
    omega

theorem ext_deg_ge_five_of_p4 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {a1 b0 b1 : V} (ha1A : a1 ∈ A) (hb0B : b0 ∈ B) (hb1B : b1 ∈ B) (hb01 : b0 ≠ b1)
    (hna1b0 : ¬ G.Adj a1 b0) (hna1b1 : ¬ G.Adj a1 b1)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    5 ≤ (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card :=
  ext_deg_ge_five_of_p3 G hconn hf hdisj hA hB hindA hindB ha1A hb0B hb1B hb01 hna1b0 hna1b1 hxA hxB

theorem mk_eight_path {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h05 : v0 ≠ v5) (h06 : v0 ≠ v6) (h07 : v0 ≠ v7)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h17 : v1 ≠ v7)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6) (h27 : v2 ≠ v7)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h37 : v3 ≠ v7)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h47 : v4 ≠ v7)
    (h56 : v5 ≠ v6) (h57 : v5 ≠ v7) (h67 : v6 ≠ v7) :
    ∃ w : G.Walk v0 v7, w.IsPath ∧
      w.support.toFinset = ({v0, v1, v2, v3, v4, v5, v6, v7} : Finset V) := by
  let w : G.Walk v0 v7 :=
    SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23
      (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56
        (SimpleGraph.Walk.cons e67 SimpleGraph.Walk.nil))))))
  refine ⟨w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h01, h02, h03, h04, h05, h06, h07⟩,
      ⟨h12, h13, h14, h15, h16, h17⟩,
      ⟨h23, h24, h25, h26, h27⟩,
      ⟨h34, h35, h36, h37⟩,
      ⟨h45, h46, h47⟩,
      ⟨h56, h57⟩,
      h67⟩
  · simp [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

theorem q3_hamiltonian_path_matched {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (k01 : b0 ≠ b1) (k02 : b0 ≠ b2) (k03 : b0 ≠ b3)
    (k12 : b1 ≠ b2) (k13 : b1 ≠ b3) (k23 : b2 ≠ b3)
    (hab : ∀ i ∈ ({a0, a1, a2, a3} : Finset V), ∀ j ∈ ({b0, b1, b2, b3} : Finset V), i ≠ j)
    (e01 : G.Adj a0 b1) (e21 : G.Adj a2 b1) (e23 : G.Adj a2 b3)
    (e13 : G.Adj a1 b3) (e12 : G.Adj a1 b2) (e32 : G.Adj a3 b2) (e30 : G.Adj a3 b0) :
    ∃ w : G.Walk a0 b0, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp
  obtain ⟨w, hw, hsupp⟩ := mk_eight_path G e01 e21.symm e23 e13.symm e12 e32.symm e30
    (d mA.1 mB.2.1) h02 (d mA.1 mB.2.2.2) h01 (d mA.1 mB.2.2.1) h03 (d mA.1 mB.1)
    (d mA.2.2.1 mB.2.1).symm k13 (d mA.2.1 mB.2.1).symm k12 (d mA.2.2.2 mB.2.1).symm k01.symm
    (d mA.2.2.1 mB.2.2.2) h12.symm (d mA.2.2.1 mB.2.2.1) h23 (d mA.2.2.1 mB.1)
    (d mA.2.1 mB.2.2.2).symm k23.symm (d mA.2.2.2 mB.2.2.2).symm k03.symm
    (d mA.2.1 mB.2.2.1) h13 (d mA.2.1 mB.1)
    (d mA.2.2.2 mB.2.2.1).symm k02.symm
    (d mA.2.2.2 mB.1)
  refine ⟨w, hw, ?_⟩
  rw [hsupp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]

theorem q3_hamiltonian_path_cross {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (k01 : b0 ≠ b1) (k02 : b0 ≠ b2) (k03 : b0 ≠ b3)
    (k12 : b1 ≠ b2) (k13 : b1 ≠ b3) (k23 : b2 ≠ b3)
    (hab : ∀ i ∈ ({a0, a1, a2, a3} : Finset V), ∀ j ∈ ({b0, b1, b2, b3} : Finset V), i ≠ j)
    (e02 : G.Adj a0 b2) (e32 : G.Adj a3 b2) (e30 : G.Adj a3 b0)
    (e10 : G.Adj a1 b0) (e13 : G.Adj a1 b3) (e23 : G.Adj a2 b3) (e21 : G.Adj a2 b1) :
    ∃ w : G.Walk a0 b1, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp
  obtain ⟨w, hw, hsupp⟩ := mk_eight_path G e02 e32.symm e30 e10.symm e13 e23.symm e21
    (d mA.1 mB.2.2.1) h03 (d mA.1 mB.1) h01 (d mA.1 mB.2.2.2) h02 (d mA.1 mB.2.1)
    (d mA.2.2.2 mB.2.2.1).symm k02.symm (d mA.2.1 mB.2.2.1).symm k23 (d mA.2.2.1 mB.2.2.1).symm k12.symm
    (d mA.2.2.2 mB.1) h13.symm (d mA.2.2.2 mB.2.2.2) h23.symm (d mA.2.2.2 mB.2.1)
    (d mA.2.1 mB.1).symm k03 (d mA.2.2.1 mB.1).symm k01
    (d mA.2.1 mB.2.2.2) h12 (d mA.2.1 mB.2.1)
    (d mA.2.2.1 mB.2.2.2).symm k13.symm
    (d mA.2.2.1 mB.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hsupp]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc]

theorem q3_absorb_ext_path [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 5)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 4) (hB : B.card = 4)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hmatchA : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b)
    (hmatchB : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj a b)
    (hmatchA_inj : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b ∈ B, ¬ G.Adj a1 b → ¬ G.Adj a2 b → a1 = a2)
    {s t u v : V} (w : G.Walk s t) (hw : w.IsPath) (hwAB : w.support.toFinset = A ∪ B)
    (q : G.Walk u v) (hq : q.IsPath) (hq_disj : Disjoint (A ∪ B) q.support.toFinset) :
    ∃ w' : G.Walk s t, w'.IsPath ∧ w'.support.toFinset = (A ∪ B) ∪ q.support.toFinset := by
  have hu_not : u ∉ A ∪ B := Finset.disjoint_right.mp hq_disj (List.mem_toFinset.mpr q.start_mem_support)
  have hv_not : v ∉ A ∪ B := Finset.disjoint_right.mp hq_disj (List.mem_toFinset.mpr q.end_mem_support)
  have huA : u ∉ A := fun h => hu_not (Finset.mem_union_left _ h)
  have huB : u ∉ B := fun h => hu_not (Finset.mem_union_right _ h)
  have hvA : v ∉ A := fun h => hv_not (Finset.mem_union_left _ h)
  have hvB : v ∉ B := fun h => hv_not (Finset.mem_union_right _ h)
  have hdu := ext_deg_ge_five_of_q3 G hconn hf hdisj hA hB hindA hindB hmatchA hmatchB hmatchA_inj huA huB
  have hdv := ext_deg_ge_five_of_q3 G hconn hf hdisj hA hB hindA hindB hmatchA hmatchB hmatchA_inj hvA hvB
  have hcard_union : ∀ z : V, ((A ∪ B).filter (G.Adj z)).card =
      (A.filter (G.Adj z)).card + (B.filter (G.Adj z)).card := by
    intro z
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj)]
  have hw8 : w.support.toFinset.card = 8 := by
    rw [hwAB, Finset.card_union_of_disjoint hdisj, hA, hB]
  have hdeg10 : 10 ≤ (w.support.toFinset.filter (G.Adj u)).card +
      (w.support.toFinset.filter (G.Adj v)).card := by
    rw [hwAB, hcard_union u, hcard_union v]
    omega
  obtain ⟨w', hw', hs'⟩ := pigeonhole_insert_into_eight_path G w hw hw8 q hq
    (hwAB ▸ hq_disj) hdeg10
  exact ⟨w', hw', hwAB ▸ hs'⟩

end ForestCoverBipartiteF5
