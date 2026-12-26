-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K43

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem isAcyclic_insert_leaf {T : Finset V} {x : V}
    (hT : (G.induce (T : Set V)).IsAcyclic)
    (hdeg : ∀ u ∈ T, ∀ v ∈ T, G.Adj x u → G.Adj x v → u = v) :
    (G.induce ((insert x T : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  by_cases hmem : (⟨x, Finset.mem_insert_self x T⟩ : (insert x T : Finset V)) ∈ c.support
  ·
    let x' : (insert x T : Finset V) := ⟨x, Finset.mem_insert_self x T⟩
    let c' : (G.induce ((insert x T : Finset V) : Set V)).Walk x' x' := c.rotate x' hmem
    have hc' : c'.IsCycle := hc.rotate hmem
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    let u1 := c'.getVert 1
    let u2 := c'.getVert (c'.length - 1)
    have hadj1 : G.Adj x u1.1 := by
      have h := c'.adj_getVert_succ (by omega : 0 < c'.length)
      rw [SimpleGraph.Walk.getVert_zero] at h
      exact h
    have hadj2 : G.Adj u2.1 x := by
      have h := c'.adj_getVert_succ (by omega : c'.length - 1 < c'.length)
      have heq : c'.length - 1 + 1 = c'.length := by omega
      rw [heq, SimpleGraph.Walk.getVert_length] at h
      exact h
    have hu1_ne : u1.1 ≠ x := fun h => G.loopless.irrefl _ (h ▸ hadj1)
    have hu2_ne : u2.1 ≠ x := fun h => G.loopless.irrefl _ (h ▸ hadj2)
    have hu1T : u1.1 ∈ T := (Finset.mem_insert.mp u1.2).resolve_left hu1_ne
    have hu2T : u2.1 ∈ T := (Finset.mem_insert.mp u2.2).resolve_left hu2_ne
    have heq : u1.1 = u2.1 := hdeg u1.1 hu1T u2.1 hu2T hadj1 hadj2.symm
    have heq' : u1 = u2 := Subtype.ext heq
    have htail_nodup : c'.support.tail.Nodup := hc'.support_nodup
    have hlen_s : c'.support.length = c'.length + 1 := SimpleGraph.Walk.length_support c'
    have htail_len : c'.support.tail.length = c'.length := by rw [List.length_tail, hlen_s]; omega
    have hget1 : c'.support.tail[0]'(by omega) = u1 := by
      rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
    have hget2 : c'.support.tail[c'.length - 2]'(by omega) = u2 := by
      rw [List.getElem_tail]
      have : c'.length - 2 + 1 = c'.length - 1 := by omega
      simp only [this]
      exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
    have hfin_eq : (⟨0, by omega⟩ : Fin c'.support.tail.length) = ⟨c'.length - 2, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp htail_nodup) (by
        change c'.support.tail[0]'(by omega) = c'.support.tail[c'.length - 2]'(by omega)
        exact hget1.trans (heq'.trans hget2.symm))
    have hidx_eq : (0 : ℕ) = c'.length - 2 := congrArg Fin.val hfin_eq
    omega
  ·
    have hsub : ∀ z ∈ c.support, z.1 ∈ T := fun z hz =>
      (Finset.mem_insert.mp z.2).resolve_left (fun h => hmem (by
        have : z = ⟨x, Finset.mem_insert_self x T⟩ := Subtype.ext h
        exact this ▸ hz))
    have hmap : ∀ {a b : (insert x T : Finset V)}
        (w : (G.induce ((insert x T : Finset V) : Set V)).Walk a b)
        (ha : a.1 ∈ T) (hb : b.1 ∈ T),
        (∀ z ∈ w.support, z.1 ∈ T) →
        ∃ w' : (G.induce (T : Set V)).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
          w'.support.map Subtype.val = w.support.map Subtype.val ∧
          w'.edges.map (Sym2.map Subtype.val) = w.edges.map (Sym2.map Subtype.val) := by
      intro a b w ha hb hw
      induction w with
      | nil =>
        exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons p q r hadj rest ih =>
        have hq : q.1 ∈ T := hw q (by simp)
        have hrest : ∀ z ∈ rest.support, z.1 ∈ T := fun z hz => hw z (by simp [hz])
        obtain ⟨w', hsup', hedg'⟩ := ih hq hb hrest
        let pT : (T : Set V) := ⟨p.1, ha⟩
        let qT : (T : Set V) := ⟨q.1, hq⟩
        have hadjT : (G.induce (T : Set V)).Adj pT qT := hadj
        exact ⟨SimpleGraph.Walk.cons hadjT w',
          by simp [SimpleGraph.Walk.support_cons, hsup', pT],
          by simp [SimpleGraph.Walk.edges_cons, hedg', pT, qT]⟩
    have hvT : v.1 ∈ T := hsub v (SimpleGraph.Walk.start_mem_support c)
    obtain ⟨c', hsup', hedg'⟩ := hmap c hvT hvT hsub
    apply hT c'
    have hsup_tail_eq : c'.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
      cases hc's : c'.support with
      | nil => exact absurd hc's (SimpleGraph.Walk.support_ne_nil c')
      | cons a tl =>
        cases hcs : c.support with
        | nil => exact absurd hcs (SimpleGraph.Walk.support_ne_nil c)
        | cons a0 tl0 =>
          rw [hc's, hcs] at hsup'
          simp only [List.map_cons, List.cons.injEq] at hsup'
          exact hsup'.2
    have hedg_nodup : c'.edges.Nodup := by
      refine List.Nodup.of_map (Sym2.map Subtype.val) ?_
      rw [hedg']
      exact hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
    have hne_nil : c' ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have hlen0 : c'.edges.length = 0 := by rw [hnil]; rfl
      have hlen : c.edges.length = 0 := by
        have := congrArg List.length hedg'
        simp only [List.length_map, hlen0] at this
        exact this.symm
      have : 3 ≤ c.length := hc.three_le_length
      have hce : c.edges.length = c.length := SimpleGraph.Walk.length_edges c
      omega
    have hsup_nodup : c'.support.tail.Nodup := by
      refine List.Nodup.of_map Subtype.val ?_
      rw [hsup_tail_eq]
      exact hc.support_nodup.map Subtype.val_injective
    exact ⟨⟨⟨hedg_nodup⟩, hne_nil⟩, hsup_nodup⟩

theorem k43_minus_c4_six_forest {a0 a1 a2 b0 b1 b2 : V}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2)
    (k01 : b0 ≠ b1) (k02 : b0 ≠ b2) (k12 : b1 ≠ b2)
    (hab : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y)
    (hindA : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ y ∈ ({a0, a1, a2} : Finset V), ¬ G.Adj x y)
    (hindB : ∀ x ∈ ({b0, b1, b2} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), ¬ G.Adj x y)
    (hmiss : ∀ x ∈ ({a0, a1} : Finset V), ∀ y ∈ ({b0, b1} : Finset V), ¬ G.Adj x y) :
    (G.induce (({a0, a1, a2, b0, b1, b2} : Finset V) : Set V)).IsAcyclic ∧
    ({a0, a1, a2, b0, b1, b2} : Finset V).card = 6 := by
  have hcard : ({a0, a1, a2, b0, b1, b2} : Finset V).card = 6 := by
    have d := fun {x y} (hx : x ∈ ({a0, a1, a2} : Finset V))
        (hy : y ∈ ({b0, b1, b2} : Finset V)) => hab x hx y hy
    have mA : a0 ∈ ({a0, a1, a2} : Finset V) ∧ a1 ∈ ({a0, a1, a2} : Finset V) ∧
        a2 ∈ ({a0, a1, a2} : Finset V) := by simp
    have mB : b0 ∈ ({b0, b1, b2} : Finset V) ∧ b1 ∈ ({b0, b1, b2} : Finset V) ∧
        b2 ∈ ({b0, b1, b2} : Finset V) := by simp
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [h01, h02, h12, k01, k02, k12,
      d mA.1 mB.1, d mA.1 mB.2.1, d mA.1 mB.2.2,
      d mA.2.1 mB.1, d mA.2.1 mB.2.1, d mA.2.1 mB.2.2,
      d mA.2.2 mB.1, d mA.2.2 mB.2.1, d mA.2.2 mB.2.2]
  have h1 : (G.induce (({b2} : Finset V) : Set V)).IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hadj : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega : 0 < c.length)
    have h0 : (c.getVert 0).1 = b2 := Finset.mem_singleton.mp (c.getVert 0).2
    have h1' : (c.getVert 1).1 = b2 := Finset.mem_singleton.mp (c.getVert 1).2
    rw [h0, h1'] at hadj
    exact G.loopless.irrefl b2 hadj
  have h2 : (G.induce (({a2, b2} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_leaf G h1 (fun u hu v hv _ _ => by
      simp only [Finset.mem_singleton] at hu hv; exact hu.trans hv.symm)
  have h3 : (G.induce (({b1, a2, b2} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_leaf G h2 (fun u hu v hv hbu hbv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have noB : ¬ G.Adj b1 b2 := hindB b1 (by simp) b2 (by simp)
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        first | rfl | exact absurd hbu noB | exact absurd hbv noB)
  have h4 : (G.induce (({b0, b1, a2, b2} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_leaf G h3 (fun u hu v hv hbu hbv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have no1 : ¬ G.Adj b0 b1 := hindB b0 (by simp) b1 (by simp)
      have no2 : ¬ G.Adj b0 b2 := hindB b0 (by simp) b2 (by simp)
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | rfl | exact absurd hbu no1 | exact absurd hbu no2
              | exact absurd hbv no1 | exact absurd hbv no2)
  have h5 : (G.induce (({a1, b0, b1, a2, b2} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_leaf G h4 (fun u hu v hv hau hav => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have no0 : ¬ G.Adj a1 b0 := hmiss a1 (by simp) b0 (by simp)
      have no1 : ¬ G.Adj a1 b1 := hmiss a1 (by simp) b1 (by simp)
      have noA : ¬ G.Adj a1 a2 := hindA a1 (by simp) a2 (by simp)
      rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hau no0 | exact absurd hau no1 | exact absurd hau noA
              | exact absurd hav no0 | exact absurd hav no1 | exact absurd hav noA)
  have h6 : (G.induce (({a0, a1, b0, b1, a2, b2} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_leaf G h5 (fun u hu v hv hau hav => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      have no0 : ¬ G.Adj a0 b0 := hmiss a0 (by simp) b0 (by simp)
      have no1 : ¬ G.Adj a0 b1 := hmiss a0 (by simp) b1 (by simp)
      have noA1 : ¬ G.Adj a0 a1 := hindA a0 (by simp) a1 (by simp)
      have noA2 : ¬ G.Adj a0 a2 := hindA a0 (by simp) a2 (by simp)
      rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hau no0 | exact absurd hau no1 | exact absurd hau noA1 | exact absurd hau noA2
              | exact absurd hav no0 | exact absurd hav no1 | exact absurd hav noA1 | exact absurd hav noA2)
  have hset : ({a0, a1, b0, b1, a2, b2} : Finset V) = {a0, a1, a2, b0, b1, b2} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hset] at h6
  exact ⟨h6, hcard⟩

theorem mk_seven_path {v0 v1 v2 v3 v4 v5 v6 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5) (h06 : v0 ≠ v6)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5) (h16 : v1 ≠ v6)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6)
    (h45 : v4 ≠ v5) (h46 : v4 ≠ v6) (h56 : v5 ≠ v6) :
    ∃ w : G.Walk v0 v6, w.IsPath ∧
      w.support.toFinset = ({v0, v1, v2, v3, v4, v5, v6} : Finset V) := by
  let w : G.Walk v0 v6 :=
    SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23
      (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 (SimpleGraph.Walk.cons e56
        SimpleGraph.Walk.nil)))))
  refine ⟨w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h01, h02, h03, h04, h05, h06⟩,
      ⟨h12, h13, h14, h15, h16⟩,
      ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩,
      ⟨h45, h46⟩,
      h56⟩
  · simp [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

def Distinct43 (a0 a1 a2 a3 b0 b1 b2 : V) : Prop :=
  a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
  b0 ≠ b1 ∧ b0 ≠ b2 ∧ b1 ≠ b2 ∧
  (∀ x ∈ ({a0, a1, a2, a3} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y)

theorem k43_3p2_ham_path {a0 a1 a2 a3 b0 b1 b2 : V}
    (hd : Distinct43 a0 a1 a2 a3 b0 b1 b2)
    (e01 : G.Adj a0 b1) (e21 : G.Adj a2 b1) (e20 : G.Adj a2 b0)
    (e10 : G.Adj a1 b0) (e12 : G.Adj a1 b2) (e32 : G.Adj a3 b2) :
    ∃ w : G.Walk a0 a3, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k12, hab⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2} : Finset V) ∧ b1 ∈ ({b0, b1, b2} : Finset V) ∧
      b2 ∈ ({b0, b1, b2} : Finset V) := by simp
  obtain ⟨w, hw, hs⟩ := mk_seven_path G e01 e21.symm e20 e10.symm e12 e32.symm
    (d mA.1 mB.2.1) h02 (d mA.1 mB.1) h01 (d mA.1 mB.2.2) h03
    (d mA.2.2.1 mB.2.1).symm k01.symm (d mA.2.1 mB.2.1).symm k12 (d mA.2.2.2 mB.2.1).symm
    (d mA.2.2.1 mB.1) h12.symm (d mA.2.2.1 mB.2.2) h23
    (d mA.2.1 mB.1).symm k02 (d mA.2.2.2 mB.1).symm
    (d mA.2.1 mB.2.2) h13
    (d mA.2.2.2 mB.2.2).symm
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem k43_p4_ham_path {a0 a1 a2 a3 b0 b1 b2 : V}
    (hd : Distinct43 a0 a1 a2 a3 b0 b1 b2)
    (e02 : G.Adj a0 b2) (e12 : G.Adj a1 b2) (e10 : G.Adj a1 b0)
    (e20 : G.Adj a2 b0) (e21 : G.Adj a2 b1) (e31 : G.Adj a3 b1) :
    ∃ w : G.Walk a0 a3, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k12, hab⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2} : Finset V) ∧ b1 ∈ ({b0, b1, b2} : Finset V) ∧
      b2 ∈ ({b0, b1, b2} : Finset V) := by simp
  obtain ⟨w, hw, hs⟩ := mk_seven_path G e02 e12.symm e10 e20.symm e21 e31.symm
    (d mA.1 mB.2.2) h01 (d mA.1 mB.1) h02 (d mA.1 mB.2.1) h03
    (d mA.2.1 mB.2.2).symm k02.symm (d mA.2.2.1 mB.2.2).symm k12.symm (d mA.2.2.2 mB.2.2).symm
    (d mA.2.1 mB.1) h12 (d mA.2.1 mB.2.1) h13
    (d mA.2.2.1 mB.1).symm k01 (d mA.2.2.2 mB.1).symm
    (d mA.2.2.1 mB.2.1) h23
    (d mA.2.2.2 mB.2.1).symm
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem k43_p3b_ham_path {a0 a1 a2 a3 b0 b1 b2 : V}
    (hd : Distinct43 a0 a1 a2 a3 b0 b1 b2)
    (e01 : G.Adj a0 b1) (e11 : G.Adj a1 b1) (e12 : G.Adj a1 b2)
    (e22 : G.Adj a2 b2) (e20 : G.Adj a2 b0) (e30 : G.Adj a3 b0) :
    ∃ w : G.Walk a0 a3, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k12, hab⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2} : Finset V) ∧ b1 ∈ ({b0, b1, b2} : Finset V) ∧
      b2 ∈ ({b0, b1, b2} : Finset V) := by simp
  obtain ⟨w, hw, hs⟩ := mk_seven_path G e01 e11.symm e12 e22.symm e20 e30.symm
    (d mA.1 mB.2.1) h01 (d mA.1 mB.2.2) h02 (d mA.1 mB.1) h03
    (d mA.2.1 mB.2.1).symm k12 (d mA.2.2.1 mB.2.1).symm k01.symm (d mA.2.2.2 mB.2.1).symm
    (d mA.2.1 mB.2.2) h12 (d mA.2.1 mB.1) h13
    (d mA.2.2.1 mB.2.2).symm k02.symm (d mA.2.2.2 mB.2.2).symm
    (d mA.2.2.1 mB.1) h23
    (d mA.2.2.2 mB.1).symm
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem mk_six_path {v0 v1 v2 v3 v4 v5 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5) :
    ∃ w : G.Walk v0 v5, w.IsPath ∧
      w.support.toFinset = ({v0, v1, v2, v3, v4, v5} : Finset V) := by
  let w : G.Walk v0 v5 :=
    SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23
      (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil))))
  refine ⟨w, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨h01, h02, h03, h04, h05⟩,
      ⟨h12, h13, h14, h15⟩,
      ⟨h23, h24, h25⟩,
      ⟨h34, h35⟩,
      h45⟩
  · simp [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]

theorem k43_k13a_six_path {a0 a1 a2 a3 b0 b1 b2 : V}
    (hd : Distinct43 a0 a1 a2 a3 b0 b1 b2)
    (e10 : G.Adj a1 b0) (e20 : G.Adj a2 b0) (e21 : G.Adj a2 b1)
    (e31 : G.Adj a3 b1) (e32 : G.Adj a3 b2) :
    ∃ w : G.Walk a1 b2, w.IsPath ∧
      w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) ∧
      insert a0 w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k12, hab⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2} : Finset V) ∧ b1 ∈ ({b0, b1, b2} : Finset V) ∧
      b2 ∈ ({b0, b1, b2} : Finset V) := by simp
  obtain ⟨w, hw, hs⟩ := mk_six_path G e10 e20.symm e21 e31.symm e32
    (d mA.2.1 mB.1) h12 (d mA.2.1 mB.2.1) h13 (d mA.2.1 mB.2.2)
    (d mA.2.2.1 mB.1).symm k01 (d mA.2.2.2 mB.1).symm k02
    (d mA.2.2.1 mB.2.1) h23 (d mA.2.2.1 mB.2.2)
    (d mA.2.2.2 mB.2.1).symm k12
    (d mA.2.2.2 mB.2.2)
  refine ⟨w, hw, ?_, ?_⟩
  · rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem isAcyclic_indep {T : Finset V}
    (hind : ∀ u ∈ T, ∀ v ∈ T, ¬ G.Adj u v) :
    (G.induce (T : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hadj : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
  exact hind _ (c.getVert 0).2 _ (c.getVert 1).2 hadj

theorem k43_minus_k13b_six_forest {a0 a1 a2 a3 b0 b1 : V}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3)
    (hb0 : b0 ∉ ({a0, a1, a2, a3} : Finset V))
    (hb1 : b1 ∉ ({a0, a1, a2, a3} : Finset V))
    (hb01 : b0 ≠ b1)
    (hA_ind : ∀ u ∈ ({a0, a1, a2, a3} : Finset V),
      ∀ v ∈ ({a0, a1, a2, a3} : Finset V), ¬ G.Adj u v)
    (hno_b01 : ¬ G.Adj b0 b1)
    (hdeg_b0 : ∀ u ∈ ({a0, a1, a2, a3} : Finset V),
      ∀ v ∈ ({a0, a1, a2, a3} : Finset V), G.Adj b0 u → G.Adj b0 v → u = v) :
    ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧
      F = ({a0, a1, a2, a3, b0, b1} : Finset V) := by
  let A : Finset V := {a0, a1, a2, a3}
  let T1 : Finset V := insert b1 A
  have hT1_acyc : (G.induce (T1 : Set V)).IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length

    by_cases hmem : (⟨b1, Finset.mem_insert_self b1 A⟩ : (T1 : Set V)) ∈ c.support
    · let x' : (T1 : Set V) := ⟨b1, Finset.mem_insert_self b1 A⟩
      let c' : (G.induce (T1 : Set V)).Walk x' x' := c.rotate x' hmem
      have hc' : c'.IsCycle := hc.rotate hmem
      have hlen' : 3 ≤ c'.length := hc'.three_le_length
      have hadj12 : G.Adj (c'.getVert 1).1 (c'.getVert 2).1 :=
        c'.adj_getVert_succ (by omega)
      have htail_nodup : c'.support.tail.Nodup := hc'.support_nodup
      have hlen_s : c'.support.length = c'.length + 1 := SimpleGraph.Walk.length_support c'
      have htail_len : c'.support.tail.length = c'.length := by rw [List.length_tail, hlen_s]; omega
      have hnot_b1 : ∀ k (hk1 : 1 ≤ k) (hk2 : k < c'.length), (c'.getVert k).1 ≠ b1 := by
        intro k hk1 hk2 heq
        have hgetk : c'.support.tail[k - 1]'(by omega) = c'.getVert k := by
          rw [List.getElem_tail]
          have : k - 1 + 1 = k := by omega
          simp only [this]
          exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
        have hgetL : c'.support.tail[c'.length - 1]'(by omega) = x' := by
          rw [List.getElem_tail]
          have : c'.length - 1 + 1 = c'.length := by omega
          simp only [this]
          rw [← SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega),
            SimpleGraph.Walk.getVert_length]
        have hfin_eq : (⟨k - 1, by omega⟩ : Fin c'.support.tail.length) =
            ⟨c'.length - 1, by omega⟩ :=
          (List.nodup_iff_injective_getElem.mp htail_nodup) (by
            change c'.support.tail[k - 1]'(by omega) = c'.support.tail[c'.length - 1]'(by omega)
            rw [hgetk, hgetL]; exact Subtype.ext heq)
        have hidx : k - 1 = c'.length - 1 := congrArg Fin.val hfin_eq
        omega
      have h1A : (c'.getVert 1).1 ∈ A :=
        (Finset.mem_insert.mp (c'.getVert 1).2).resolve_left (hnot_b1 1 (by omega) (by omega))
      have h2A : (c'.getVert 2).1 ∈ A :=
        (Finset.mem_insert.mp (c'.getVert 2).2).resolve_left (hnot_b1 2 (by omega) (by omega))
      exact hA_ind _ h1A _ h2A hadj12
    · have hadj : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
      have h0A : (c.getVert 0).1 ∈ A :=
        (Finset.mem_insert.mp (c.getVert 0).2).resolve_left (fun h => hmem (by
          have : c.getVert 0 = ⟨b1, Finset.mem_insert_self b1 A⟩ := Subtype.ext h
          exact this ▸ SimpleGraph.Walk.getVert_mem_support c 0))
      have h1A : (c.getVert 1).1 ∈ A :=
        (Finset.mem_insert.mp (c.getVert 1).2).resolve_left (fun h => hmem (by
          have : c.getVert 1 = ⟨b1, Finset.mem_insert_self b1 A⟩ := Subtype.ext h
          exact this ▸ SimpleGraph.Walk.getVert_mem_support c 1))
      exact hA_ind _ h0A _ h1A hadj
  have hdeg_T1 : ∀ u ∈ T1, ∀ v ∈ T1, G.Adj b0 u → G.Adj b0 v → u = v := by
    intro u hu v hv hbu hbv
    have huA : u ∈ A := (Finset.mem_insert.mp hu).resolve_left (fun h => hno_b01 (h ▸ hbu))
    have hvA : v ∈ A := (Finset.mem_insert.mp hv).resolve_left (fun h => hno_b01 (h ▸ hbv))
    exact hdeg_b0 u huA v hvA hbu hbv
  let F : Finset V := insert b0 T1
  have hF_acyc : (G.induce (F : Set V)).IsAcyclic := isAcyclic_insert_leaf G hT1_acyc hdeg_T1
  have hF_eq : F = ({a0, a1, a2, a3, b0, b1} : Finset V) := by
    ext z; simp only [F, T1, A, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcardA : A.card = 4 := by
    have h0 : a0 ∉ ({a1, a2, a3} : Finset V) := by simp [h01, h02, h03]
    have h1 : a1 ∉ ({a2, a3} : Finset V) := by simp [h12, h13]
    have h2 : a2 ∉ ({a3} : Finset V) := by simp [h23]
    change ({a0, a1, a2, a3} : Finset V).card = 4
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hcardT1 : T1.card = 5 := by
    rw [Finset.card_insert_of_notMem hb1, hcardA]
  have hb0_T1 : b0 ∉ T1 := by
    simp only [T1, Finset.mem_insert, not_or]; exact ⟨hb01, hb0⟩
  have hcardF : F.card = 6 := by
    rw [Finset.card_insert_of_notMem hb0_T1, hcardT1]
  exact ⟨F, hcardF, hF_acyc, hF_eq⟩

theorem k43_three_matching_six_forest {a0 a1 a2 b0 b1 b2 : V}
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha12 : a1 ≠ a2)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2)
    (hab : ∀ x ∈ ({a0, a1, a2} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y)
    (hA_ind : ∀ u ∈ ({a0, a1, a2} : Finset V),
      ∀ v ∈ ({a0, a1, a2} : Finset V), ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ ({b0, b1, b2} : Finset V),
      ∀ v ∈ ({b0, b1, b2} : Finset V), ¬ G.Adj u v)
    (h01 : ¬ G.Adj b0 a1) (h02 : ¬ G.Adj b0 a2)
    (h10 : ¬ G.Adj b1 a0) (h12 : ¬ G.Adj b1 a2)
    (h20 : ¬ G.Adj b2 a0) (h21 : ¬ G.Adj b2 a1) :
    ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧
      F = ({a0, a1, a2, b0, b1, b2} : Finset V) := by
  let T0 : Finset V := {a0, a1, a2}
  let T1 : Finset V := insert b0 T0
  let T2 : Finset V := insert b1 T1
  let T3 : Finset V := insert b2 T2
  have h0 : (G.induce (T0 : Set V)).IsAcyclic := isAcyclic_indep G hA_ind
  have h1 : (G.induce (T1 : Set V)).IsAcyclic := isAcyclic_insert_leaf G h0 (by
    intro u hu v hv hbu hbv
    have : ∀ x ∈ T0, G.Adj b0 x → x = a0 := by
      intro x hx hbx
      simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact absurd hbx h01
      · exact absurd hbx h02
    exact (this u hu hbu).trans (this v hv hbv).symm)
  have h2 : (G.induce (T2 : Set V)).IsAcyclic := isAcyclic_insert_leaf G h1 (by
    intro u hu v hv hbu hbv
    have : ∀ x ∈ T1, G.Adj b1 x → x = a1 := by
      intro x hx hbx
      simp only [T1, T0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact absurd hbx (hB_ind _ (by simp) _ (by simp))
      · exact absurd hbx h10
      · rfl
      · exact absurd hbx h12
    exact (this u hu hbu).trans (this v hv hbv).symm)
  have h3 : (G.induce (T3 : Set V)).IsAcyclic := isAcyclic_insert_leaf G h2 (by
    intro u hu v hv hbu hbv
    have : ∀ x ∈ T2, G.Adj b2 x → x = a2 := by
      intro x hx hbx
      simp only [T2, T1, T0, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact absurd hbx (hB_ind _ (by simp) _ (by simp))
      · exact absurd hbx (hB_ind _ (by simp) _ (by simp))
      · exact absurd hbx h20
      · exact absurd hbx h21
      · rfl
    exact (this u hu hbu).trans (this v hv hbv).symm)
  have hT3_eq : T3 = ({a0, a1, a2, b0, b1, b2} : Finset V) := by
    ext z; simp only [T3, T2, T1, T0, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hcard0 : T0.card = 3 := by
    have h0 : a0 ∉ ({a1, a2} : Finset V) := by simp [ha01, ha02]
    have h1 : a1 ∉ ({a2} : Finset V) := by simp [ha12]
    change ({a0, a1, a2} : Finset V).card = 3
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]
  have hmem0 : b0 ∉ T0 := fun h => (hab b0 h b0 (by simp)) rfl
  have hmem1 : b1 ∉ T1 := by
    simp only [T1, Finset.mem_insert, not_or]
    exact ⟨hb01.symm, fun h => (hab b1 h b1 (by simp)) rfl⟩
  have hmem2 : b2 ∉ T2 := by
    simp only [T2, T1, Finset.mem_insert, not_or]
    exact ⟨hb12.symm, hb02.symm, fun h => (hab b2 h b2 (by simp)) rfl⟩
  have hcard3 : T3.card = 6 := by
    rw [Finset.card_insert_of_notMem hmem2, Finset.card_insert_of_notMem hmem1,
      Finset.card_insert_of_notMem hmem0, hcard0]
  exact ⟨T3, hcard3, h3, hT3_eq⟩

private theorem finset6_eq_of_perm3 {x y z a1 a2 a3 p q r b0 b1 b2 : V}
    (hA : ({x, y, z} : Finset V) = ({a1, a2, a3} : Finset V))
    (hB : ({p, q, r} : Finset V) = ({b0, b1, b2} : Finset V)) :
    ({x, y, z, p, q, r} : Finset V) = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
  have h1 : ({x, y, z, p, q, r} : Finset V) = ({x, y, z} : Finset V) ∪ ({p, q, r} : Finset V) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  have h2 : ({a1, a2, a3, b0, b1, b2} : Finset V) = ({a1, a2, a3} : Finset V) ∪ ({b0, b1, b2} : Finset V) := by
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]; tauto
  rw [h1, h2, hA, hB]

private theorem k33_subA {a1 a2 a3 b0 b1 b2 p q r : V}
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBset : ({p, q, r} : Finset V) = ({b0, b1, b2} : Finset V))
    (hab : ∀ x ∈ ({a1, a2, a3} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y)
    (hr1 : G.Adj r a1) (hr2 : G.Adj r a2) (hr3 : G.Adj r a3)
    (hpdeg : ∃ u ∈ ({a1, a2, a3} : Finset V), ∃ v ∈ ({a1, a2, a3} : Finset V),
      u ≠ v ∧ G.Adj p u ∧ G.Adj p v)
    (hqdeg : ∃ u ∈ ({a1, a2, a3} : Finset V), ∃ v ∈ ({a1, a2, a3} : Finset V),
      u ≠ v ∧ G.Adj q u ∧ G.Adj q v) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧
      w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
  have hd_ab : ∀ {x y}, x ∈ ({a1, a2, a3} : Finset V) → y ∈ ({b0, b1, b2} : Finset V) → x ≠ y :=
    fun hx hy => hab _ hx _ hy
  have hpB : p ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
  have hqB : q ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
  have hrB : r ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
  have mkA : ∀ {x y z : V},
      x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset V) = ({a1, a2, a3} : Finset V) →
      G.Adj p y → G.Adj p x → G.Adj q x → G.Adj q z →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧
        w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
    intro x y z hxy hxz hyz hAset hpy hpx hqx hqz
    have hxA : x ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hyA : y ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hzA : z ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hr_z : G.Adj z r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      rcases hzA with rfl | rfl | rfl <;> [exact hr1.symm; exact hr2.symm; exact hr3.symm]
    obtain ⟨w, hw, hs⟩ := mk_six_path G hpy.symm hpx hqx.symm hqz hr_z
      (hd_ab hyA hpB) hxy.symm (hd_ab hyA hqB) hyz (hd_ab hyA hrB)
      (hd_ab hxA hpB).symm hpq (hd_ab hzA hpB).symm hpr
      (hd_ab hxA hqB) hxz (hd_ab hxA hrB)
      (hd_ab hzA hqB).symm hqr
      (hd_ab hzA hrB)
    refine ⟨y, r, w, hw, ?_⟩
    rw [hs, ← finset6_eq_of_perm3 hAset hBset]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have mkA_same : ∀ {x y z : V},
      x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset V) = ({a1, a2, a3} : Finset V) →
      G.Adj p y → G.Adj p x → G.Adj q x →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧
        w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
    intro x y z hxy hxz hyz hAset hpy hpx hqx
    have hxA : x ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hyA : y ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hzA : z ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hr_z : G.Adj z r := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
      rcases hzA with rfl | rfl | rfl <;> [exact hr1.symm; exact hr2.symm; exact hr3.symm]
    have hr_y : G.Adj r y := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
      rcases hyA with rfl | rfl | rfl <;> [exact hr1; exact hr2; exact hr3]
    obtain ⟨w, hw, hs⟩ := mk_six_path G hr_z hr_y hpy.symm hpx hqx.symm
      (hd_ab hzA hrB) hyz.symm (hd_ab hzA hpB) hxz.symm (hd_ab hzA hqB)
      (hd_ab hyA hrB).symm hpr.symm (hd_ab hxA hrB).symm hqr.symm
      (hd_ab hyA hpB) hxy.symm (hd_ab hyA hqB)
      (hd_ab hxA hpB).symm hpq
      (hd_ab hxA hqB)
    refine ⟨z, q, w, hw, ?_⟩
    rw [hs, ← finset6_eq_of_perm3 hAset hBset]
    ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have pair_of : ∀ {b : V},
      (∃ u ∈ ({a1, a2, a3} : Finset V), ∃ v ∈ ({a1, a2, a3} : Finset V),
        u ≠ v ∧ G.Adj b u ∧ G.Adj b v) →
      (G.Adj b a1 ∧ G.Adj b a2) ∨ (G.Adj b a1 ∧ G.Adj b a3) ∨ (G.Adj b a2 ∧ G.Adj b a3) := by
    rintro b ⟨u, hu, v, hv, huv, hbu, hbv⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first
      | exact absurd rfl huv
      | exact Or.inl ⟨hbu, hbv⟩
      | exact Or.inl ⟨hbv, hbu⟩
      | exact Or.inr (Or.inl ⟨hbu, hbv⟩)
      | exact Or.inr (Or.inl ⟨hbv, hbu⟩)
      | exact Or.inr (Or.inr ⟨hbu, hbv⟩)
      | exact Or.inr (Or.inr ⟨hbv, hbu⟩)
  have p12 : ({a1, a2, a3} : Finset V) = ({a1, a2, a3} : Finset V) := rfl
  have p21 : ({a2, a1, a3} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm]
  have p13 : ({a1, a3, a2} : Finset V) = ({a1, a2, a3} : Finset V) :=
    congrArg (insert a1) (Finset.pair_comm a3 a2)
  have p31 : ({a3, a1, a2} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm a3 a1, p13]
  have p23 : ({a2, a3, a1} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [show ({a2, a3, a1} : Finset V) = insert a2 ({a1, a3} : Finset V) from
      congrArg (insert a2) (Finset.pair_comm a3 a1), Finset.insert_comm a2 a1]
  have p32 : ({a3, a2, a1} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm a3 a2, p23]
  rcases pair_of hpdeg with ⟨hp1, hp2⟩ | ⟨hp1, hp3⟩ | ⟨hp2, hp3⟩ <;>
  rcases pair_of hqdeg with ⟨hq1, hq2⟩ | ⟨hq1, hq3⟩ | ⟨hq2, hq3⟩
  · exact mkA_same ha12 ha13 ha23 p12 hp2 hp1 hq1
  · exact mkA ha12 ha13 ha23 p12 hp2 hp1 hq1 hq3
  · exact mkA ha12.symm ha23 ha13 p21 hp1 hp2 hq2 hq3
  · exact mkA ha13 ha12 ha23.symm p13 hp3 hp1 hq1 hq2
  · exact mkA_same ha13 ha12 ha23.symm p13 hp3 hp1 hq1
  · exact mkA ha13.symm ha23.symm ha12 p31 hp1 hp3 hq3 hq2
  · exact mkA ha23 ha12.symm ha13.symm p23 hp3 hp2 hq2 hq1
  · exact mkA ha23.symm ha13.symm ha12.symm p32 hp2 hp3 hq3 hq1
  · exact mkA_same ha23 ha12.symm ha13.symm p23 hp3 hp2 hq2

private theorem k33_ham_path_of_deg_ge_two {a1 a2 a3 b0 b1 b2 : V}
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2)
    (hab : ∀ x ∈ ({a1, a2, a3} : Finset V), ∀ y ∈ ({b0, b1, b2} : Finset V), x ≠ y)
    (hdegB : ∀ y ∈ ({b0, b1, b2} : Finset V),
      ∃ u ∈ ({a1, a2, a3} : Finset V), ∃ v ∈ ({a1, a2, a3} : Finset V),
        u ≠ v ∧ G.Adj y u ∧ G.Adj y v)
    (hcovA : ∀ x ∈ ({a1, a2, a3} : Finset V),
      ∃ y ∈ ({b0, b1, b2} : Finset V), G.Adj x y) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧
      w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
  have hd_ab : ∀ {x y}, x ∈ ({a1, a2, a3} : Finset V) → y ∈ ({b0, b1, b2} : Finset V) → x ≠ y :=
    fun hx hy => hab _ hx _ hy
  by_cases hb0_all : G.Adj b0 a1 ∧ G.Adj b0 a2 ∧ G.Adj b0 a3
  · exact k33_subA G ha12 ha13 ha23 hb12 hb01.symm hb02.symm
      (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hab
      hb0_all.1 hb0_all.2.1 hb0_all.2.2 (hdegB b1 (by simp)) (hdegB b2 (by simp))
  by_cases hb1_all : G.Adj b1 a1 ∧ G.Adj b1 a2 ∧ G.Adj b1 a3
  · exact k33_subA G ha12 ha13 ha23 hb02 hb01 hb12.symm
      (by ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) hab
      hb1_all.1 hb1_all.2.1 hb1_all.2.2 (hdegB b0 (by simp)) (hdegB b2 (by simp))
  by_cases hb2_all : G.Adj b2 a1 ∧ G.Adj b2 a2 ∧ G.Adj b2 a3
  · exact k33_subA G ha12 ha13 ha23 hb01 hb02 hb12 rfl hab
      hb2_all.1 hb2_all.2.1 hb2_all.2.2 (hdegB b0 (by simp)) (hdegB b1 (by simp))
  have mkB : ∀ {x y z p q r : V},
      x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset V) = ({a1, a2, a3} : Finset V) →
      p ≠ q → p ≠ r → q ≠ r →
      ({p, q, r} : Finset V) = ({b0, b1, b2} : Finset V) →
      G.Adj r x → G.Adj r z → G.Adj p z → G.Adj p y → G.Adj q y →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧
        w.support.toFinset = ({a1, a2, a3, b0, b1, b2} : Finset V) := by
    intro x y z p q r hxy hxz hyz hAset hpq hpr hqr hBset hrx hrz hpz hpy hqy
    have hxA : x ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hyA : y ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hzA : z ∈ ({a1, a2, a3} : Finset V) := hAset ▸ by simp
    have hpB : p ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
    have hqB : q ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
    have hrB : r ∈ ({b0, b1, b2} : Finset V) := hBset ▸ by simp
    obtain ⟨w, hw, hs⟩ := mk_six_path G hrx.symm hrz hpz.symm hpy hqy.symm
      (hd_ab hxA hrB) hxz (hd_ab hxA hpB) hxy (hd_ab hxA hqB)
      (hd_ab hzA hrB).symm hpr.symm (hd_ab hyA hrB).symm hqr.symm
      (hd_ab hzA hpB) hyz.symm (hd_ab hzA hqB)
      (hd_ab hyA hpB).symm hpq
      (hd_ab hyA hqB)
    refine ⟨x, q, w, hw, ?_⟩
    rw [hs, ← finset6_eq_of_perm3 hAset hBset]
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

  have deg2 : ∀ b ∈ ({b0, b1, b2} : Finset V), ¬ (G.Adj b a1 ∧ G.Adj b a2 ∧ G.Adj b a3) →
      (¬ G.Adj b a1 ∧ G.Adj b a2 ∧ G.Adj b a3) ∨
      (G.Adj b a1 ∧ ¬ G.Adj b a2 ∧ G.Adj b a3) ∨
      (G.Adj b a1 ∧ G.Adj b a2 ∧ ¬ G.Adj b a3) := by
    intro b hb hnotall
    obtain ⟨u, hu, v, hv, huv, hbu, hbv⟩ := hdegB b hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    by_cases h1 : G.Adj b a1 <;> by_cases h2 : G.Adj b a2 <;> by_cases h3 : G.Adj b a3
    · exact absurd ⟨h1, h2, h3⟩ hnotall
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exfalso; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact huv rfl | exact h2 hbu | exact h3 hbu | exact h2 hbv | exact h3 hbv
    · exact Or.inl ⟨h1, h2, h3⟩
    · exfalso; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact huv rfl | exact h1 hbu | exact h3 hbu | exact h1 hbv | exact h3 hbv
    · exfalso; rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        first | exact huv rfl | exact h1 hbu | exact h2 hbu | exact h1 hbv | exact h2 hbv
    · exfalso; rcases hu with rfl | rfl | rfl <;>
        first | exact h1 hbu | exact h2 hbu | exact h3 hbu
  have p12 : ({a1, a2, a3} : Finset V) = ({a1, a2, a3} : Finset V) := rfl
  have p21 : ({a2, a1, a3} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm]
  have p13 : ({a1, a3, a2} : Finset V) = ({a1, a2, a3} : Finset V) :=
    congrArg (insert a1) (Finset.pair_comm a3 a2)
  have p31 : ({a3, a1, a2} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm a3 a1, p13]
  have p23 : ({a2, a3, a1} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [show ({a2, a3, a1} : Finset V) = insert a2 ({a1, a3} : Finset V) from
      congrArg (insert a2) (Finset.pair_comm a3 a1), Finset.insert_comm a2 a1]
  have p32 : ({a3, a2, a1} : Finset V) = ({a1, a2, a3} : Finset V) := by
    rw [Finset.insert_comm a3 a2, p23]
  have q01 : ({b0, b1, b2} : Finset V) = ({b0, b1, b2} : Finset V) := rfl
  have q02 : ({b0, b2, b1} : Finset V) = ({b0, b1, b2} : Finset V) :=
    congrArg (insert b0) (Finset.pair_comm b2 b1)
  have q12 : ({b1, b2, b0} : Finset V) = ({b0, b1, b2} : Finset V) := by
    rw [show ({b1, b2, b0} : Finset V) = insert b1 ({b0, b2} : Finset V) from
      congrArg (insert b1) (Finset.pair_comm b2 b0), Finset.insert_comm b1 b0]
  rcases deg2 b0 (by simp) hb0_all with ⟨hn01, h02, h03⟩ | ⟨h01, hn02, h03⟩ | ⟨h01, h02, hn03⟩ <;>
  rcases deg2 b1 (by simp) hb1_all with ⟨hn11, h12, h13⟩ | ⟨h11, hn12, h13⟩ | ⟨h11, h12, hn13⟩ <;>
  rcases deg2 b2 (by simp) hb2_all with ⟨hn21, h22, h23⟩ | ⟨h21, hn22, h23⟩ | ⟨h21, h22, hn23⟩

  · exfalso; obtain ⟨y, hy, hay⟩ := hcovA a1 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact hn01 hay.symm; exact hn11 hay.symm; exact hn21 hay.symm]
  · exact mkB ha12 ha13 ha23 p12 hb01 hb02 hb12 q01 h21 h23 h03 h02 h12
  · exact mkB ha13 ha12 ha23.symm p13 hb01 hb02 hb12 q01 h21 h22 h02 h03 h13
  · exact mkB ha12 ha13 ha23 p12 hb02 hb01 hb12.symm q02 h11 h13 h03 h02 h22
  · exact mkB ha12.symm ha23 ha13 p21 hb12 hb01.symm hb02.symm q12 h02 h03 h13 h11 h21
  · exact mkB ha12 ha13 ha23 p12 hb02 hb01 hb12.symm q02 h11 h13 h03 h02 h22
  · exact mkB ha13 ha12 ha23.symm p13 hb02 hb01 hb12.symm q02 h11 h12 h02 h03 h23
  · exact mkB ha12 ha13 ha23 p12 hb01 hb02 hb12 q01 h21 h23 h03 h02 h12
  · exact mkB ha13.symm ha23.symm ha12 p31 hb12 hb01.symm hb02.symm q12 h03 h02 h12 h11 h21
  · exact mkB ha12 ha13 ha23 p12 hb12 hb01.symm hb02.symm q12 h01 h03 h13 h12 h22
  · exact mkB ha12.symm ha23 ha13 p21 hb02 hb01 hb12.symm q02 h12 h13 h03 h01 h21
  · exact mkB ha12 ha13 ha23 p12 hb12 hb01.symm hb02.symm q12 h01 h03 h13 h12 h22
  · exact mkB ha12.symm ha23 ha13 p21 hb01 hb02 hb12 q01 h22 h23 h03 h01 h11
  · exfalso; obtain ⟨y, hy, hay⟩ := hcovA a2 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact hn02 hay.symm; exact hn12 hay.symm; exact hn22 hay.symm]
  · exact mkB ha23 ha12.symm ha13.symm p23 hb01 hb02 hb12 q01 h22 h21 h01 h03 h13
  · exact mkB ha12.symm ha23 ha13 p21 hb01 hb02 hb12 q01 h22 h23 h03 h01 h11
  · exact mkB ha23 ha12.symm ha13.symm p23 hb02 hb01 hb12.symm q02 h12 h11 h01 h03 h23
  · exact mkB ha23.symm ha13.symm ha12.symm p32 hb12 hb01.symm hb02.symm q12 h03 h01 h11 h12 h22
  · exact mkB ha13 ha12 ha23.symm p13 hb12 hb01.symm hb02.symm q12 h01 h02 h12 h13 h23
  · exact mkB ha13 ha12 ha23.symm p13 hb12 hb01.symm hb02.symm q12 h01 h02 h12 h13 h23
  · exact mkB ha13.symm ha23.symm ha12 p31 hb02 hb01 hb12.symm q02 h13 h12 h02 h01 h21
  · exact mkB ha23 ha12.symm ha13.symm p23 hb12 hb01.symm hb02.symm q12 h02 h01 h11 h13 h23
  · exact mkB ha23 ha12.symm ha13.symm p23 hb12 hb01.symm hb02.symm q12 h02 h01 h11 h13 h23
  · exact mkB ha23.symm ha13.symm ha12.symm p32 hb02 hb01 hb12.symm q02 h13 h11 h01 h02 h22
  · exact mkB ha13.symm ha23.symm ha12 p31 hb01 hb02 hb12 q01 h23 h22 h02 h01 h11
  · exact mkB ha23.symm ha13.symm ha12.symm p32 hb01 hb02 hb12 q01 h23 h21 h01 h02 h12
  · exfalso; obtain ⟨y, hy, hay⟩ := hcovA a3 (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact hn03 hay.symm; exact hn13 hay.symm; exact hn23 hay.symm]

private theorem k43_ham_mk {A B : Finset V} {x0 x1 x2 x3 p q r : V}
    (hx01 : x0 ≠ x1) (hx02 : x0 ≠ x2) (hx03 : x0 ≠ x3)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hAset : ({x0, x1, x2, x3} : Finset V) = A)
    (hBset : ({p, q, r} : Finset V) = B)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (e0 : G.Adj p x0) (e1 : G.Adj p x1) (e2 : G.Adj q x1)
    (e3 : G.Adj q x2) (e4 : G.Adj r x2) (e5 : G.Adj r x3) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
  have hx0 : x0 ∈ A := hAset ▸ by simp
  have hx1 : x1 ∈ A := hAset ▸ by simp
  have hx2 : x2 ∈ A := hAset ▸ by simp
  have hx3 : x3 ∈ A := hAset ▸ by simp
  have hp : p ∈ B := hBset ▸ by simp
  have hq : q ∈ B := hBset ▸ by simp
  have hr : r ∈ B := hBset ▸ by simp
  have d : ∀ {a b}, a ∈ A → b ∈ B → a ≠ b := fun ha hb => hdisj _ ha _ hb
  obtain ⟨w, hw, hs⟩ := mk_seven_path G e0.symm e1 e2.symm e3 e4.symm e5
    (d hx0 hp) hx01 (d hx0 hq) hx02 (d hx0 hr) hx03
    (d hx1 hp).symm hpq (d hx2 hp).symm hpr (d hx3 hp).symm
    (d hx1 hq) hx12 (d hx1 hr) hx13
    (d hx2 hq).symm hqr (d hx3 hq).symm
    (d hx2 hr) hx23
    (d hx3 hr).symm
  refine ⟨x0, x3, w, hw, ?_⟩
  rw [hs, ← hAset, ← hBset]
  ext t
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)) <;> simp

private theorem k43_ham_of_deg4 {A B : Finset V} {a0 a1 a2 a3 p q r : V}
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ a2) (ha03 : a0 ≠ a3)
    (ha12 : a1 ≠ a2) (ha13 : a1 ≠ a3) (ha23 : a2 ≠ a3)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hAset : ({a0, a1, a2, a3} : Finset V) = A)
    (hBset : ({p, q, r} : Finset V) = B)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (hp_all : ∀ x ∈ A, G.Adj p x)
    (hq_deg : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj q u ∧ G.Adj q v)
    (hr_deg : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj r u ∧ G.Adj r v)
    (hno_c4 : ∀ x1 ∈ A, ∀ x2 ∈ A, x1 ≠ x2 →
      G.Adj q x1 ∨ G.Adj r x1 ∨ G.Adj q x2 ∨ G.Adj r x2) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
  classical
  let Nq : Finset V := A.filter (fun x => G.Adj q x)
  let Nr : Finset V := A.filter (fun x => G.Adj r x)
  have hcardA : A.card = 4 := by
    rw [← hAset]
    have h0 : a0 ∉ ({a1, a2, a3} : Finset V) := by simp [ha01, ha02, ha03]
    have h1 : a1 ∉ ({a2, a3} : Finset V) := by simp [ha12, ha13]
    have h2 : a2 ∉ ({a3} : Finset V) := by simp [ha23]
    rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
      Finset.card_insert_of_notMem h2, Finset.card_singleton]
  have hNq_ge : 2 ≤ Nq.card := by
    obtain ⟨u, hu, v, hv, huv, hqu, hqv⟩ := hq_deg
    have hsub : ({u, v} : Finset V) ⊆ Nq := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nq, hu, hv, hqu, hqv]
    have hc : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact hc ▸ Finset.card_le_card hsub
  have hNr_ge : 2 ≤ Nr.card := by
    obtain ⟨u, hu, v, hv, huv, hru, hrv⟩ := hr_deg
    have hsub : ({u, v} : Finset V) ⊆ Nr := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nr, hu, hv, hru, hrv]
    have hc : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
    exact hc ▸ Finset.card_le_card hsub

  have hunion_ge : 3 ≤ (Nq ∪ Nr).card := by
    by_contra hlt
    have hle : (A \ (Nq ∪ Nr)).card ≥ 2 := by
      have hsub : Nq ∪ Nr ⊆ A := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have := Finset.card_sdiff_of_subset hsub
      omega
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ (Nq ∪ Nr)).card)
    have hx1' := Finset.mem_sdiff.mp hx1
    have hx2' := Finset.mem_sdiff.mp hx2
    rcases hno_c4 x1 hx1'.1 x2 hx2'.1 hx12 with h | h | h | h
    · exact hx1'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx1'.1, h⟩))
    · exact hx1'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx1'.1, h⟩))
    · exact hx2'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx2'.1, h⟩))
    · exact hx2'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx2'.1, h⟩))

  by_cases hinter : (Nq ∩ Nr).Nonempty
  · obtain ⟨x2, hx2⟩ := hinter
    have hx2q : x2 ∈ Nq := (Finset.mem_inter.mp hx2).1
    have hx2r : x2 ∈ Nr := (Finset.mem_inter.mp hx2).2
    have hx2A : x2 ∈ A := (Finset.mem_filter.mp hx2q).1
    have hqx2 : G.Adj q x2 := (Finset.mem_filter.mp hx2q).2
    have hrx2 : G.Adj r x2 := (Finset.mem_filter.mp hx2r).2
    have hq_ne : (Nq.erase x2).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem hx2q; omega)
    have hr_ne : (Nr.erase x2).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem hx2r; omega)
    have hun_er : 2 ≤ ((Nq ∪ Nr).erase x2).card := by
      have := Finset.card_erase_of_mem (Finset.mem_union_left Nr hx2q); omega
    have finish_with : ∀ {s t : V} {x1 x3 : V},
        s ≠ t → p ≠ s → p ≠ t →
        ({p, s, t} : Finset V) = B →
        x1 ∈ A → x3 ∈ A →
        x1 ≠ x2 → x3 ≠ x2 → x1 ≠ x3 →
        G.Adj s x1 → G.Adj s x2 → G.Adj t x2 → G.Adj t x3 →
        ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
      intro s t x1 x3 hst hps hpt hBs hx1A hx3A hx12 hx32 hx13 hs1 hs2 ht2 ht3
      have hcard3 : ({x1, x2, x3} : Finset V).card = 3 := by
        have h1 : x1 ∉ ({x2, x3} : Finset V) := by simp [hx12, hx13]
        have h2 : x2 ∉ ({x3} : Finset V) := by simp [hx32.symm]
        rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
      have hrem : (A \ ({x1, x2, x3} : Finset V)).Nonempty := by
        apply Finset.card_pos.mp
        have hsub : ({x1, x2, x3} : Finset V) ⊆ A := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have := Finset.card_sdiff_of_subset hsub
        omega
      obtain ⟨x0, hx0⟩ := hrem
      have hx0A : x0 ∈ A := (Finset.mem_sdiff.mp hx0).1
      have hx0_out : x0 ∉ ({x1, x2, x3} : Finset V) := (Finset.mem_sdiff.mp hx0).2
      have hx01 : x0 ≠ x1 := fun h => hx0_out (by simp [h])
      have hx02 : x0 ≠ x2 := fun h => hx0_out (by simp [h])
      have hx03 : x0 ≠ x3 := fun h => hx0_out (by simp [h])
      have hA_eq : ({x0, x1, x2, x3} : Finset V) = A := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [hcardA, Finset.card_insert_of_notMem hx0_out, hcard3]
      exact k43_ham_mk G hx01 hx02 hx03 hx12 hx13 hx32.symm hps hpt hst hA_eq hBs hdisj
        (hp_all x0 hx0A) (hp_all x1 hx1A) hs1 hs2 ht2 ht3
    obtain ⟨x1, hx1⟩ := hq_ne
    have hx1q : x1 ∈ Nq := Finset.mem_of_mem_erase hx1
    have hx1_ne : x1 ≠ x2 := Finset.ne_of_mem_erase hx1
    by_cases hr_other : ((Nr.erase x2).erase x1).Nonempty
    · obtain ⟨x3, hx3⟩ := hr_other
      have hx3r : x3 ∈ Nr := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3)
      have hx3_ne : x3 ≠ x2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx3)
      have hx13 : x1 ≠ x3 := (Finset.ne_of_mem_erase hx3).symm
      exact finish_with hqr hpq hpr hBset (Finset.mem_filter.mp hx1q).1
        (Finset.mem_filter.mp hx3r).1 hx1_ne hx3_ne hx13
        (Finset.mem_filter.mp hx1q).2 hqx2 hrx2 (Finset.mem_filter.mp hx3r).2
    · have hnr_sub : Nr.erase x2 ⊆ {x1} := by
        intro z hz; simp only [Finset.mem_singleton]
        by_contra hzx1
        exact hr_other ⟨z, Finset.mem_erase.mpr ⟨hzx1, hz⟩⟩
      obtain ⟨y1, hy1⟩ := hr_ne
      have hy1_eq : y1 = x1 := Finset.mem_singleton.mp (hnr_sub hy1)
      have hy1r : x1 ∈ Nr := hy1_eq ▸ Finset.mem_of_mem_erase hy1
      have hq_other : ((Nq.erase x2).erase x1).Nonempty := by
        apply Finset.card_pos.mp
        have hsub : (Nq ∪ Nr).erase x2 ⊆ insert x1 ((Nq.erase x2).erase x1) := by
          intro z hz
          have hz2 : z ≠ x2 := Finset.ne_of_mem_erase hz
          rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hz) with hzq | hzr
          · by_cases hzx1 : z = x1
            · exact hzx1 ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzx1, Finset.mem_erase.mpr ⟨hz2, hzq⟩⟩)
          · have : z = x1 := Finset.mem_singleton.mp (hnr_sub (Finset.mem_erase.mpr ⟨hz2, hzr⟩))
            exact this ▸ Finset.mem_insert_self _ _
        have hle := Finset.card_le_card hsub
        have hci := Finset.card_insert_le x1 ((Nq.erase x2).erase x1)
        omega
      obtain ⟨x3, hx3⟩ := hq_other
      have hx3q : x3 ∈ Nq := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx3)
      have hx3_ne : x3 ≠ x2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx3)
      have hx13 : x1 ≠ x3 := (Finset.ne_of_mem_erase hx3).symm
      have hB_swap : ({p, r, q} : Finset V) = B := by
        rw [show ({p, r, q} : Finset V) = insert p ({q, r} : Finset V) from
          congrArg (insert p) (Finset.pair_comm r q), hBset]
      exact finish_with hqr.symm hpr hpq hB_swap (Finset.mem_filter.mp hy1r).1
        (Finset.mem_filter.mp hx3q).1 hx1_ne hx3_ne hx13
        (Finset.mem_filter.mp hy1r).2 hrx2 hqx2 (Finset.mem_filter.mp hx3q).2
  ·
    have hdisj_qr : Disjoint Nq Nr := Finset.not_nonempty_iff_eq_empty.mp hinter |> Finset.disjoint_iff_inter_eq_empty.mpr
    obtain ⟨x0, hx0, x1, hx1, hx01⟩ := Finset.one_lt_card.mp (by omega : 1 < Nq.card)
    obtain ⟨x2, hx2, x3, hx3, hx23⟩ := Finset.one_lt_card.mp (by omega : 1 < Nr.card)
    have hA_eq : ({x0, x1, x2, x3} : Finset V) = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl
        · exact (Finset.mem_filter.mp hx0).1
        · exact (Finset.mem_filter.mp hx1).1
        · exact (Finset.mem_filter.mp hx2).1
        · exact (Finset.mem_filter.mp hx3).1
      · rw [hcardA]
        have hx02 : x0 ≠ x2 := fun h => Finset.disjoint_left.mp hdisj_qr hx0 (h ▸ hx2)
        have hx03 : x0 ≠ x3 := fun h => Finset.disjoint_left.mp hdisj_qr hx0 (h ▸ hx3)
        have hx12 : x1 ≠ x2 := fun h => Finset.disjoint_left.mp hdisj_qr hx1 (h ▸ hx2)
        have hx13 : x1 ≠ x3 := fun h => Finset.disjoint_left.mp hdisj_qr hx1 (h ▸ hx3)
        have h0 : x0 ∉ ({x1, x2, x3} : Finset V) := by simp [hx01, hx02, hx03]
        have h1 : x1 ∉ ({x2, x3} : Finset V) := by simp [hx12, hx13]
        have h2 : x2 ∉ ({x3} : Finset V) := by simp [hx23]
        rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
          Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hx02 : x0 ≠ x2 := fun h => Finset.disjoint_left.mp hdisj_qr hx0 (h ▸ hx2)
    have hx03 : x0 ≠ x3 := fun h => Finset.disjoint_left.mp hdisj_qr hx0 (h ▸ hx3)
    have hx12 : x1 ≠ x2 := fun h => Finset.disjoint_left.mp hdisj_qr hx1 (h ▸ hx2)
    have hx13 : x1 ≠ x3 := fun h => Finset.disjoint_left.mp hdisj_qr hx1 (h ▸ hx3)
    have hB_eq : ({q, p, r} : Finset V) = B := by rw [Finset.insert_comm q p, hBset]
    exact k43_ham_mk G hx01 hx02 hx03 hx12 hx13 hx23 hpq.symm hqr hpr hA_eq hB_eq hdisj
      (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
      (hp_all x1 (Finset.mem_filter.mp hx1).1) (hp_all x2 (Finset.mem_filter.mp hx2).1)
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx3).2

private theorem k43_ham_of_deg3 {A B : Finset V} {a0 p q r : V}
    (hcardA : A.card = 4)
    (ha0A : a0 ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hBset : ({p, q, r} : Finset V) = B)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (hp_rest : ∀ x ∈ A, x ≠ a0 → G.Adj p x)
    (hqa0 : G.Adj q a0)
    (hq_deg : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj q u ∧ G.Adj q v)
    (hr_deg : ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj r u ∧ G.Adj r v)
    (hno_c4 : ∀ x1 ∈ A, ∀ x2 ∈ A, x1 ≠ x2 →
      G.Adj q x1 ∨ G.Adj r x1 ∨ G.Adj q x2 ∨ G.Adj r x2) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
  classical
  let Nq : Finset V := A.filter (fun x => G.Adj q x)
  let Nr : Finset V := A.filter (fun x => G.Adj r x)
  have ha0q : a0 ∈ Nq := Finset.mem_filter.mpr ⟨ha0A, hqa0⟩
  have hNq_ge : 2 ≤ Nq.card := by
    obtain ⟨u, hu, v, hv, huv, hqu, hqv⟩ := hq_deg
    have hsub : ({u, v} : Finset V) ⊆ Nq := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nq, hu, hv, hqu, hqv]
    exact (Finset.card_pair huv) ▸ Finset.card_le_card hsub
  have hNr_ge : 2 ≤ Nr.card := by
    obtain ⟨u, hu, v, hv, huv, hru, hrv⟩ := hr_deg
    have hsub : ({u, v} : Finset V) ⊆ Nr := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [Nr, hu, hv, hru, hrv]
    exact (Finset.card_pair huv) ▸ Finset.card_le_card hsub
  have hunion_ge : 3 ≤ (Nq ∪ Nr).card := by
    by_contra hlt
    have hsub : Nq ∪ Nr ⊆ A :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hle : 2 ≤ (A \ (Nq ∪ Nr)).card := by
      have := Finset.card_sdiff_of_subset hsub; omega
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (A \ (Nq ∪ Nr)).card)
    have hx1' := Finset.mem_sdiff.mp hx1
    have hx2' := Finset.mem_sdiff.mp hx2
    rcases hno_c4 x1 hx1'.1 x2 hx2'.1 hx12 with h | h | h | h
    · exact hx1'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx1'.1, h⟩))
    · exact hx1'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx1'.1, h⟩))
    · exact hx2'.2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx2'.1, h⟩))
    · exact hx2'.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx2'.1, h⟩))

  have pick4 : ∀ {u v w : V}, u ∈ A → v ∈ A → w ∈ A → u ≠ v → u ≠ w → v ≠ w →
      ∃ z ∈ A, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ ({u, v, w, z} : Finset V) = A := by
    intro u v w hu hv hw huv huw hvw
    have hsub : ({u, v, w} : Finset V) ⊆ A := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u, v, w} : Finset V).card = 3 := by
      have h1 : u ∉ ({v, w} : Finset V) := by simp [huv, huw]
      have h2 : v ∉ ({w} : Finset V) := by simp [hvw]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    have hpos : 0 < (A \ ({u, v, w} : Finset V)).card := by
      have := Finset.card_sdiff_of_subset hsub; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
    have hzA : z ∈ A := (Finset.mem_sdiff.mp hz).1
    have hz_out : z ∉ ({u, v, w} : Finset V) := (Finset.mem_sdiff.mp hz).2
    refine ⟨z, hzA, fun h => hz_out (by simp [h]), fun h => hz_out (by simp [h]),
      fun h => hz_out (by simp [h]), ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> assumption
    · rw [hcardA]
      have hzu : u ≠ z := fun h => hz_out (by simp [h.symm])
      have hzv : v ≠ z := fun h => hz_out (by simp [h.symm])
      have hzw : w ≠ z := fun h => hz_out (by simp [h.symm])
      have hu' : u ∉ ({v, w, z} : Finset V) := by simp [huv, huw, hzu]
      have hv' : v ∉ ({w, z} : Finset V) := by simp [hvw, hzv]
      have hw' : w ∉ ({z} : Finset V) := by simp [hzw]
      rw [Finset.card_insert_of_notMem hu', Finset.card_insert_of_notMem hv',
        Finset.card_insert_of_notMem hw', Finset.card_singleton]
  by_cases ha0r : a0 ∈ Nr
  ·
    have finish1 : ∀ {s t x1 x2 : V},
        s ≠ t → s ≠ p → t ≠ p →
        ({s, t, p} : Finset V) = B →
        x1 ∈ A → x2 ∈ A → x1 ≠ a0 → x2 ≠ a0 → x1 ≠ x2 →
        G.Adj s x1 → G.Adj s a0 → G.Adj t a0 → G.Adj t x2 →
        ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
      intro s t x1 x2 hst hsp htp hBs hx1A hx2A hx10 hx20 hx12 hs1 hs0 ht0 ht2
      obtain ⟨x3, hx3A, h31, h30, h32, hA_eq⟩ := pick4 hx1A ha0A hx2A hx10 hx12 hx20.symm
      exact k43_ham_mk G hx10 hx12 h31.symm hx20.symm h30.symm h32.symm hst hsp htp hA_eq hBs hdisj
        hs1 hs0 ht0 ht2 (hp_rest x2 hx2A hx20) (hp_rest x3 hx3A h30)
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem ha0q; omega : 0 < (Nq.erase a0).card)
    have hx1q : x1 ∈ Nq := Finset.mem_of_mem_erase hx1
    have hx10 : x1 ≠ a0 := Finset.ne_of_mem_erase hx1
    by_cases hr_other : ((Nr.erase a0).erase x1).Nonempty
    · obtain ⟨x2, hx2⟩ := hr_other
      have hx2r : x2 ∈ Nr := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)
      have hx20 : x2 ≠ a0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx2)
      have hx12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2).symm
      have hB1 : ({q, r, p} : Finset V) = B := by
        rw [show ({q, r, p} : Finset V) = insert q ({p, r} : Finset V) from
          congrArg (insert q) (Finset.pair_comm r p), Finset.insert_comm q p, hBset]
      exact finish1 hqr hpq.symm hpr.symm hB1 (Finset.mem_filter.mp hx1q).1
        (Finset.mem_filter.mp hx2r).1 hx10 hx20 hx12
        (Finset.mem_filter.mp hx1q).2 hqa0 (Finset.mem_filter.mp ha0r).2
        (Finset.mem_filter.mp hx2r).2
    · have hnr_sub : Nr.erase a0 ⊆ {x1} := by
        intro z hz; simp only [Finset.mem_singleton]
        by_contra hzx1; exact hr_other ⟨z, Finset.mem_erase.mpr ⟨hzx1, hz⟩⟩
      obtain ⟨y1, hy1⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem ha0r; omega : 0 < (Nr.erase a0).card)
      have hy1_eq : y1 = x1 := Finset.mem_singleton.mp (hnr_sub hy1)
      have hx1r : x1 ∈ Nr := hy1_eq ▸ Finset.mem_of_mem_erase hy1
      have hq_other : ((Nq.erase a0).erase x1).Nonempty := by
        apply Finset.card_pos.mp
        have hsub : Nq ∪ Nr ⊆ insert a0 (insert x1 ((Nq.erase a0).erase x1)) := by
          intro z hz
          by_cases hz0 : z = a0
          · exact hz0 ▸ Finset.mem_insert_self _ _
          · by_cases hzx1 : z = x1
            · exact Finset.mem_insert_of_mem (hzx1 ▸ Finset.mem_insert_self _ _)
            · rcases Finset.mem_union.mp hz with hzq | hzr
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hzx1, Finset.mem_erase.mpr ⟨hz0, hzq⟩⟩))
              · exact absurd (Finset.mem_singleton.mp (hnr_sub (Finset.mem_erase.mpr ⟨hz0, hzr⟩))) hzx1
        have hle := Finset.card_le_card hsub
        have hc1 := Finset.card_insert_le a0 (insert x1 ((Nq.erase a0).erase x1))
        have hc2 := Finset.card_insert_le x1 ((Nq.erase a0).erase x1)
        omega
      obtain ⟨x2, hx2⟩ := hq_other
      have hx2q : x2 ∈ Nq := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2)
      have hx20 : x2 ≠ a0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx2)
      have hx12 : x1 ≠ x2 := (Finset.ne_of_mem_erase hx2).symm
      have hB2 : ({r, q, p} : Finset V) = B := by
        rw [show ({r, q, p} : Finset V) = insert r ({p, q} : Finset V) from
          congrArg (insert r) (Finset.pair_comm q p), Finset.insert_comm r p,
          congrArg (insert p) (Finset.pair_comm r q), hBset]
      exact finish1 hqr.symm hpr.symm hpq.symm hB2 (Finset.mem_filter.mp hx1r).1
        (Finset.mem_filter.mp hx2q).1 hx10 hx20 hx12
        (Finset.mem_filter.mp hx1r).2 (Finset.mem_filter.mp ha0r).2 hqa0
        (Finset.mem_filter.mp hx2q).2
  ·
    obtain ⟨x2, hx2, x3, hx3, hx23⟩ := Finset.one_lt_card.mp (by omega : 1 < Nr.card)
    have hx2A : x2 ∈ A := (Finset.mem_filter.mp hx2).1
    have hx3A : x3 ∈ A := (Finset.mem_filter.mp hx3).1
    have hx20 : x2 ≠ a0 := fun h => ha0r (h ▸ hx2)
    have hx30 : x3 ≠ a0 := fun h => ha0r (h ▸ hx3)
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem ha0q; omega : 0 < (Nq.erase a0).card)
    have hx1q : x1 ∈ Nq := Finset.mem_of_mem_erase hx1
    have hx1A : x1 ∈ A := (Finset.mem_filter.mp hx1q).1
    have hx10 : x1 ≠ a0 := Finset.ne_of_mem_erase hx1
    by_cases h12 : x1 = x2
    ·
      obtain ⟨x4, hx4A, h40, h42, h43, hA_eq⟩ := pick4 ha0A hx2A hx3A hx20.symm hx30.symm hx23
      have hB3 : ({q, r, p} : Finset V) = B := by
        rw [show ({q, r, p} : Finset V) = insert q ({p, r} : Finset V) from
          congrArg (insert q) (Finset.pair_comm r p), Finset.insert_comm q p, hBset]
      exact k43_ham_mk G hx20.symm hx30.symm h40.symm hx23 h42.symm h43.symm
        hqr hpq.symm hpr.symm hA_eq hB3 hdisj
        hqa0 (h12 ▸ (Finset.mem_filter.mp hx1q).2) (Finset.mem_filter.mp hx2).2
        (Finset.mem_filter.mp hx3).2 (hp_rest x3 hx3A hx30) (hp_rest x4 hx4A h40)
    · by_cases h13 : x1 = x3
      ·
        obtain ⟨x4, hx4A, h40, h43, h42, hA_eq⟩ := pick4 ha0A hx3A hx2A hx30.symm hx20.symm hx23.symm
        have hB3 : ({q, r, p} : Finset V) = B := by
          rw [show ({q, r, p} : Finset V) = insert q ({p, r} : Finset V) from
            congrArg (insert q) (Finset.pair_comm r p), Finset.insert_comm q p, hBset]
        exact k43_ham_mk G hx30.symm hx20.symm h40.symm hx23.symm h43.symm h42.symm
          hqr hpq.symm hpr.symm hA_eq hB3 hdisj
          hqa0 (h13 ▸ (Finset.mem_filter.mp hx1q).2) (Finset.mem_filter.mp hx3).2
          (Finset.mem_filter.mp hx2).2 (hp_rest x2 hx2A hx20) (hp_rest x4 hx4A h40)
      ·
        have hA_eq : ({a0, x1, x2, x3} : Finset V) = A := by
          obtain ⟨z, _, _, _, _, hEq⟩ := pick4 ha0A hx1A hx2A hx10.symm hx20.symm h12
          apply Finset.eq_of_subset_of_card_le
          · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl | rfl <;> assumption
          · rw [hcardA]
            have h0 : a0 ∉ ({x1, x2, x3} : Finset V) := by simp [hx10.symm, hx20.symm, hx30.symm]
            have h1 : x1 ∉ ({x2, x3} : Finset V) := by simp [h12, h13]
            have h2 : x2 ∉ ({x3} : Finset V) := by simp [hx23]
            rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
              Finset.card_insert_of_notMem h2, Finset.card_singleton]
        have hB_eq : ({q, p, r} : Finset V) = B := by rw [Finset.insert_comm q p, hBset]
        exact k43_ham_mk G hx10.symm hx20.symm hx30.symm h12 h13 hx23
          hpq.symm hqr hpr hA_eq hB_eq hdisj
          hqa0 (Finset.mem_filter.mp hx1q).2 (hp_rest x1 hx1A hx10)
          (hp_rest x2 hx2A hx20) (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx3).2

private theorem k43_ham_of_all_deg2 {A B : Finset V} {b0 b1 b2 : V}
    (hcardA : A.card = 4)
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2)
    (hBset : ({b0, b1, b2} : Finset V) = B)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (hdeg2 : ∀ b ∈ B, (A.filter (fun x => G.Adj b x)).card = 2)
    (hcovA : ∀ x ∈ A, ∃ b ∈ B, G.Adj b x)
    (hne_nbhd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      A.filter (fun x => G.Adj b x) ≠ A.filter (fun x => G.Adj b' x))
    (hno_all3 : ∀ x ∈ A, ¬ (G.Adj b0 x ∧ G.Adj b1 x ∧ G.Adj b2 x)) :
    ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
  classical
  let N0 : Finset V := A.filter (fun x => G.Adj b0 x)
  let N1 : Finset V := A.filter (fun x => G.Adj b1 x)
  let N2 : Finset V := A.filter (fun x => G.Adj b2 x)
  have hb0B : b0 ∈ B := hBset ▸ by simp
  have hb1B : b1 ∈ B := hBset ▸ by simp
  have hb2B : b2 ∈ B := hBset ▸ by simp
  have hc0 : N0.card = 2 := hdeg2 b0 hb0B
  have hc1 : N1.card = 2 := hdeg2 b1 hb1B
  have hc2 : N2.card = 2 := hdeg2 b2 hb2B

  have hpair_inter : (N0 ∩ N1).Nonempty ∨ (N0 ∩ N2).Nonempty ∨ (N1 ∩ N2).Nonempty := by
    by_contra h
    push Not at h
    have d01 : Disjoint N0 N1 := Finset.disjoint_iff_inter_eq_empty.mpr h.1
    have d02 : Disjoint N0 N2 := Finset.disjoint_iff_inter_eq_empty.mpr h.2.1
    have d12 : Disjoint N1 N2 := Finset.disjoint_iff_inter_eq_empty.mpr h.2.2
    have d012 : Disjoint (N0 ∪ N1) N2 := Finset.disjoint_union_left.mpr ⟨d02, d12⟩
    have hsub : (N0 ∪ N1) ∪ N2 ⊆ A :=
      Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint d012, Finset.card_union_of_disjoint d01, hc0, hc1, hc2, hcardA] at hle
    omega

  have finish_inter : ∀ {p q r : V},
      p ≠ q → p ≠ r → q ≠ r →
      ({p, q, r} : Finset V) = B →
      (A.filter (fun x => G.Adj p x) ∩ A.filter (fun x => G.Adj q x)).Nonempty →
      ∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B := by
    intro p q r hpq hpr hqr hBs hinter
    let Np : Finset V := A.filter (fun x => G.Adj p x)
    let Nq : Finset V := A.filter (fun x => G.Adj q x)
    let Nr : Finset V := A.filter (fun x => G.Adj r x)
    have hpB : p ∈ B := hBs ▸ by simp
    have hqB : q ∈ B := hBs ▸ by simp
    have hrB : r ∈ B := hBs ▸ by simp
    have hcp : Np.card = 2 := hdeg2 p hpB
    have hcq : Nq.card = 2 := hdeg2 q hqB
    have hcr : Nr.card = 2 := hdeg2 r hrB
    obtain ⟨x, hx⟩ := hinter
    have hxp : x ∈ Np := (Finset.mem_inter.mp hx).1
    have hxq : x ∈ Nq := (Finset.mem_inter.mp hx).2
    have hxA : x ∈ A := (Finset.mem_filter.mp hxp).1
    have hpx : G.Adj p x := (Finset.mem_filter.mp hxp).2
    have hqx : G.Adj q x := (Finset.mem_filter.mp hxq).2
    have hxr : ¬ G.Adj r x := by
      intro hrx
      have h0 : G.Adj b0 x := by
        have hm : b0 ∈ ({p, q, r} : Finset V) := hBs.symm ▸ hb0B
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      have h1 : G.Adj b1 x := by
        have hm : b1 ∈ ({p, q, r} : Finset V) := hBs.symm ▸ hb1B
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      have h2 : G.Adj b2 x := by
        have hm : b2 ∈ ({p, q, r} : Finset V) := hBs.symm ▸ hb2B
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> assumption
      exact hno_all3 x hxA ⟨h0, h1, h2⟩

    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem hxp; omega : 0 < (Np.erase x).card)
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem hxq; omega : 0 < (Nq.erase x).card)
    have ha0p : a0 ∈ Np := Finset.mem_of_mem_erase ha0
    have hyq : y ∈ Nq := Finset.mem_of_mem_erase hy
    have ha0x : a0 ≠ x := Finset.ne_of_mem_erase ha0
    have hyx : y ≠ x := Finset.ne_of_mem_erase hy
    have ha0y : a0 ≠ y := by
      intro heq
      have hNp_eq : Np = {x, a0} := (Finset.eq_of_subset_of_card_le (by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl <;> assumption) (by rw [hcp, Finset.card_pair ha0x.symm])).symm
      have hNq_eq : Nq = {x, a0} := (Finset.eq_of_subset_of_card_le (by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hxq
        · exact heq ▸ hyq) (by rw [hcq, Finset.card_pair ha0x.symm])).symm
      exact hne_nbhd p hpB q hqB hpq (hNp_eq.trans hNq_eq.symm)
    have ha0A : a0 ∈ A := (Finset.mem_filter.mp ha0p).1
    have hyA : y ∈ A := (Finset.mem_filter.mp hyq).1

    have hsub3 : ({a0, x, y} : Finset V) ⊆ A := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a0, x, y} : Finset V).card = 3 := by
      have h1 : a0 ∉ ({x, y} : Finset V) := by simp [ha0x, ha0y]
      have h2 : x ∉ ({y} : Finset V) := by simp [hyx.symm]
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    obtain ⟨a3, ha3⟩ := Finset.card_pos.mp (by have := Finset.card_sdiff_of_subset hsub3; omega : 0 < (A \ ({a0, x, y} : Finset V)).card)
    have ha3A : a3 ∈ A := (Finset.mem_sdiff.mp ha3).1
    have ha3_out : a3 ∉ ({a0, x, y} : Finset V) := (Finset.mem_sdiff.mp ha3).2
    have h3a0 : a3 ≠ a0 := fun h => ha3_out (by simp [h])
    have h3x : a3 ≠ x := fun h => ha3_out (by simp [h])
    have h3y : a3 ≠ y := fun h => ha3_out (by simp [h])
    have hNp_eq : Np = {x, a0} := (Finset.eq_of_subset_of_card_le (by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption) (by rw [hcp, Finset.card_pair ha0x.symm])).symm
    have hNq_eq : Nq = {x, y} := (Finset.eq_of_subset_of_card_le (by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption) (by rw [hcq, Finset.card_pair hyx.symm])).symm

    have hra3 : G.Adj r a3 := by
      obtain ⟨b, hbB, hba3⟩ := hcovA a3 ha3A
      have hm : b ∈ ({p, q, r} : Finset V) := hBs.symm ▸ hbB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · have : a3 ∈ Np := Finset.mem_filter.mpr ⟨ha3A, hba3⟩
        rw [hNp_eq] at this; simp [h3x, h3a0] at this
      · have : a3 ∈ Nq := Finset.mem_filter.mpr ⟨ha3A, hba3⟩
        rw [hNq_eq] at this; simp [h3x, h3y] at this
      · exact hba3
    have ha3r : a3 ∈ Nr := Finset.mem_filter.mpr ⟨ha3A, hra3⟩
    have hA_eq : ({a0, x, y, a3} : Finset V) = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · rw [hcardA]
        have h0 : a0 ∉ ({x, y, a3} : Finset V) := by simp [ha0x, ha0y, h3a0.symm]
        have h1 : x ∉ ({y, a3} : Finset V) := by simp [hyx.symm, h3x.symm]
        have h2 : y ∉ ({a3} : Finset V) := by simp [h3y.symm]
        rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
          Finset.card_insert_of_notMem h2, Finset.card_singleton]

    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by have := Finset.card_erase_of_mem ha3r; omega : 0 < (Nr.erase a3).card)
    have hzr : z ∈ Nr := Finset.mem_of_mem_erase hz
    have hza3 : z ≠ a3 := Finset.ne_of_mem_erase hz
    have hzA : z ∈ A := (Finset.mem_filter.mp hzr).1
    have hrz : G.Adj r z := (Finset.mem_filter.mp hzr).2
    have hzm : z ∈ ({a0, x, y, a3} : Finset V) := hA_eq.symm ▸ hzA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
    rcases hzm with hzeq | hzeq | hzeq | hzeq
    ·
      rw [hzeq] at hrz
      have hA' : ({y, x, a0, a3} : Finset V) = A := by
        rw [← hA_eq]
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
      have hB' : ({q, p, r} : Finset V) = B := by rw [Finset.insert_comm q p, hBs]
      exact k43_ham_mk G hyx ha0y.symm h3y.symm ha0x.symm h3x.symm h3a0.symm
        hpq.symm hqr hpr hA' hB' hdisj
        (Finset.mem_filter.mp hyq).2 hqx hpx (Finset.mem_filter.mp ha0p).2 hrz hra3
    · rw [hzeq] at hrz; exact absurd hrz hxr
    ·
      rw [hzeq] at hrz
      exact k43_ham_mk G ha0x ha0y h3a0.symm hyx.symm h3x.symm h3y.symm
        hpq hpr hqr hA_eq hBs hdisj
        (Finset.mem_filter.mp ha0p).2 hpx hqx (Finset.mem_filter.mp hyq).2 hrz hra3
    · exact absurd hzeq hza3
  rcases hpair_inter with h01 | h02 | h12
  · exact finish_inter hb01 hb02 hb12 hBset h01
  · have hB' : ({b0, b2, b1} : Finset V) = B := by
      rw [show ({b0, b2, b1} : Finset V) = insert b0 ({b1, b2} : Finset V) from
        congrArg (insert b0) (Finset.pair_comm b2 b1), hBset]
    exact finish_inter hb02 hb01 hb12.symm hB' h02
  · have hB' : ({b1, b2, b0} : Finset V) = B := by
      rw [show ({b1, b2, b0} : Finset V) = insert b1 ({b0, b2} : Finset V) from
        congrArg (insert b1) (Finset.pair_comm b2 b0), Finset.insert_comm b1 b0, hBset]
    exact finish_inter hb12 hb01.symm hb02.symm hB' h12

theorem k43_ham_or_six_forest {A B : Finset V}
    (hcardA : A.card = 4) (hcardB : B.card = 3)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hindB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (∃ u v : V, ∃ w : G.Walk u v, w.IsPath ∧ w.support.toFinset = A ∪ B) ∨
    (∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ A ∪ B) ∨
    (∃ a0 ∈ A, ∀ b ∈ B, ¬ G.Adj a0 b) := by
  classical
  have splitB : ∀ {x : V}, x ∈ B → ∃ y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ({x, y, z} : Finset V) = B := by
    intro x hx
    have hc : (B.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hcardB]
    obtain ⟨y, z, hyz, heq⟩ := Finset.card_eq_two.mp hc
    have hmem : ∀ {t : V}, t ∈ ({y, z} : Finset V) → t ∈ B ∧ t ≠ x := fun ht =>
      let h := Finset.mem_erase.mp (heq.symm ▸ ht); ⟨h.2, h.1⟩
    refine ⟨y, z, (hmem (by simp)).2.symm, (hmem (by simp)).2.symm, hyz, ?_⟩
    rw [show ({x, y, z} : Finset V) = insert x ({y, z} : Finset V) from rfl, ← heq,
      Finset.insert_erase hx]
  have deg_pair : ∀ {b : V}, 2 ≤ (A.filter (fun x => G.Adj b x)).card →
      ∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ G.Adj b u ∧ G.Adj b v := by
    intro b hge
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (A.filter (fun x => G.Adj b x)).card)
    exact ⟨u, (Finset.mem_filter.mp hu).1, v, (Finset.mem_filter.mp hv).1, huv,
      (Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hv).2⟩

  by_cases hdeg1 : ∃ b ∈ B, (A.filter (fun x => G.Adj b x)).card ≤ 1
  · obtain ⟨b0, hb0B, hle⟩ := hdeg1
    obtain ⟨b1, _, hb01, _, _, hBeq⟩ := splitB hb0B
    have hb1B : b1 ∈ B := hBeq ▸ by simp
    obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hAeq⟩ := Finset.card_eq_four.mp hcardA
    have hdeg_b0 : ∀ u ∈ ({a0, a1, a2, a3} : Finset V), ∀ v ∈ ({a0, a1, a2, a3} : Finset V),
        G.Adj b0 u → G.Adj b0 v → u = v := fun u hu v hv hau hav =>
      Finset.card_le_one.mp hle u (Finset.mem_filter.mpr ⟨hAeq ▸ hu, hau⟩)
        v (Finset.mem_filter.mpr ⟨hAeq ▸ hv, hav⟩)
    obtain ⟨F, hFc, hFa, hFeq⟩ := k43_minus_k13b_six_forest G h01 h02 h03 h12 h13 h23
      (fun h => hdisj b0 (hAeq ▸ h) b0 hb0B rfl)
      (fun h => hdisj b1 (hAeq ▸ h) b1 hb1B rfl) hb01
      (fun u hu v hv => hindA u (hAeq ▸ hu) v (hAeq ▸ hv))
      (hindB b0 hb0B b1 hb1B) hdeg_b0
    refine Or.inr (Or.inl ⟨F, hFc, hFa, ?_⟩)
    intro t ht; rw [hFeq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_union]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact hAeq ▸ by simp
    · left; exact hAeq ▸ by simp
    · left; exact hAeq ▸ by simp
    · left; exact hAeq ▸ by simp
    · right; exact hb0B
    · right; exact hb1B
  push Not at hdeg1
  have hdeg_ge2 : ∀ b ∈ B, 2 ≤ (A.filter (fun x => G.Adj b x)).card := hdeg1

  by_cases hcovA : ∀ x ∈ A, ∃ b ∈ B, G.Adj b x
  swap
  · push Not at hcovA; obtain ⟨a0, ha0A, hno⟩ := hcovA
    exact Or.inr (Or.inr ⟨a0, ha0A, fun b hb h => hno b hb h.symm⟩)

  by_cases hc4 : ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧
      ∃ x1 ∈ A, ∃ x2 ∈ A, x1 ≠ x2 ∧ ¬ G.Adj p x1 ∧ ¬ G.Adj q x1 ∧ ¬ G.Adj p x2 ∧ ¬ G.Adj q x2
  · obtain ⟨p, hpB, q, hqB, hpq, x1, hx1A, x2, hx2A, hx12, hpx1, hqx1, hpx2, hqx2⟩ := hc4
    have hq_in : q ∈ B.erase p := Finset.mem_erase.mpr ⟨hpq.symm, hqB⟩
    have hc1 : ((B.erase p).erase q).card = 1 := by
      rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hpB, hcardB]
    obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hc1
    have hr_mem : r ∈ (B.erase p).erase q := hr_eq ▸ Finset.mem_singleton_self r
    have hrq : r ≠ q := (Finset.mem_erase.mp hr_mem).1
    have hrp : r ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).1
    have hrB : r ∈ B := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_mem).2).2
    have hsub12 : ({x1, x2} : Finset V) ⊆ A := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by
      have := Finset.card_sdiff_of_subset hsub12
      have : ({x1, x2} : Finset V).card = 2 := Finset.card_pair hx12
      omega : 0 < (A \ ({x1, x2} : Finset V)).card)
    have hx3A : x3 ∈ A := (Finset.mem_sdiff.mp hx3).1
    have hx3_out : x3 ∉ ({x1, x2} : Finset V) := (Finset.mem_sdiff.mp hx3).2
    have hx13 : x1 ≠ x3 := fun h => hx3_out (by simp [h])
    have hx23 : x2 ≠ x3 := fun h => hx3_out (by simp [h])
    have hmA : ∀ t ∈ ({x1, x2, x3} : Finset V), t ∈ A := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hmB : ∀ t ∈ ({p, q, r} : Finset V), t ∈ B := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    obtain ⟨hacyc, hfc⟩ := k43_minus_c4_six_forest G hx12 hx13 hx23 hpq hrp.symm hrq.symm
      (fun x hx y hy => hdisj x (hmA x hx) y (hmB y hy))
      (fun x hx y hy => hindA x (hmA x hx) y (hmA y hy))
      (fun x hx y hy => hindB x (hmB x hx) y (hmB y hy))
      (fun x hx y hy => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact fun h => hpx1 h.symm
        · exact fun h => hqx1 h.symm
        · exact fun h => hpx2 h.symm
        · exact fun h => hqx2 h.symm)
    refine Or.inr (Or.inl ⟨{x1, x2, x3, p, q, r}, hfc, hacyc, fun t ht => ?_⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_union]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact hx1A
    · left; exact hx2A
    · left; exact hx3A
    · right; exact hpB
    · right; exact hqB
    · right; exact hrB
  have hno_c4 : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → ∀ x1 ∈ A, ∀ x2 ∈ A, x1 ≠ x2 →
      G.Adj p x1 ∨ G.Adj q x1 ∨ G.Adj p x2 ∨ G.Adj q x2 := by
    intro p hp q hq hpq x1 hx1 x2 hx2 hx12; by_contra h; push Not at h
    exact hc4 ⟨p, hp, q, hq, hpq, x1, hx1, x2, hx2, hx12, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

  by_cases hd4 : ∃ p ∈ B, (A.filter (fun x => G.Adj p x)).card = 4
  · obtain ⟨p, hpB, hpc⟩ := hd4
    obtain ⟨q, r, hpq, hpr, hqr, hBeq⟩ := splitB hpB
    obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hAeq⟩ := Finset.card_eq_four.mp hcardA
    have hp_all : ∀ x ∈ A, G.Adj p x := by
      have heqA : A.filter (fun x => G.Adj p x) = A :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hpc, hcardA])
      exact fun x hx => (Finset.mem_filter.mp (heqA.symm ▸ hx)).2
    have hqB : q ∈ B := hBeq ▸ by simp
    have hrB : r ∈ B := hBeq ▸ by simp
    exact Or.inl (k43_ham_of_deg4 G h01 h02 h03 h12 h13 h23 hpq hpr hqr hAeq.symm hBeq hdisj
      hp_all (deg_pair (hdeg_ge2 q hqB)) (deg_pair (hdeg_ge2 r hrB)) (hno_c4 q hqB r hrB hqr))

  by_cases hd3 : ∃ p ∈ B, (A.filter (fun x => G.Adj p x)).card = 3
  · obtain ⟨p, hpB, hpc⟩ := hd3
    have hsubp : A.filter (fun x => G.Adj p x) ⊆ A := Finset.filter_subset _ _
    obtain ⟨a0, ha0eq⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset hsubp, hcardA, hpc] :
      (A \ A.filter (fun x => G.Adj p x)).card = 1)
    have ha0m := Finset.mem_sdiff.mp (ha0eq ▸ Finset.mem_singleton_self a0)
    have ha0A : a0 ∈ A := ha0m.1
    have hp_rest : ∀ x ∈ A, x ≠ a0 → G.Adj p x := fun x hx hne => by
      by_contra hna
      have : x ∈ A \ A.filter (fun y => G.Adj p y) :=
        Finset.mem_sdiff.mpr ⟨hx, fun h => hna (Finset.mem_filter.mp h).2⟩
      exact hne (Finset.mem_singleton.mp (ha0eq.symm ▸ this))
    obtain ⟨q, hqB, hqa0⟩ := hcovA a0 ha0A
    have hpq : p ≠ q := fun h => ha0m.2 (Finset.mem_filter.mpr ⟨ha0A, h ▸ hqa0⟩)
    have hc1 : ((B.erase p).erase q).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqB⟩),
        Finset.card_erase_of_mem hpB, hcardB]
    obtain ⟨r, hreq⟩ := Finset.card_eq_one.mp hc1
    have hrm := Finset.mem_erase.mp (hreq ▸ Finset.mem_singleton_self r)
    have hqr : q ≠ r := hrm.1.symm
    have hpr : p ≠ r := (Finset.mem_erase.mp hrm.2).1.symm
    have hrB : r ∈ B := (Finset.mem_erase.mp hrm.2).2
    have hBeq : ({p, q, r} : Finset V) = B := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;> assumption
      · rw [hcardB, Finset.card_insert_of_notMem (by simp [hpq, hpr]),
          Finset.card_insert_of_notMem (by simp [hqr]), Finset.card_singleton]
    exact Or.inl (k43_ham_of_deg3 G hcardA ha0A hpq hpr hqr hBeq hdisj hp_rest hqa0
      (deg_pair (hdeg_ge2 q hqB)) (deg_pair (hdeg_ge2 r hrB)) (hno_c4 q hqB r hrB hqr))

  have hdeg2 : ∀ b ∈ B, (A.filter (fun x => G.Adj b x)).card = 2 := by
    intro b hb
    have hle4 : (A.filter (fun x => G.Adj b x)).card ≤ 4 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hcardA
    have hge2 := hdeg_ge2 b hb
    have hne4 : (A.filter (fun x => G.Adj b x)).card ≠ 4 := fun h => hd4 ⟨b, hb, h⟩
    have hne3 : (A.filter (fun x => G.Adj b x)).card ≠ 3 := fun h => hd3 ⟨b, hb, h⟩
    omega
  have hne_nbhd : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      A.filter (fun x => G.Adj b x) ≠ A.filter (fun x => G.Adj b' x) := by
    intro b hb b' hb' hne heq
    have hsub : A.filter (fun x => G.Adj b x) ⊆ A := Finset.filter_subset _ _
    have hc : (A \ A.filter (fun x => G.Adj b x)).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, hcardA, hdeg2 b hb]
    obtain ⟨x1, x2, hx12, hxeq⟩ := Finset.card_eq_two.mp hc
    have h1 := Finset.mem_sdiff.mp (hxeq.symm ▸ (by simp : x1 ∈ ({x1, x2} : Finset V)))
    have h2 := Finset.mem_sdiff.mp (hxeq.symm ▸ (by simp : x2 ∈ ({x1, x2} : Finset V)))
    rcases hno_c4 b hb b' hb' hne x1 h1.1 x2 h2.1 hx12 with h | h | h | h
    · exact h1.2 (Finset.mem_filter.mpr ⟨h1.1, h⟩)
    · exact h1.2 (heq ▸ Finset.mem_filter.mpr ⟨h1.1, h⟩)
    · exact h2.2 (Finset.mem_filter.mpr ⟨h2.1, h⟩)
    · exact h2.2 (heq ▸ Finset.mem_filter.mpr ⟨h2.1, h⟩)
  obtain ⟨b0, b1, b2, hb01, hb02, hb12, hBeq⟩ := Finset.card_eq_three.mp hcardB
  have hb0B : b0 ∈ B := hBeq ▸ by simp
  have hb1B : b1 ∈ B := hBeq ▸ by simp
  have hb2B : b2 ∈ B := hBeq ▸ by simp
  by_cases hall3 : ∃ a0 ∈ A, G.Adj b0 a0 ∧ G.Adj b1 a0 ∧ G.Adj b2 a0
  ·
    obtain ⟨a0, ha0A, h0a, h1a, h2a⟩ := hall3
    have pick_other : ∀ {b : V}, b ∈ B → G.Adj b a0 →
        ∃ c ∈ A, c ≠ a0 ∧ G.Adj b c ∧
          (∀ x ∈ A, x ≠ a0 → x ≠ c → ¬ G.Adj b x) := by
      intro b hb hba
      have hm : a0 ∈ A.filter (fun x => G.Adj b x) := Finset.mem_filter.mpr ⟨ha0A, hba⟩
      obtain ⟨c, hceq⟩ := Finset.card_eq_one.mp (by
        rw [Finset.card_erase_of_mem hm, hdeg2 b hb] :
        ((A.filter (fun x => G.Adj b x)).erase a0).card = 1)
      have hcm := Finset.mem_erase.mp (hceq ▸ Finset.mem_singleton_self c)
      refine ⟨c, (Finset.mem_filter.mp hcm.2).1, hcm.1, (Finset.mem_filter.mp hcm.2).2,
        fun x hx hxa hxc hbx => hxc (Finset.mem_singleton.mp (hceq.symm ▸
          Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr ⟨hx, hbx⟩⟩))⟩
    obtain ⟨c0, hc0A, hc00, h0c, h0no⟩ := pick_other hb0B h0a
    obtain ⟨c1, hc1A, hc10, h1c, h1no⟩ := pick_other hb1B h1a
    obtain ⟨c2, hc2A, hc20, h2c, h2no⟩ := pick_other hb2B h2a
    have ne_c : ∀ {b b' c c' : V}, b ∈ B → b' ∈ B → b ≠ b' →
        G.Adj b a0 → G.Adj b' a0 → G.Adj b c → G.Adj b' c' →
        (∀ x ∈ A, x ≠ a0 → x ≠ c → ¬ G.Adj b x) →
        (∀ x ∈ A, x ≠ a0 → x ≠ c' → ¬ G.Adj b' x) → c ∈ A → c' ∈ A → c ≠ a0 → c' ≠ a0 → c ≠ c' := by
      intro b b' c c' hb hb' hbb' hba hb'a hbc hb'c' hbn hb'n hcA hc'A hca hc'a heqc
      subst heqc; apply hne_nbhd b hb b' hb' hbb'
      ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hxA, hbx⟩; refine ⟨hxA, ?_⟩
        by_cases hxa : x = a0
        · exact hxa ▸ hb'a
        · by_cases hxc : x = c
          · exact hxc ▸ hb'c'
          · exact absurd hbx (hbn x hxA hxa hxc)
      · rintro ⟨hxA, hb'x⟩; refine ⟨hxA, ?_⟩
        by_cases hxa : x = a0
        · exact hxa ▸ hba
        · by_cases hxc : x = c
          · exact hxc ▸ hbc
          · exact absurd hb'x (hb'n x hxA hxa hxc)
    have hc01 := ne_c hb0B hb1B hb01 h0a h1a h0c h1c h0no h1no hc0A hc1A hc00 hc10
    have hc02 := ne_c hb0B hb2B hb02 h0a h2a h0c h2c h0no h2no hc0A hc2A hc00 hc20
    have hc12 := ne_c hb1B hb2B hb12 h1a h2a h1c h2c h1no h2no hc1A hc2A hc10 hc20
    have hmC : ∀ t ∈ ({c0, c1, c2} : Finset V), t ∈ A := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    have hmB : ∀ t ∈ ({b0, b1, b2} : Finset V), t ∈ B := fun t ht => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> assumption
    obtain ⟨F, hFc, hFa, hFeq⟩ := k43_three_matching_six_forest G hc01 hc02 hc12 hb01 hb02 hb12
      (fun x hx y hy => hdisj x (hmC x hx) y (hmB y hy))
      (fun x hx y hy => hindA x (hmC x hx) y (hmC y hy))
      (fun x hx y hy => hindB x (hmB x hx) y (hmB y hy))
      (h0no c1 hc1A hc10 hc01.symm) (h0no c2 hc2A hc20 hc02.symm)
      (h1no c0 hc0A hc00 hc01) (h1no c2 hc2A hc20 hc12.symm)
      (h2no c0 hc0A hc00 hc02) (h2no c1 hc1A hc10 hc12)
    refine Or.inr (Or.inl ⟨F, hFc, hFa, fun t ht => ?_⟩)
    rw [hFeq] at ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    simp only [Finset.mem_union]
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact hc0A
    · left; exact hc1A
    · left; exact hc2A
    · right; exact hb0B
    · right; exact hb1B
    · right; exact hb2B
  push Not at hall3
  exact Or.inl (k43_ham_of_all_deg2 G hcardA hb01 hb02 hb12 hBeq.symm hdisj hdeg2 hcovA hne_nbhd
    (fun x hx h => hall3 x hx h.1 h.2.1 h.2.2))

end ForestCoverBipartiteF5K43
