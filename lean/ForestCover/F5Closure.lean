-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5Closure

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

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

def ContainsK44MinusP4 (a0 a1 a2 a3 b0 b1 b2 b3 : V) : Prop :=
  G.Adj a0 b1 ∧ G.Adj a0 b2 ∧ G.Adj a0 b3 ∧
  G.Adj a1 b2 ∧ G.Adj a1 b3 ∧
  G.Adj a2 b0 ∧ G.Adj a2 b1 ∧ G.Adj a2 b2 ∧ G.Adj a2 b3 ∧
  G.Adj a3 b0 ∧ G.Adj a3 b1 ∧ G.Adj a3 b2 ∧ G.Adj a3 b3

def Distinct44 (a0 a1 a2 a3 b0 b1 b2 b3 : V) : Prop :=
  a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧
  b0 ≠ b1 ∧ b0 ≠ b2 ∧ b0 ≠ b3 ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
  (∀ i ∈ ({a0, a1, a2, a3} : Finset V), ∀ j ∈ ({b0, b1, b2, b3} : Finset V), i ≠ j)

private theorem p4_ham_04 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a0 b0, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e01 e21.symm e22 e12.symm e13 e33.symm e30
    (d mA.1 mB.2.1) h02 (d mA.1 mB.2.2.1) h01 (d mA.1 mB.2.2.2) h03 (d mA.1 mB.1)
    (d mA.2.2.1 mB.2.1).symm k12 (d mA.2.1 mB.2.1).symm k13 (d mA.2.2.2 mB.2.1).symm k01.symm
    (d mA.2.2.1 mB.2.2.1) h12.symm (d mA.2.2.1 mB.2.2.2) h23 (d mA.2.2.1 mB.1)
    (d mA.2.1 mB.2.2.1).symm k23 (d mA.2.2.2 mB.2.2.1).symm k02.symm
    (d mA.2.1 mB.2.2.2) h13 (d mA.2.1 mB.1)
    (d mA.2.2.2 mB.2.2.2).symm k03.symm
    (d mA.2.2.2 mB.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_05 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a0 b1, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e02 e12.symm e13 e23.symm e20 e30.symm e31
    (d mA.1 mB.2.2.1) h01 (d mA.1 mB.2.2.2) h02 (d mA.1 mB.1) h03 (d mA.1 mB.2.1)
    (d mA.2.1 mB.2.2.1).symm k23 (d mA.2.2.1 mB.2.2.1).symm k02.symm (d mA.2.2.2 mB.2.2.1).symm k12.symm
    (d mA.2.1 mB.2.2.2) h12 (d mA.2.1 mB.1) h13 (d mA.2.1 mB.2.1)
    (d mA.2.2.1 mB.2.2.2).symm k03.symm (d mA.2.2.2 mB.2.2.2).symm k13.symm
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.1)
    (d mA.2.2.2 mB.1).symm k01
    (d mA.2.2.2 mB.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_06 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a0 b2, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e01 e21.symm e20 e30.symm e33 e13.symm e12
    (d mA.1 mB.2.1) h02 (d mA.1 mB.1) h03 (d mA.1 mB.2.2.2) h01 (d mA.1 mB.2.2.1)
    (d mA.2.2.1 mB.2.1).symm k01.symm (d mA.2.2.2 mB.2.1).symm k13 (d mA.2.1 mB.2.1).symm k12
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.2.2) h12.symm (d mA.2.2.1 mB.2.2.1)
    (d mA.2.2.2 mB.1).symm k03 (d mA.2.1 mB.1).symm k02
    (d mA.2.2.2 mB.2.2.2) h13.symm (d mA.2.2.2 mB.2.2.1)
    (d mA.2.1 mB.2.2.2).symm k23.symm
    (d mA.2.1 mB.2.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_14 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a1 b0, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e12 e02.symm e01 e21.symm e23 e33.symm e30
    (d mA.2.1 mB.2.2.1) h01.symm (d mA.2.1 mB.2.1) h12 (d mA.2.1 mB.2.2.2) h13 (d mA.2.1 mB.1)
    (d mA.1 mB.2.2.1).symm k12.symm (d mA.2.2.1 mB.2.2.1).symm k23 (d mA.2.2.2 mB.2.2.1).symm k02.symm
    (d mA.1 mB.2.1) h02 (d mA.1 mB.2.2.2) h03 (d mA.1 mB.1)
    (d mA.2.2.1 mB.2.1).symm k13 (d mA.2.2.2 mB.2.1).symm k01.symm
    (d mA.2.2.1 mB.2.2.2) h23 (d mA.2.2.1 mB.1)
    (d mA.2.2.2 mB.2.2.2).symm k03.symm
    (d mA.2.2.2 mB.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_15 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a1 b1, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e12 e02.symm e03 e23.symm e20 e30.symm e31
    (d mA.2.1 mB.2.2.1) h01.symm (d mA.2.1 mB.2.2.2) h12 (d mA.2.1 mB.1) h13 (d mA.2.1 mB.2.1)
    (d mA.1 mB.2.2.1).symm k23 (d mA.2.2.1 mB.2.2.1).symm k02.symm (d mA.2.2.2 mB.2.2.1).symm k12.symm
    (d mA.1 mB.2.2.2) h02 (d mA.1 mB.1) h03 (d mA.1 mB.2.1)
    (d mA.2.2.1 mB.2.2.2).symm k03.symm (d mA.2.2.2 mB.2.2.2).symm k13.symm
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.1)
    (d mA.2.2.2 mB.1).symm k01
    (d mA.2.2.2 mB.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_16 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a1 b2, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e13 e03.symm e01 e21.symm e20 e30.symm e32
    (d mA.2.1 mB.2.2.2) h01.symm (d mA.2.1 mB.2.1) h12 (d mA.2.1 mB.1) h13 (d mA.2.1 mB.2.2.1)
    (d mA.1 mB.2.2.2).symm k13.symm (d mA.2.2.1 mB.2.2.2).symm k03.symm (d mA.2.2.2 mB.2.2.2).symm k23.symm
    (d mA.1 mB.2.1) h02 (d mA.1 mB.1) h03 (d mA.1 mB.2.2.1)
    (d mA.2.2.1 mB.2.1).symm k01.symm (d mA.2.2.2 mB.2.1).symm k12
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.2.1)
    (d mA.2.2.2 mB.1).symm k02
    (d mA.2.2.2 mB.2.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_24 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a2 b0, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e21 e01.symm e02 e12.symm e13 e33.symm e30
    (d mA.2.2.1 mB.2.1) h02.symm (d mA.2.2.1 mB.2.2.1) h12.symm (d mA.2.2.1 mB.2.2.2) h23 (d mA.2.2.1 mB.1)
    (d mA.1 mB.2.1).symm k12 (d mA.2.1 mB.2.1).symm k13 (d mA.2.2.2 mB.2.1).symm k01.symm
    (d mA.1 mB.2.2.1) h01 (d mA.1 mB.2.2.2) h03 (d mA.1 mB.1)
    (d mA.2.1 mB.2.2.1).symm k23 (d mA.2.2.2 mB.2.2.1).symm k02.symm
    (d mA.2.1 mB.2.2.2) h13 (d mA.2.1 mB.1)
    (d mA.2.2.2 mB.2.2.2).symm k03.symm
    (d mA.2.2.2 mB.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_25 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a2 b1, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e20 e30.symm e33 e13.symm e12 e02.symm e01
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.2.2) h12.symm (d mA.2.2.1 mB.2.2.1) h02.symm (d mA.2.2.1 mB.2.1)
    (d mA.2.2.2 mB.1).symm k03 (d mA.2.1 mB.1).symm k02 (d mA.1 mB.1).symm k01
    (d mA.2.2.2 mB.2.2.2) h13.symm (d mA.2.2.2 mB.2.2.1) h03.symm (d mA.2.2.2 mB.2.1)
    (d mA.2.1 mB.2.2.2).symm k23.symm (d mA.1 mB.2.2.2).symm k13.symm
    (d mA.2.1 mB.2.2.1) h01.symm (d mA.2.1 mB.2.1)
    (d mA.1 mB.2.2.1).symm k12.symm
    (d mA.1 mB.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem p4_ham_26 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a2 b2, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e20 e30.symm e31 e01.symm e03 e13.symm e12
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.1) h02.symm (d mA.2.2.1 mB.2.2.2) h12.symm (d mA.2.2.1 mB.2.2.1)
    (d mA.2.2.2 mB.1).symm k01 (d mA.1 mB.1).symm k03 (d mA.2.1 mB.1).symm k02
    (d mA.2.2.2 mB.2.1) h03.symm (d mA.2.2.2 mB.2.2.2) h13.symm (d mA.2.2.2 mB.2.2.1)
    (d mA.1 mB.2.1).symm k13 (d mA.2.1 mB.2.1).symm k12
    (d mA.1 mB.2.2.2) h01 (d mA.1 mB.2.2.1)
    (d mA.2.1 mB.2.2.2).symm k23.symm
    (d mA.2.1 mB.2.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem p4_hamiltonian_path_between {a0 a1 a2 a3 b0 b1 b2 b3 s t : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3)
    (hs : s ∈ ({a0, a1, a2, a3} : Finset V))
    (ht : t ∈ ({b0, b1, b2, b3} : Finset V)) :
    ∃ w : G.Walk s t, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  have swapA : Distinct44 a0 a1 a3 a2 b0 b1 b2 b3 ∧ ContainsK44MinusP4 G a0 a1 a3 a2 b0 b1 b2 b3 := by
    rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
    rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
    exact ⟨⟨h01, h03, h02, h13, h12, h23.symm, k01, k02, k03, k12, k13, k23,
      fun i hi j hj => hab i (by simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢; tauto) j hj⟩,
      ⟨e01, e02, e03, e12, e13, e30, e31, e32, e33, e20, e21, e22, e23⟩⟩
  have swapB : Distinct44 a0 a1 a2 a3 b0 b1 b3 b2 ∧ ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b3 b2 := by
    rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
    rcases he with ⟨e01, e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩
    exact ⟨⟨h01, h02, h03, h12, h13, h23, k01, k03, k02, k13, k12, k23.symm,
      fun i hi j hj => hab i hi j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)⟩,
      ⟨e01, e03, e02, e13, e12, e20, e21, e23, e22, e30, e31, e33, e32⟩⟩
  have swapAB : Distinct44 a0 a1 a3 a2 b0 b1 b3 b2 ∧ ContainsK44MinusP4 G a0 a1 a3 a2 b0 b1 b3 b2 := by
    rcases swapA.1 with ⟨h01, h03, h02, h13, h12, h32, k01, k02, k03, k12, k13, k23, hab⟩
    rcases swapA.2 with ⟨e01, e02, e03, e12, e13, e30, e31, e32, e33, e20, e21, e22, e23⟩
    exact ⟨⟨h01, h03, h02, h13, h12, h32, k01, k03, k02, k13, k12, k23.symm,
      fun i hi j hj => hab i hi j (by simp only [Finset.mem_insert, Finset.mem_singleton] at hj ⊢; tauto)⟩,
      ⟨e01, e03, e02, e13, e12, e30, e31, e33, e32, e20, e21, e23, e22⟩⟩
  have finA : ({a0, a1, a3, a2, b0, b1, b2, b3} : Finset V) = {a0, a1, a2, a3, b0, b1, b2, b3} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have finB : ({a0, a1, a2, a3, b0, b1, b3, b2} : Finset V) = {a0, a1, a2, a3, b0, b1, b2, b3} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have finAB : ({a0, a1, a3, a2, b0, b1, b3, b2} : Finset V) = {a0, a1, a2, a3, b0, b1, b2, b3} := by
    ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl | rfl
  · exact p4_ham_04 G hd he
  · exact p4_ham_05 G hd he
  · exact p4_ham_06 G hd he
  · simpa [finB] using p4_ham_06 G swapB.1 swapB.2
  · exact p4_ham_14 G hd he
  · exact p4_ham_15 G hd he
  · exact p4_ham_16 G hd he
  · simpa [finB] using p4_ham_16 G swapB.1 swapB.2
  · exact p4_ham_24 G hd he
  · exact p4_ham_25 G hd he
  · exact p4_ham_26 G hd he
  · simpa [finB] using p4_ham_26 G swapB.1 swapB.2
  · simpa [finA] using p4_ham_24 G swapA.1 swapA.2
  · simpa [finA] using p4_ham_25 G swapA.1 swapA.2
  · simpa [finA] using p4_ham_26 G swapA.1 swapA.2
  · simpa [finAB] using p4_ham_26 G swapAB.1 swapAB.2

def ContainsQ3 (a0 a1 a2 a3 b0 b1 b2 b3 : V) : Prop :=
  G.Adj a0 b1 ∧ G.Adj a0 b2 ∧ G.Adj a0 b3 ∧
  G.Adj a1 b0 ∧ G.Adj a1 b2 ∧ G.Adj a1 b3 ∧
  G.Adj a2 b0 ∧ G.Adj a2 b1 ∧ G.Adj a2 b3 ∧
  G.Adj a3 b0 ∧ G.Adj a3 b1 ∧ G.Adj a3 b2

theorem q3_ham_05 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a0 b1, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e10, e12, e13, e20, e21, e23, e30, e31, e32⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e02 e12.symm e13 e23.symm e20 e30.symm e31
    (d mA.1 mB.2.2.1) h01 (d mA.1 mB.2.2.2) h02 (d mA.1 mB.1) h03 (d mA.1 mB.2.1)
    (d mA.2.1 mB.2.2.1).symm k23 (d mA.2.2.1 mB.2.2.1).symm k02.symm (d mA.2.2.2 mB.2.2.1).symm k12.symm
    (d mA.2.1 mB.2.2.2) h12 (d mA.2.1 mB.1) h13 (d mA.2.1 mB.2.1)
    (d mA.2.2.1 mB.2.2.2).symm k03.symm (d mA.2.2.2 mB.2.2.2).symm k13.symm
    (d mA.2.2.1 mB.1) h23 (d mA.2.2.1 mB.2.1)
    (d mA.2.2.2 mB.1).symm k01
    (d mA.2.2.2 mB.2.1)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

theorem k44_3p2_ham_37 {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3) :
    ∃ w : G.Walk a3 b3, w.IsPath ∧
      w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e10, e12, e13, e20, e21, e23, e30, e31, e32⟩
  have d := fun {x y} (hx : x ∈ ({a0, a1, a2, a3} : Finset V))
      (hy : y ∈ ({b0, b1, b2, b3} : Finset V)) => hab x hx y hy
  have mA : a0 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a1 ∈ ({a0, a1, a2, a3} : Finset V) ∧
      a2 ∈ ({a0, a1, a2, a3} : Finset V) ∧ a3 ∈ ({a0, a1, a2, a3} : Finset V) := by simp
  have mB : b0 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b1 ∈ ({b0, b1, b2, b3} : Finset V) ∧
      b2 ∈ ({b0, b1, b2, b3} : Finset V) ∧ b3 ∈ ({b0, b1, b2, b3} : Finset V) := by simp

  obtain ⟨w, hw, hs⟩ := mk_eight_path G e30 e10.symm e12 e02.symm e01 e21.symm e23
    (d mA.2.2.2 mB.1) h13.symm (d mA.2.2.2 mB.2.2.1) h03.symm (d mA.2.2.2 mB.2.1) h23.symm (d mA.2.2.2 mB.2.2.2)
    (d mA.2.1 mB.1).symm k02 (d mA.1 mB.1).symm k01 (d mA.2.2.1 mB.1).symm k03
    (d mA.2.1 mB.2.2.1) h01.symm (d mA.2.1 mB.2.1) h12 (d mA.2.1 mB.2.2.2)
    (d mA.1 mB.2.2.1).symm k12.symm (d mA.2.2.1 mB.2.2.1).symm k23
    (d mA.1 mB.2.1) h02 (d mA.1 mB.2.2.2)
    (d mA.2.2.1 mB.2.1).symm k13
    (d mA.2.2.1 mB.2.2.2)
  refine ⟨w, hw, ?_⟩
  rw [hs]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto

private theorem q3_ham_perm {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3)
    (p q r s : Fin 4)
    (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (hfinA : ∀ u : Fin 4, u = p ∨ u = q ∨ u = r ∨ u = s) :
    ∃ w : G.Walk ((![a0, a1, a2, a3] : Fin 4 → V) p) ((![b0, b1, b2, b3] : Fin 4 → V) q),
      w.IsPath ∧ w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  let as : Fin 4 → V := ![a0, a1, a2, a3]
  let bs : Fin 4 → V := ![b0, b1, b2, b3]
  rcases hd with ⟨h01, h02, h03, h12, h13, h23, k01, k02, k03, k12, k13, k23, hab⟩
  rcases he with ⟨e01, e02, e03, e10, e12, e13, e20, e21, e23, e30, e31, e32⟩
  have hA_ne : ∀ u v : Fin 4, u ≠ v → as u ≠ as v := by
    intro u v huv; fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact h01
    · exact h02
    · exact h03
    · exact h01.symm
    · exact absurd rfl huv
    · exact h12
    · exact h13
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl huv
    · exact h23
    · exact h03.symm
    · exact h13.symm
    · exact h23.symm
    · exact absurd rfl huv
  have hB_ne : ∀ u v : Fin 4, u ≠ v → bs u ≠ bs v := by
    intro u v huv; fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact k01
    · exact k02
    · exact k03
    · exact k01.symm
    · exact absurd rfl huv
    · exact k12
    · exact k13
    · exact k02.symm
    · exact k12.symm
    · exact absurd rfl huv
    · exact k23
    · exact k03.symm
    · exact k13.symm
    · exact k23.symm
    · exact absurd rfl huv
  have hQ_adj : ∀ u v : Fin 4, u ≠ v → G.Adj (as u) (bs v) := by
    intro u v huv; fin_cases u <;> fin_cases v
    · exact absurd rfl huv
    · exact e01
    · exact e02
    · exact e03
    · exact e10
    · exact absurd rfl huv
    · exact e12
    · exact e13
    · exact e20
    · exact e21
    · exact absurd rfl huv
    · exact e23
    · exact e30
    · exact e31
    · exact e32
    · exact absurd rfl huv
  have hmemA : ∀ u : Fin 4, as u ∈ ({a0, a1, a2, a3} : Finset V) := by
    intro u; fin_cases u <;> simp [as]
  have hmemB : ∀ u : Fin 4, bs u ∈ ({b0, b1, b2, b3} : Finset V) := by
    intro u; fin_cases u <;> simp [bs]
  have d' : Distinct44 (as p) (as q) (as r) (as s) (bs p) (bs q) (bs r) (bs s) :=
    ⟨hA_ne p q hpq, hA_ne p r hpr, hA_ne p s hps, hA_ne q r hqr, hA_ne q s hqs, hA_ne r s hrs,
     hB_ne p q hpq, hB_ne p r hpr, hB_ne p s hps, hB_ne q r hqr, hB_ne q s hqs, hB_ne r s hrs,
     fun x hx y hy => by
       apply hab x _ y _
       · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
         rcases hx with rfl | rfl | rfl | rfl <;> exact hmemA _
       · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
         rcases hy with rfl | rfl | rfl | rfl <;> exact hmemB _⟩
  have q' : ContainsQ3 G (as p) (as q) (as r) (as s) (bs p) (bs q) (bs r) (bs s) :=
    ⟨hQ_adj p q hpq, hQ_adj p r hpr, hQ_adj p s hps,
     hQ_adj q p hpq.symm, hQ_adj q r hqr, hQ_adj q s hqs,
     hQ_adj r p hpr.symm, hQ_adj r q hqr.symm, hQ_adj r s hrs,
     hQ_adj s p hps.symm, hQ_adj s q hqs.symm, hQ_adj s r hrs.symm⟩
  have f' : ({as p, as q, as r, as s, bs p, bs q, bs r, bs s} : Finset V) =
      {a0, a1, a2, a3, b0, b1, b2, b3} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · have := hmemA p; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemA q; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemA r; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemA s; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemB p; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemB q; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemB r; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
      · have := hmemB s; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · have := hfinA 0; rcases this with h | h | h | h <;> simp [← h, as]
      · have := hfinA 1; rcases this with h | h | h | h <;> simp [← h, as]
      · have := hfinA 2; rcases this with h | h | h | h <;> simp [← h, as]
      · have := hfinA 3; rcases this with h | h | h | h <;> simp [← h, as]
      · have := hfinA 0; rcases this with h | h | h | h <;> simp [← h, bs]
      · have := hfinA 1; rcases this with h | h | h | h <;> simp [← h, bs]
      · have := hfinA 2; rcases this with h | h | h | h <;> simp [← h, bs]
      · have := hfinA 3; rcases this with h | h | h | h <;> simp [← h, bs]
  obtain ⟨w, hw, hs⟩ := q3_ham_05 G d' q'
  exact ⟨w, hw, hs.trans f'⟩

theorem q3_ham_path_of_ne {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3)
    {i j : Fin 4} (hij : i ≠ j) :
    ∃ w : G.Walk ((![a0, a1, a2, a3] : Fin 4 → V) i) ((![b0, b1, b2, b3] : Fin 4 → V) j),
      w.IsPath ∧ w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact q3_ham_perm G hd he 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact absurd rfl hij
  · exact q3_ham_perm G hd he 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact absurd rfl hij
  · exact q3_ham_perm G hd he 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact q3_ham_perm G hd he 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by intro u; fin_cases u <;> simp)
  · exact absurd rfl hij

theorem k44_3p2_ham_path_of_adj {a0 a1 a2 a3 b0 b1 b2 b3 : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3)
    {i j : Fin 4} (hij : i ≠ j ∨ (i = 3 ∧ j = 3)) :
    ∃ w : G.Walk ((![a0, a1, a2, a3] : Fin 4 → V) i) ((![b0, b1, b2, b3] : Fin 4 → V) j),
      w.IsPath ∧ w.support.toFinset = ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) := by
  rcases hij with hne | ⟨rfl, rfl⟩
  · exact q3_ham_path_of_ne G hd he hne
  · exact k44_3p2_ham_37 G hd he

theorem exists_ne_pair_of_card {I J : Finset (Fin 4)}
    (hI : 1 ≤ I.card) (hJ : 2 ≤ J.card) :
    ∃ i ∈ I, ∃ j ∈ J, i ≠ j := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hcard : 1 ≤ (J.erase i).card := by
    have := Finset.card_erase_of_mem (s := J) (a := i)
    by_cases hmem : i ∈ J
    · have := this hmem; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (J.erase i).card)
  exact ⟨i, hi, j, Finset.mem_of_mem_erase hj, (Finset.ne_of_mem_erase hj).symm⟩

theorem absorb_disjoint_path_at_endpoint {u v s t : V} {S : Finset V}
    (q : G.Walk u v) (hq : q.IsPath)
    (w : G.Walk s t) (hw : w.IsPath) (hws : w.support.toFinset = S)
    (hdisj : ∀ z ∈ q.support, z ∉ S)
    (hvt : G.Adj v t) :
    ∃ p : G.Walk u s, p.IsPath ∧ p.support.toFinset = q.support.toFinset ∪ S := by
  let p : G.Walk u s := q.append (SimpleGraph.Walk.cons hvt w.reverse)
  refine ⟨p, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    have hsup : p.support = q.support ++ w.reverse.support := by
      simp [p, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons]
    rw [hsup, List.nodup_append]
    refine ⟨hq.support_nodup, hw.reverse.support_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have hxS : x ∈ S := by
      rw [← hws, List.mem_toFinset]
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy
      exact hy
    exact hdisj x hx hxS
  · ext z
    have hsup : p.support = q.support ++ w.reverse.support := by
      simp [p, SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons]
    simp only [hsup, List.mem_toFinset, List.mem_append, Finset.mem_union,
      SimpleGraph.Walk.support_reverse, List.mem_reverse, ← hws]

theorem has_neighbor_in_indep_four {A : Finset V}
    (hA_card : A.card = 4)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (halpha : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 4)
    {x : V} (hx : x ∉ A) :
    ∃ a ∈ A, G.Adj x a := by
  by_contra hno
  push Not at hno
  have hind' : ∀ u ∈ insert x A, ∀ v ∈ insert x A, ¬ G.Adj u v := by
    intro u hu v hv
    simp only [Finset.mem_insert] at hu hv
    rcases hu with rfl | huA <;> rcases hv with rfl | hvA
    · exact G.loopless.irrefl _
    · exact hno v hvA
    · intro hadj; exact hno u huA hadj.symm
    · exact hA_ind u huA v hvA
  have hle := halpha (insert x A) hind'
  rw [Finset.card_insert_of_notMem hx, hA_card] at hle
  omega

theorem no_isolated_in_B_of_alpha_four {A : Finset V} {b : V}
    (hA_card : A.card = 4)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (halpha : ∀ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 4)
    (hb : b ∉ A) :
    ∃ a ∈ A, G.Adj b a :=
  has_neighbor_in_indep_four G hA_card hA_ind halpha hb

theorem q3_absorb_path_with_cycle_edge {a0 a1 a2 a3 b0 b1 b2 b3 u v : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsQ3 G a0 a1 a2 a3 b0 b1 b2 b3)
    (q : G.Walk u v) (hq : q.IsPath)
    (hdisj : ∀ z ∈ q.support, z ∉ ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V))
    {I J : Finset (Fin 4)}
    (hI_card : 1 ≤ I.card) (hJ_card : 2 ≤ J.card)
    (hIu : ∀ i ∈ I, G.Adj u ((![a0, a1, a2, a3] : Fin 4 → V) i))
    (hJv : ∀ j ∈ J, G.Adj v ((![b0, b1, b2, b3] : Fin 4 → V) j)) :
    ∃ s ∈ ({a0, a1, a2, a3} : Finset V), ∃ p : G.Walk u s, p.IsPath ∧
      p.support.toFinset = q.support.toFinset ∪ ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) ∧
      G.Adj u s := by
  obtain ⟨i, hi, j, hj, hij⟩ := exists_ne_pair_of_card hI_card hJ_card
  obtain ⟨w, hw, hws⟩ := q3_ham_path_of_ne G hd he hij
  obtain ⟨p, hp, hps⟩ := absorb_disjoint_path_at_endpoint G q hq w hw hws hdisj (hJv j hj)
  have hs_mem : (![a0, a1, a2, a3] : Fin 4 → V) i ∈ ({a0, a1, a2, a3} : Finset V) := by
    fin_cases i <;> simp
  exact ⟨(![a0, a1, a2, a3] : Fin 4 → V) i, hs_mem, p, hp, hps, hIu i hi⟩

theorem p4_absorb_path_with_cycle_edge {a0 a1 a2 a3 b0 b1 b2 b3 s t u v : V}
    (hd : Distinct44 a0 a1 a2 a3 b0 b1 b2 b3)
    (he : ContainsK44MinusP4 G a0 a1 a2 a3 b0 b1 b2 b3)
    (hs : s ∈ ({a0, a1, a2, a3} : Finset V))
    (ht : t ∈ ({b0, b1, b2, b3} : Finset V))
    (q : G.Walk u v) (hq : q.IsPath)
    (hdisj : ∀ z ∈ q.support, z ∉ ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V))
    (hus : G.Adj u s) (hvt : G.Adj v t) :
    ∃ p : G.Walk u s, p.IsPath ∧
      p.support.toFinset = q.support.toFinset ∪ ({a0, a1, a2, a3, b0, b1, b2, b3} : Finset V) ∧
      G.Adj u s := by
  obtain ⟨w, hw, hws⟩ := p4_hamiltonian_path_between G hd he hs ht
  obtain ⟨p, hp, hps⟩ := absorb_disjoint_path_at_endpoint G q hq w hw hws hdisj hvt
  exact ⟨p, hp, hps, hus⟩

private theorem isAcyclic_insert_leaf_c {T : Finset V} {x : V}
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

private theorem isAcyclic_indep_pair_inter_le_one {I : Finset V} (x y : V)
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

private theorem k44_six_forest_of_miss_three {A B : Finset V} {x y b0 b1 b2 : V}
    (hcardB : B.card = 4)
    (hdisj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (hindA : ∀ a1 ∈ A, ∀ a2 ∈ A, ¬ G.Adj a1 a2)
    (hindB : ∀ b1 ∈ B, ∀ b2 ∈ B, ¬ G.Adj b1 b2)
    (hxA : x ∈ A) (hyA : y ∈ A) (hxy : x ≠ y)
    (h0B : b0 ∈ B) (h1B : b1 ∈ B) (h2B : b2 ∈ B)
    (h01 : b0 ≠ b1) (h02 : b0 ≠ b2) (h12 : b1 ≠ b2)
    (hxb0 : ¬ G.Adj x b0) (hxb1 : ¬ G.Adj x b1) (hyb2 : ¬ G.Adj y b2) :
    ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ A ∪ B := by
  have hxB : x ∉ B := fun h => hdisj x hxA x h rfl
  have hyB : y ∉ B := fun h => hdisj y hyA y h rfl
  have hsub : ({b0, b1, b2} : Finset V) ⊆ B := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have hc3 : ({b0, b1, b2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hinter : ∀ u ∈ B, ∀ v ∈ B, G.Adj x u → G.Adj y u → G.Adj x v → G.Adj y v → u = v := by
    intro u hu v hv hxu hyu hxv hyv
    have hnot : ∀ w ∈ B, G.Adj x w → G.Adj y w → w ∉ ({b0, b1, b2} : Finset V) := by
      intro w _ hxw hyw hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact hxb0 hxw
      · exact hxb1 hxw
      · exact hyb2 hyw
    have hu' : u ∈ B \ ({b0, b1, b2} : Finset V) := Finset.mem_sdiff.mpr ⟨hu, hnot u hu hxu hyu⟩
    have hv' : v ∈ B \ ({b0, b1, b2} : Finset V) := Finset.mem_sdiff.mpr ⟨hv, hnot v hv hxv hyv⟩
    have hle1 : (B \ ({b0, b1, b2} : Finset V)).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hsub, hcardB, hc3]
    exact Finset.card_le_one.mp hle1 u hu' v hv'
  refine ⟨insert x (insert y B), ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxB]), Finset.card_insert_of_notMem hyB, hcardB]
  · exact isAcyclic_indep_pair_inter_le_one G x y hindB (hindA x hxA y hyA) hinter
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_union] at ht ⊢
    rcases ht with rfl | rfl | h
    · exact Or.inl hxA
    · exact Or.inl hyA
    · exact Or.inr h

private theorem isAcyclic_star_insert {J : Finset V} {x : V}
    (hJi : ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) :
    (G.induce ((insert x J : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  by_cases hxv : (⟨x, Finset.mem_insert_self x J⟩ : (insert x J : Finset V)) ∈ c.support
  · let x' : (insert x J : Finset V) := ⟨x, Finset.mem_insert_self x J⟩
    let c' : (G.induce ((insert x J : Finset V) : Set V)).Walk x' x' := c.rotate x' hxv
    have hc' : c'.IsCycle := hc.rotate hxv
    have hlen' : 3 ≤ c'.length := hc'.three_le_length
    have hlen_s' : c'.support.length = c'.length + 1 := SimpleGraph.Walk.length_support c'
    have htail_len' : c'.support.tail.length = c'.length := by rw [List.length_tail, hlen_s']; omega
    have h1a : G.Adj x (c'.getVert 1).1 := by
      have h := c'.adj_getVert_succ (by omega : 0 < c'.length)
      rw [SimpleGraph.Walk.getVert_zero] at h; exact h
    have h2a : G.Adj (c'.getVert 1).1 (c'.getVert 2).1 := c'.adj_getVert_succ (by omega : 1 < c'.length)
    have h1J : (c'.getVert 1).1 ∈ J :=
      (Finset.mem_insert.mp (c'.getVert 1).2).resolve_left (fun h => G.loopless.irrefl _ (h ▸ h1a))
    have h2ne : (c'.getVert 2).1 ≠ x := by
      intro h
      have hget2 : c'.support.tail[1]'(by omega) = c'.getVert 2 := by
        rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
      have hgetL : c'.support.tail[c'.length - 1]'(by omega) = x' := by
        rw [List.getElem_tail]
        have heq : c'.length - 1 + 1 = c'.length := by omega
        simp only [heq]
        rw [← SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega : c'.length ≤ c'.length),
            SimpleGraph.Walk.getVert_length]
      have hfin : (⟨1, by omega⟩ : Fin c'.support.tail.length) = ⟨c'.length - 1, by omega⟩ :=
        (List.nodup_iff_injective_getElem.mp hc'.support_nodup) (by
          change c'.support.tail[1]'(by omega) = c'.support.tail[c'.length - 1]'(by omega)
          exact hget2.trans ((Subtype.ext h).trans hgetL.symm))
      have hval : (1 : ℕ) = c'.length - 1 := congrArg Fin.val hfin; omega
    have h2J : (c'.getVert 2).1 ∈ J := (Finset.mem_insert.mp (c'.getVert 2).2).resolve_left h2ne
    exact hJi _ h1J _ h2J h2a
  · have h0J : (c.getVert 0).1 ∈ J := (Finset.mem_insert.mp (c.getVert 0).2).resolve_left (fun h =>
      hxv (by
        have : c.getVert 0 = ⟨x, Finset.mem_insert_self x J⟩ := Subtype.ext h
        rw [← this, SimpleGraph.Walk.getVert_zero]; exact c.start_mem_support))
    have h1J : (c.getVert 1).1 ∈ J := (Finset.mem_insert.mp (c.getVert 1).2).resolve_left (fun h =>
      hxv (by
        have : c.getVert 1 = ⟨x, Finset.mem_insert_self x J⟩ := Subtype.ext h
        rw [← this]; exact SimpleGraph.Walk.getVert_mem_support c 1))
    exact hJi _ h0J _ h1J (c.adj_getVert_succ (by omega : 0 < c.length))

theorem k44_no_six_forest_dichotomy {A B : Finset V}
    (hcardA : A.card = 4) (hcardB : B.card = 4)
    (hdisj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (hindA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hindB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ A ∪ B) ∨
    ((∀ a ∈ A, (B.filter (fun b => ¬ G.Adj a b)).card ≤ 1) ∧
     (∀ b ∈ B, (A.filter (fun a => ¬ G.Adj a b)).card ≤ 1)) ∨
    (∃ a0 a1 a2 a3 b0 b1 b2 b3 : V,
      Distinct44 a0 a1 a2 a3 b0 b1 b2 b3 ∧
      (({a0, a1, a2, a3} : Finset V) = A ∧ ({b0, b1, b2, b3} : Finset V) = B ∨
       ({a0, a1, a2, a3} : Finset V) = B ∧ ({b0, b1, b2, b3} : Finset V) = A) ∧
      (∀ x ∈ ({a0, a1, a2, a3} : Finset V), ∀ y ∈ ({b0, b1, b2, b3} : Finset V),
        ¬ (x = a0 ∧ y = b0) → ¬ (x = a1 ∧ y = b0) → ¬ (x = a1 ∧ y = b1) → G.Adj x y)) := by
  classical
  have handle_deg_ge2 : ∀ {P Q : Finset V}, P.card = 4 → Q.card = 4 →
      (∀ x ∈ P, ∀ y ∈ Q, x ≠ y) →
      (∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y) →
      (∀ x ∈ Q, ∀ y ∈ Q, ¬ G.Adj x y) →
      (∃ a1 ∈ P, 2 ≤ (Q.filter (fun b => ¬ G.Adj a1 b)).card) →
      (∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ P ∪ Q) ∨
      (∃ a0 a1 a2 a3 b0 b1 b2 b3 : V,
        Distinct44 a0 a1 a2 a3 b0 b1 b2 b3 ∧
        ({a0, a1, a2, a3} : Finset V) = P ∧ ({b0, b1, b2, b3} : Finset V) = Q ∧
        (∀ x ∈ ({a0, a1, a2, a3} : Finset V), ∀ y ∈ ({b0, b1, b2, b3} : Finset V),
          ¬ (x = a0 ∧ y = b0) → ¬ (x = a1 ∧ y = b0) → ¬ (x = a1 ∧ y = b1) → G.Adj x y)) := by
    intro P Q hP hQ hPQ hiP hiQ ⟨a1, ha1P, hge2⟩
    obtain ⟨b0, hb0f, b1, hb1f, hb01⟩ := Finset.one_lt_card.mp (by omega : 1 < (Q.filter (fun b => ¬ G.Adj a1 b)).card)
    have hb0Q : b0 ∈ Q := (Finset.mem_filter.mp hb0f).1
    have hb1Q : b1 ∈ Q := (Finset.mem_filter.mp hb1f).1
    have ha1b0 : ¬ G.Adj a1 b0 := (Finset.mem_filter.mp hb0f).2
    have ha1b1 : ¬ G.Adj a1 b1 := (Finset.mem_filter.mp hb1f).2

    by_cases h3 : ∃ b2 ∈ Q, b2 ≠ b0 ∧ b2 ≠ b1 ∧ ¬ G.Adj a1 b2
    · obtain ⟨b2, hb2Q, h20, h21, ha1b2⟩ := h3
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1P, hP]; omega : 0 < (P.erase a1).card)
      have hyP : y ∈ P := Finset.mem_of_mem_erase hy
      have hya1 : y ≠ a1 := Finset.ne_of_mem_erase hy
      have hsub : ({b0, b1, b2} : Finset V) ⊆ Q := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have hc3 : ({b0, b1, b2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hb01, h20.symm]),
            Finset.card_insert_of_notMem (by simp [h21.symm]), Finset.card_singleton]
      have hdeg_a1 : ∀ u ∈ insert y Q, ∀ v ∈ insert y Q, G.Adj a1 u → G.Adj a1 v → u = v := by
        intro u hu v hv hau hav
        have hm : ∀ w ∈ insert y Q, G.Adj a1 w → w ∈ Q \ ({b0, b1, b2} : Finset V) := by
          intro w hw haw
          have hwQ : w ∈ Q := (Finset.mem_insert.mp hw).resolve_left (fun h => hiP a1 ha1P y hyP (h ▸ haw))
          refine Finset.mem_sdiff.mpr ⟨hwQ, fun hmem => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact ha1b0 haw
          · exact ha1b1 haw
          · exact ha1b2 haw
        exact Finset.card_le_one.mp (by rw [Finset.card_sdiff_of_subset hsub, hQ, hc3]) u (hm u hu hau) v (hm v hv hav)
      refine Or.inl ⟨insert a1 (insert y Q), ?_, isAcyclic_insert_leaf_c G (isAcyclic_star_insert G hiQ) hdeg_a1, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨hya1.symm, fun h => hPQ a1 ha1P a1 h rfl⟩),
            Finset.card_insert_of_notMem (fun h => hPQ y hyP y h rfl), hQ]
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_union] at ht ⊢
        rcases ht with rfl | rfl | h
        · exact Or.inl ha1P
        · exact Or.inl hyP
        · exact Or.inr h
    push Not at h3

    by_cases hother : ∃ y ∈ P, y ≠ a1 ∧ ∃ b2 ∈ Q, b2 ≠ b0 ∧ b2 ≠ b1 ∧ ¬ G.Adj y b2
    · obtain ⟨y, hyP, hya1, b2, hb2Q, h20, h21, hyb2⟩ := hother
      exact Or.inl (k44_six_forest_of_miss_three G hQ hPQ hiP hiQ ha1P hyP hya1.symm
        hb0Q hb1Q hb2Q hb01 h20.symm h21.symm ha1b0 ha1b1 hyb2)
    push Not at hother
    have hsubQ : ({b0, b1} : Finset V) ⊆ Q := by
      intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
    obtain ⟨b2, b3, hb23, hQrest⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_sdiff_of_subset hsubQ, hQ, Finset.card_pair hb01] : (Q \ {b0, b1}).card = 2)
    have hm_b2 := Finset.mem_sdiff.mp (hQrest.symm ▸ (by simp : b2 ∈ ({b2, b3} : Finset V)))
    have hm_b3 := Finset.mem_sdiff.mp (hQrest.symm ▸ (by simp : b3 ∈ ({b2, b3} : Finset V)))
    have hb2Q : b2 ∈ Q := hm_b2.1; have hb3Q : b3 ∈ Q := hm_b3.1
    have hb20 : b2 ≠ b0 := fun h => hm_b2.2 (by simp [h])
    have hb21 : b2 ≠ b1 := fun h => hm_b2.2 (by simp [h])
    have hb30 : b3 ≠ b0 := fun h => hm_b3.2 (by simp [h])
    have hb31 : b3 ≠ b1 := fun h => hm_b3.2 (by simp [h])

    have peel_pair_six : ∀ {y1 y2 : V}, y1 ∈ P → y2 ∈ P → y1 ≠ a1 → y2 ≠ a1 →
        ¬ G.Adj y1 b0 → ¬ G.Adj y2 b1 →
        ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ P ∪ Q := by
      intro y1 y2 hy1P hy2P h1a h2a h1b0 h2b1
      by_cases h12 : y1 = y2
      · subst h12
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
          have hs : ({a1, y1} : Finset V) ⊆ P := by
            intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
          rw [Finset.card_sdiff_of_subset hs, hP, Finset.card_pair h1a.symm]; omega : 0 < (P \ {a1, y1}).card)
        have hzP : z ∈ P := (Finset.mem_sdiff.mp hz).1
        have hza : z ≠ a1 := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
        have hzy : z ≠ y1 := fun h => (Finset.mem_sdiff.mp hz).2 (by simp [h])
        let T0 : Finset V := {a1, y1, z}
        have hT0i : ∀ u ∈ T0, ∀ v ∈ T0, ¬ G.Adj u v := fun u hu v hv =>
          hiP u (by simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
              v (by simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        have hdb0 : ∀ u ∈ insert b2 T0, ∀ v ∈ insert b2 T0, G.Adj b0 u → G.Adj b0 v → u = v := by
          intro u hu v hv hbu hbv
          have heq : ∀ t ∈ insert b2 T0, G.Adj b0 t → t = z := fun t ht hbt => by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with ht | ht | ht | ht
            · rw [ht] at hbt; exact absurd hbt (hiQ b0 hb0Q b2 hb2Q)
            · rw [ht] at hbt; exact absurd hbt.symm ha1b0
            · rw [ht] at hbt; exact absurd hbt.symm h1b0
            · exact ht
          exact (heq u hu hbu).trans (heq v hv hbv).symm
        have hdb1 : ∀ u ∈ insert b0 (insert b2 T0), ∀ v ∈ insert b0 (insert b2 T0), G.Adj b1 u → G.Adj b1 v → u = v := by
          intro u hu v hv hbu hbv
          have heq : ∀ t ∈ insert b0 (insert b2 T0), G.Adj b1 t → t = z := fun t ht hbt => by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with ht | ht | ht | ht | ht
            · rw [ht] at hbt; exact absurd hbt (hiQ b1 hb1Q b0 hb0Q)
            · rw [ht] at hbt; exact absurd hbt (hiQ b1 hb1Q b2 hb2Q)
            · rw [ht] at hbt; exact absurd hbt.symm ha1b1
            · rw [ht] at hbt; exact absurd hbt.symm h2b1
            · exact ht
          exact (heq u hu hbu).trans (heq v hv hbv).symm
        refine ⟨insert b1 (insert b0 (insert b2 T0)), ?_,
          isAcyclic_insert_leaf_c G (isAcyclic_insert_leaf_c G (isAcyclic_star_insert G hT0i) hdb0) hdb1, ?_⟩
        · have hnb0 : b0 ∉ insert b2 T0 := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hb20.symm, (hPQ a1 ha1P b0 hb0Q).symm, (hPQ y1 hy1P b0 hb0Q).symm, (hPQ z hzP b0 hb0Q).symm⟩
          have hnb1 : b1 ∉ insert b0 (insert b2 T0) := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hb01.symm, hb21.symm, (hPQ a1 ha1P b1 hb1Q).symm, (hPQ y1 hy1P b1 hb1Q).symm, (hPQ z hzP b1 hb1Q).symm⟩
          have hnb2 : b2 ∉ T0 := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(hPQ a1 ha1P b2 hb2Q).symm, (hPQ y1 hy1P b2 hb2Q).symm, (hPQ z hzP b2 hb2Q).symm⟩
          rw [Finset.card_insert_of_notMem hnb1, Finset.card_insert_of_notMem hnb0, Finset.card_insert_of_notMem hnb2,
              Finset.card_insert_of_notMem (by simp [h1a.symm, hza.symm]), Finset.card_insert_of_notMem (by simp [hzy.symm]), Finset.card_singleton]
        · intro t ht; simp only [T0, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr hb1Q
          · exact Or.inr hb0Q
          · exact Or.inr hb2Q
          · exact Or.inl ha1P
          · exact Or.inl hy1P
          · exact Or.inl hzP
      · let T0 : Finset V := {a1, y1, y2}
        have hT0i : ∀ u ∈ T0, ∀ v ∈ T0, ¬ G.Adj u v := fun u hu v hv =>
          hiP u (by simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption)
              v (by simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
        have hdb0 : ∀ u ∈ insert b2 T0, ∀ v ∈ insert b2 T0, G.Adj b0 u → G.Adj b0 v → u = v := by
          intro u hu v hv hbu hbv
          have heq : ∀ t ∈ insert b2 T0, G.Adj b0 t → t = y2 := fun t ht hbt => by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with ht | ht | ht | ht
            · rw [ht] at hbt; exact absurd hbt (hiQ b0 hb0Q b2 hb2Q)
            · rw [ht] at hbt; exact absurd hbt.symm ha1b0
            · rw [ht] at hbt; exact absurd hbt.symm h1b0
            · exact ht
          exact (heq u hu hbu).trans (heq v hv hbv).symm
        have hdb1 : ∀ u ∈ insert b0 (insert b2 T0), ∀ v ∈ insert b0 (insert b2 T0), G.Adj b1 u → G.Adj b1 v → u = v := by
          intro u hu v hv hbu hbv
          have heq : ∀ t ∈ insert b0 (insert b2 T0), G.Adj b1 t → t = y1 := fun t ht hbt => by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with ht | ht | ht | ht | ht
            · rw [ht] at hbt; exact absurd hbt (hiQ b1 hb1Q b0 hb0Q)
            · rw [ht] at hbt; exact absurd hbt (hiQ b1 hb1Q b2 hb2Q)
            · rw [ht] at hbt; exact absurd hbt.symm ha1b1
            · exact ht
            · rw [ht] at hbt; exact absurd hbt.symm h2b1
          exact (heq u hu hbu).trans (heq v hv hbv).symm
        refine ⟨insert b1 (insert b0 (insert b2 T0)), ?_,
          isAcyclic_insert_leaf_c G (isAcyclic_insert_leaf_c G (isAcyclic_star_insert G hT0i) hdb0) hdb1, ?_⟩
        · have hnb0 : b0 ∉ insert b2 T0 := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hb20.symm, (hPQ a1 ha1P b0 hb0Q).symm, (hPQ y1 hy1P b0 hb0Q).symm, (hPQ y2 hy2P b0 hb0Q).symm⟩
          have hnb1 : b1 ∉ insert b0 (insert b2 T0) := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨hb01.symm, hb21.symm, (hPQ a1 ha1P b1 hb1Q).symm, (hPQ y1 hy1P b1 hb1Q).symm, (hPQ y2 hy2P b1 hb1Q).symm⟩
          have hnb2 : b2 ∉ T0 := by
            simp only [T0, Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨(hPQ a1 ha1P b2 hb2Q).symm, (hPQ y1 hy1P b2 hb2Q).symm, (hPQ y2 hy2P b2 hb2Q).symm⟩
          rw [Finset.card_insert_of_notMem hnb1, Finset.card_insert_of_notMem hnb0, Finset.card_insert_of_notMem hnb2,
              Finset.card_insert_of_notMem (by simp [h1a.symm, h2a.symm]), Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
        · intro t ht; simp only [T0, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at ht ⊢
          rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inr hb1Q
          · exact Or.inr hb0Q
          · exact Or.inr hb2Q
          · exact Or.inl ha1P
          · exact Or.inl hy1P
          · exact Or.inl hy2P
    have miss_three_in_P : ∀ {u v y1 y2 : V}, u ∈ Q → v ∈ Q → u ≠ v →
        y1 ∈ P → y2 ∈ P → y1 ≠ a1 → y2 ≠ a1 → y1 ≠ y2 →
        ¬ G.Adj a1 u → ¬ G.Adj y1 u → ¬ G.Adj y2 u →
        ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic ∧ F ⊆ P ∪ Q := by
      intro u v y1 y2 huQ hvQ huv hy1P hy2P h1a h2a h12 hau h1u h2u
      have hsub : ({a1, y1, y2} : Finset V) ⊆ P := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption
      have hc3 : ({a1, y1, y2} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h1a.symm, h2a.symm]),
            Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
      have hdeg_u : ∀ x ∈ insert v P, ∀ y ∈ insert v P, G.Adj u x → G.Adj u y → x = y := by
        intro x hx y hy hux huy
        have hm : ∀ t ∈ insert v P, G.Adj u t → t ∈ P \ ({a1, y1, y2} : Finset V) := by
          intro t ht hut
          have htP : t ∈ P := (Finset.mem_insert.mp ht).resolve_left (fun h => hiQ u huQ v hvQ (h ▸ hut))
          refine Finset.mem_sdiff.mpr ⟨htP, fun hmem => ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hau hut.symm
          · exact h1u hut.symm
          · exact h2u hut.symm
        exact Finset.card_le_one.mp (by rw [Finset.card_sdiff_of_subset hsub, hP, hc3]) x (hm x hx hux) y (hm y hy huy)
      refine ⟨insert u (insert v P), ?_, isAcyclic_insert_leaf_c G (isAcyclic_star_insert G hiP) hdeg_u, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨huv, fun h => hPQ u h u huQ rfl⟩),
            Finset.card_insert_of_notMem (fun h => hPQ v h v hvQ rfl), hP]
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_union] at ht ⊢
        rcases ht with rfl | rfl | h
        · exact Or.inr huQ
        · exact Or.inr hvQ
        · exact Or.inl h
    by_cases hcross : ∃ y1 ∈ P, ∃ y2 ∈ P, y1 ≠ a1 ∧ y2 ≠ a1 ∧ ¬ G.Adj y1 b0 ∧ ¬ G.Adj y2 b1
    · obtain ⟨y1, hy1P, y2, hy2P, h1a, h2a, h1b0, h2b1⟩ := hcross
      exact Or.inl (peel_pair_six hy1P hy2P h1a h2a h1b0 h2b1)
    by_cases hm0 : ∃ y1 ∈ P, ∃ y2 ∈ P, y1 ≠ a1 ∧ y2 ≠ a1 ∧ y1 ≠ y2 ∧ ¬ G.Adj y1 b0 ∧ ¬ G.Adj y2 b0
    · obtain ⟨y1, hy1P, y2, hy2P, h1a, h2a, h12, h1b0, h2b0⟩ := hm0
      exact Or.inl (miss_three_in_P hb0Q hb1Q hb01 hy1P hy2P h1a h2a h12 ha1b0 h1b0 h2b0)
    by_cases hm1 : ∃ y1 ∈ P, ∃ y2 ∈ P, y1 ≠ a1 ∧ y2 ≠ a1 ∧ y1 ≠ y2 ∧ ¬ G.Adj y1 b1 ∧ ¬ G.Adj y2 b1
    · obtain ⟨y1, hy1P, y2, hy2P, h1a, h2a, h12, h1b1, h2b1⟩ := hm1
      exact Or.inl (miss_three_in_P hb1Q hb0Q hb01.symm hy1P hy2P h1a h2a h12 ha1b1 h1b1 h2b1)
    have hQeq01 : ({b0, b1, b2, b3} : Finset V) = Q := by
      apply Finset.eq_of_subset_of_card_le
      · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
      · rw [hQ, Finset.card_insert_of_notMem (by simp [hb01, hb20.symm, hb30.symm]),
            Finset.card_insert_of_notMem (by simp [hb21.symm, hb31.symm]),
            Finset.card_insert_of_notMem (by simp [hb23]), Finset.card_singleton]
    have hQeq10 : ({b1, b0, b2, b3} : Finset V) = Q := by rw [Finset.insert_comm b1 b0, hQeq01]
    have build_p4 : ∀ {a0 c0 c1 : V}, a0 ∈ P → a0 ≠ a1 → c0 ∈ Q → c1 ∈ Q → c0 ≠ c1 →
        c0 ≠ b2 → c0 ≠ b3 → c1 ≠ b2 → c1 ≠ b3 →
        ({c0, c1, b2, b3} : Finset V) = Q →
        (∀ x ∈ P, ∀ y ∈ Q, ¬ (x = a0 ∧ y = c0) → ¬ (x = a1 ∧ y = c0) → ¬ (x = a1 ∧ y = c1) → G.Adj x y) →
        ∃ a0' a1' a2' a3' b0' b1' b2' b3' : V,
          Distinct44 a0' a1' a2' a3' b0' b1' b2' b3' ∧
          ({a0', a1', a2', a3'} : Finset V) = P ∧ ({b0', b1', b2', b3'} : Finset V) = Q ∧
          (∀ x ∈ ({a0', a1', a2', a3'} : Finset V), ∀ y ∈ ({b0', b1', b2', b3'} : Finset V),
            ¬ (x = a0' ∧ y = b0') → ¬ (x = a1' ∧ y = b0') → ¬ (x = a1' ∧ y = b1') → G.Adj x y) := by
      intro a0 c0 c1 ha0P ha01 hc0Q hc1Q hc01 hc02 hc03 hc12 hc13 hQeq hedge
      have hsubP : ({a0, a1} : Finset V) ⊆ P := by
        intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl <;> assumption
      obtain ⟨a2, a3, ha23, hPrest⟩ := Finset.card_eq_two.mp (by rw [Finset.card_sdiff_of_subset hsubP, hP, Finset.card_pair ha01] : (P \ {a0, a1}).card = 2)
      have hm2 := Finset.mem_sdiff.mp (hPrest.symm ▸ (by simp : a2 ∈ ({a2, a3} : Finset V)))
      have hm3 := Finset.mem_sdiff.mp (hPrest.symm ▸ (by simp : a3 ∈ ({a2, a3} : Finset V)))
      have ha2P : a2 ∈ P := hm2.1; have ha3P : a3 ∈ P := hm3.1
      have ha20 : a2 ≠ a0 := fun h => hm2.2 (by simp [h])
      have ha21 : a2 ≠ a1 := fun h => hm2.2 (by simp [h])
      have ha30 : a3 ≠ a0 := fun h => hm3.2 (by simp [h])
      have ha31 : a3 ≠ a1 := fun h => hm3.2 (by simp [h])
      have hPeq : ({a0, a1, a2, a3} : Finset V) = P := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl | rfl <;> assumption
        · rw [hP, Finset.card_insert_of_notMem (by simp [ha01, ha20.symm, ha30.symm]),
              Finset.card_insert_of_notMem (by simp [ha21.symm, ha31.symm]),
              Finset.card_insert_of_notMem (by simp [ha23]), Finset.card_singleton]
      refine ⟨a0, a1, a2, a3, c0, c1, b2, b3,
        ⟨ha01, ha20.symm, ha30.symm, ha21.symm, ha31.symm, ha23,
         hc01, hc02, hc03, hc12, hc13, hb23,
         fun x hx y hy => hPQ x (hPeq ▸ hx) y (hQeq ▸ hy)⟩,
        hPeq, hQeq, fun x hx y hy h1 h2 h3 => hedge x (hPeq ▸ hx) y (hQeq ▸ hy) h1 h2 h3⟩
    by_cases he0 : ∃ a0 ∈ P, a0 ≠ a1 ∧ ¬ G.Adj a0 b0
    · obtain ⟨a0, ha0P, ha01, ha0b0⟩ := he0
      refine Or.inr (build_p4 ha0P ha01 hb0Q hb1Q hb01 hb20.symm hb30.symm hb21.symm hb31.symm hQeq01 (fun x hx y hy h1 h2 h3' => ?_))
      by_cases hxa1 : x = a1
      · subst hxa1; exact h3 y hy (fun h => h2 ⟨rfl, h⟩) (fun h => h3' ⟨rfl, h⟩)
      · by_cases hy0 : y = b0
        · subst hy0; by_contra hna; exact hm0 ⟨a0, ha0P, x, hx, ha01, hxa1, fun h => h1 ⟨h.symm, rfl⟩, ha0b0, hna⟩
        · by_cases hy1 : y = b1
          · subst hy1; by_contra hna; exact hcross ⟨a0, ha0P, x, hx, ha01, hxa1, ha0b0, hna⟩
          · exact hother x hx hxa1 y hy hy0 hy1
    push Not at he0
    by_cases he1 : ∃ a0 ∈ P, a0 ≠ a1 ∧ ¬ G.Adj a0 b1
    · obtain ⟨a0, ha0P, ha01, ha0b1⟩ := he1
      refine Or.inr (build_p4 ha0P ha01 hb1Q hb0Q hb01.symm hb21.symm hb31.symm hb20.symm hb30.symm hQeq10 (fun x hx y hy h1 h2 h3' => ?_))
      by_cases hxa1 : x = a1
      · subst hxa1; exact h3 y hy (fun h => h3' ⟨rfl, h⟩) (fun h => h2 ⟨rfl, h⟩)
      · by_cases hy0 : y = b0
        · subst hy0; exact he0 x hx hxa1
        · by_cases hy1 : y = b1
          · subst hy1; by_contra hna; exact hm1 ⟨a0, ha0P, x, hx, ha01, hxa1, fun h => h1 ⟨h.symm, rfl⟩, ha0b1, hna⟩
          · exact hother x hx hxa1 y hy hy0 hy1
    push Not at he1
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha1P, hP]; omega : 0 < (P.erase a1).card)
    refine Or.inr (build_p4 (Finset.mem_of_mem_erase ha0) (Finset.ne_of_mem_erase ha0) hb0Q hb1Q hb01 hb20.symm hb30.symm hb21.symm hb31.symm hQeq01 (fun x hx y hy h1 h2 h3' => ?_))
    by_cases hxa1 : x = a1
    · subst hxa1; exact h3 y hy (fun h => h2 ⟨rfl, h⟩) (fun h => h3' ⟨rfl, h⟩)
    · by_cases hy0 : y = b0
      · subst hy0; exact he0 x hx hxa1
      · by_cases hy1 : y = b1
        · subst hy1; exact he1 x hx hxa1
        · exact hother x hx hxa1 y hy hy0 hy1
  by_cases hA2 : ∃ a1 ∈ A, 2 ≤ (B.filter (fun b => ¬ G.Adj a1 b)).card
  · rcases handle_deg_ge2 hcardA hcardB hdisj hindA hindB hA2 with hf | ⟨a0, a1, a2, a3, b0, b1, b2, b3, hd, hAe, hBe, he⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inr ⟨a0, a1, a2, a3, b0, b1, b2, b3, hd, Or.inl ⟨hAe, hBe⟩, he⟩)
  by_cases hB2 : ∃ b1 ∈ B, 2 ≤ (A.filter (fun a => ¬ G.Adj a b1)).card
  · have hB2' : ∃ b1 ∈ B, 2 ≤ (A.filter (fun a => ¬ G.Adj b1 a)).card := by
      obtain ⟨b1, hb1, hc⟩ := hB2; refine ⟨b1, hb1, ?_⟩
      convert hc using 2; ext a; simp [SimpleGraph.adj_comm]
    rcases handle_deg_ge2 hcardB hcardA (fun x hx y hy => (hdisj y hy x hx).symm) hindB hindA hB2' with hf | ⟨a0, a1, a2, a3, b0, b1, b2, b3, hd, hBe, hAe, he⟩
    · refine Or.inl ?_; obtain ⟨F, hFc, hFa, hFs⟩ := hf; exact ⟨F, hFc, hFa, by rwa [Finset.union_comm] at hFs⟩
    · exact Or.inr (Or.inr ⟨a0, a1, a2, a3, b0, b1, b2, b3, hd, Or.inr ⟨hBe, hAe⟩, he⟩)
  push Not at hA2 hB2
  refine Or.inr (Or.inl ⟨fun a ha => Nat.lt_succ_iff.mp (hA2 a ha), fun b hb => Nat.lt_succ_iff.mp (hB2 b hb)⟩)

end ForestCoverBipartiteF5Closure
