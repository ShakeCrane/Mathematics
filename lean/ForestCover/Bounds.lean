-- SPDX-License-Identifier: Apache-2.0
import ForestCover.F4
import ForestCover.F5
import ForestCover.Reduction

namespace ForestCover
variable {V : Type} [Fintype V] [DecidableEq V] [Nontrivial V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def p : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
    (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
    ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}

noncomputable def b : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).Colorable 2}

noncomputable def f : ℕ :=
  sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}

theorem cover_gap (hc : G.Connected) (hp : 2 ≤ p G) : p G + 2 ≤ f G := by
  obtain ⟨I, hi, h⟩ := ForestCoverBipartiteF4.pathCover_add_one_le_indep_of_connected G hc hp
  exact (Nat.succ_le_succ h).trans (ForestCoverBipartiteF4.indep_add_one_le_forest G hc hi)

theorem small_excess (hc : G.Connected) (h : b G ≤ f G + 1) :
    p G + b G + 1 ≤ 2 * f G := by
  by_cases hp : 2 ≤ p G
  · have := cover_gap G hc hp
    omega
  · exact ForestCoverBipartiteReduction.forestCoverBipartite_of_p_le_one G
      (p := p G) (by omega)

theorem two_path_obstruction (hc : G.Connected) (hp : p G = 2)
    (h : 2 * f G < p G + b G + 1) :
    ∃ k : ℕ, 4 ≤ k ∧ b G = 2 * k ∧ f G = k + 1 := by
  rw [hp] at h
  obtain ⟨k, hb, hf⟩ := ForestCoverBipartiteReduction.forestCoverBipartite_p_eq_two_obstruction G h
  refine ⟨k, ?_, hb, hf⟩
  change f G = k + 1 at hf
  by_contra! hk
  have hs : p G + b G + 1 ≤ 2 * f G :=
    ForestCoverBipartiteF4.forestCoverBipartite_of_forest_le_four G hc
      (show f G ≤ 4 by omega)
  omega

theorem tight_five (hc : G.Connected) (hf : f G = 5)
    (bad : 2 * f G < p G + b G + 1) :
    (p G = 2 ∧ b G = 8) ∨ (p G = 3 ∧ b G = 7) ∨ (p G = 3 ∧ b G = 8) := by
  have hb : b G + 2 ≤ 2 * f G :=
    ForestCoverBipartiteF4.bipartite_add_two_le_two_mul_forest G hc
  have hp : 2 ≤ p G := by omega
  have := cover_gap G hc hp
  omega

end ForestCover
