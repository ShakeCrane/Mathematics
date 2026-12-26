-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.F5K44Hall
import ForestCover.F5K44HallClose
import ForestCover.F5K44NoF6
import ForestCover.F5K44Close

set_option maxHeartbeats 4000000
set_option linter.all false

open Classical
open scoped Classical

namespace ForestCoverBipartiteF5K44Ham

open ForestCoverBipartiteF5K44Hall (EvenIdx OddIdx GoodEdge edgeSet Valid0 D22Valid Q3Valid Ge6Valid)

private lemma card_eq_parts (S : Finset (Fin 8)) :
    S.card = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := by
  have hunion : S ∩ EvenIdx ∪ S ∩ OddIdx = S := by
    ext i; fin_cases i <;> simp [EvenIdx, OddIdx]
  have hdisj : Disjoint (S ∩ EvenIdx) (S ∩ OddIdx) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_inter.mp h1).2
    have h2' := (Finset.mem_inter.mp h2).2
    fin_cases i <;> simp [EvenIdx, OddIdx] at h1' h2'
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_five_ind_contra
    {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    {v1 v2 v3 v4 v5 : V}
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h45 : v4 ≠ v5)
    (a12 : ¬ G.Adj v1 v2) (a13 : ¬ G.Adj v1 v3) (a14 : ¬ G.Adj v1 v4) (a15 : ¬ G.Adj v1 v5)
    (a23 : ¬ G.Adj v2 v3) (a24 : ¬ G.Adj v2 v4) (a25 : ¬ G.Adj v2 v5)
    (a34 : ¬ G.Adj v3 v4) (a35 : ¬ G.Adj v3 v5) (a45 : ¬ G.Adj v4 v5) : False := by
  refine hno5_ind {v1, v2, v3, v4, v5} ?_ ?_
  · simp [Finset.card_insert_of_notMem, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  · intro x hx y hy hadj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy | hy <;>
    rw [hx, hy] at hadj
    all_goals first
      | exact G.loopless.irrefl _ hadj
      | exact a12 hadj | exact a12 hadj.symm
      | exact a13 hadj | exact a13 hadj.symm
      | exact a14 hadj | exact a14 hadj.symm
      | exact a15 hadj | exact a15 hadj.symm
      | exact a23 hadj | exact a23 hadj.symm
      | exact a24 hadj | exact a24 hadj.symm
      | exact a25 hadj | exact a25 hadj.symm
      | exact a34 hadj | exact a34 hadj.symm
      | exact a35 hadj | exact a35 hadj.symm
      | exact a45 hadj | exact a45 hadj.symm

theorem k44_hall_matching_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Fin 8 → V} (hc_inj : Function.Injective c)
    (hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx, ¬ G.Adj (c i) (c j))
    (hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx, ¬ G.Adj (c i) (c j))
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hno6_forest : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic)
    {k : ℕ} (hk : k ≤ 4) (u w : Fin k → V)
    (hu_out : ∀ j : Fin k, ∀ i : Fin 8, u j ≠ c i)
    (hu_ne : ∀ j1 j2 : Fin k, j1 ≠ j2 → u j1 ≠ u j2)
    (hind_u : ∀ j1 j2 : Fin k, j1 ≠ j2 → ¬ G.Adj (u j1) (u j2))
    (hU : ∀ j : Fin k, Valid0 (Finset.univ.filter (fun i : Fin 8 => G.Adj (u j) (c i))))
    (hW : ∀ j : Fin k, Valid0 (Finset.univ.filter (fun i : Fin 8 => G.Adj (w j) (c i)))) :
    ∃ φ : Fin k → Fin 8, Function.Injective φ ∧
      ∀ j : Fin k, φ j ∈ edgeSet
        (Finset.univ.filter (fun i : Fin 8 => G.Adj (u j) (c i)))
        (Finset.univ.filter (fun i : Fin 8 => G.Adj (w j) (c i))) := by
  have his_ind_union_two := fun (U : Finset V) (x y : V) =>
    ForestCoverBipartiteF5K44NoF6.isAcyclic_indep_union_two_nonadj G (U := U) (x := x) (y := y)
  let nb : V → Finset (Fin 8) := fun v => Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))
  let E : Fin k → Finset (Fin 8) := fun j => edgeSet (nb (u j)) (nb (w j))
  have hnot : ∀ (v : V) (z : Fin 8), z ∉ nb v → ¬ G.Adj v (c z) := fun v z hz hadj =>
    hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  have hpair_ge2 : ∀ (P : Finset (Fin 8)), P.card = 4 →
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) →
      ∀ j1 j2 : Fin k, j1 ≠ j2 → 2 ≤ (nb (u j1) ∩ nb (u j2) ∩ P).card := by
    intro P hPcard hPind j1 j2 hne
    by_contra hlt
    have hle1 : (nb (u j1) ∩ nb (u j2) ∩ P).card ≤ 1 := by omega
    have hUind : G.IsIndepSet ((P.image c : Finset V) : Set V) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hPind i hi j hj hadj
    have h1_not : u j1 ∉ P.image c := fun h => by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hu_out j1 i hi.symm
    have h2_not : u j2 ∉ P.image c := fun h => by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hu_out j2 i hi.symm
    have hcard6 : (P.image c ∪ {u j1, u j2} : Finset V).card = 6 := by
      have hdisj : Disjoint (P.image c) {u j1, u j2} := by
        rw [Finset.disjoint_left]; intro z hz hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · exact h1_not hz
        · exact h2_not hz
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hc_inj,
        hPcard, Finset.card_pair (hu_ne j1 j2 hne)]
    refine hno6_forest (P.image c ∪ {u j1, u j2}) hcard6
      (his_ind_union_two (P.image c) (u j1) (u j2) hUind h1_not h2_not (hind_u j1 j2 hne) ?_)
    intro z1 hz1 z2 hz2 a11 a12 a21 a22
    rcases Finset.mem_image.mp hz1 with ⟨i1, hi1, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨i2, hi2, rfl⟩
    have hm1 : i1 ∈ nb (u j1) ∩ nb (u j2) ∩ P := Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a11.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a12.symm⟩⟩, hi1⟩
    have hm2 : i2 ∈ nb (u j1) ∩ nb (u j2) ∩ P := Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a21.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, a22.symm⟩⟩, hi2⟩
    exact congrArg c (Finset.card_le_one.mp hle1 i1 hm1 i2 hm2)
  have hE1 : ∀ j : Fin k, 1 ≤ (E j).card := fun j => ForestCoverBipartiteF5K44Hall.valid0_good_edges_ge_one (hU j) (hW j)
  by_cases hD22_ex : ∃ j0 : Fin k, D22Valid (nb (u j0))
  · obtain ⟨j0, hj0⟩ := hD22_ex
    have hsub_ge6 : ∀ j : Fin k, j ≠ j0 → nb (u j0) ⊆ nb (u j) ∧ Ge6Valid (nb (u j)) :=
      fun j hne => ForestCoverBipartiteF5K44Close.k44_d22_pair_ge6 G hc_inj hc_even hc_odd hno6_forest his_ind_union_two (hu_out j0) (hu_out j) (hu_ne j0 j hne.symm)
        (hind_u j0 j hne.symm) hj0 (hU j)
    refine ForestCoverBipartiteF5K44Hall.exists_inj_of_hall_le_four_exact hk E hE1 ?_ ?_ ?_
    · intro j1 j2 h12
      by_cases h1 : j1 = j0
      · have h2 : j2 ≠ j0 := fun h => h12 (h1.trans h.symm)
        have h3 : 3 ≤ (E j2).card := ForestCoverBipartiteF5K44Hall.ge6_good_edges_ge_three (hsub_ge6 j2 h2).2 (hW j2)
        have hle := Finset.card_le_card (Finset.subset_union_right : E j2 ⊆ E j1 ∪ E j2)
        omega
      · have h3 : 3 ≤ (E j1).card := ForestCoverBipartiteF5K44Hall.ge6_good_edges_ge_three (hsub_ge6 j1 h1).2 (hW j1)
        have hle := Finset.card_le_card (Finset.subset_union_left : E j1 ⊆ E j1 ∪ E j2)
        omega
    · intro j1 j2 j3 h12 h13 h23
      by_cases h1 : j1 = j0
      · have h2 : j2 ≠ j0 := fun h => h12 (h1.trans h.symm)
        have h3 : 3 ≤ (E j2).card := ForestCoverBipartiteF5K44Hall.ge6_good_edges_ge_three (hsub_ge6 j2 h2).2 (hW j2)
        have hle := Finset.card_le_card (show E j2 ⊆ E j1 ∪ E j2 ∪ E j3 by
          intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_right _ ht))
        omega
      · have h3 : 3 ≤ (E j1).card := ForestCoverBipartiteF5K44Hall.ge6_good_edges_ge_three (hsub_ge6 j1 h1).2 (hW j1)
        have hle := Finset.card_le_card (show E j1 ⊆ E j1 ∪ E j2 ∪ E j3 by
          intro t ht; exact Finset.mem_union_left _ (Finset.mem_union_left _ ht))
        omega
    · intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
      by_contra hlt
      have hle3 : (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card ≤ 3 := by omega
      have htriple_contra : ∀ (a b d : Fin k),
          a ≠ j0 → b ≠ j0 → d ≠ j0 → a ≠ b → a ≠ d → b ≠ d →
          E a ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 →
          E b ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 →
          E d ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 → False := by
        intro a b d haj hbj hdj hab had hbd hEa hEb hEd
        obtain ⟨hab_eq, x, _, _, hxa, _, _⟩ :=
          ForestCoverBipartiteF5K44HallClose.ge6_edge3_unique_opp_parity_misses hle3 (hsub_ge6 a haj).2 (hW a) hEa (hsub_ge6 b hbj).2 (hW b) hEb
        obtain ⟨had_eq, _⟩ :=
          ForestCoverBipartiteF5K44HallClose.ge6_edge3_unique_opp_parity_misses hle3 (hsub_ge6 a haj).2 (hW a) hEa (hsub_ge6 d hdj).2 (hW d) hEd
        have hx0 : x ∉ nb (u j0) := fun h => hxa ((hsub_ge6 a haj).1 h)
        have hxb : x ∉ nb (u b) := by rwa [← hab_eq]
        have hxd : x ∉ nb (u d) := by rwa [← had_eq]
        exact card_five_ind_contra G hno5_ind
          (hu_ne j0 a haj.symm) (hu_ne j0 b hbj.symm) (hu_ne j0 d hdj.symm) (hu_out j0 x)
          (hu_ne a b hab) (hu_ne a d had) (hu_out a x)
          (hu_ne b d hbd) (hu_out b x) (hu_out d x)
          (hind_u j0 a haj.symm) (hind_u j0 b hbj.symm) (hind_u j0 d hdj.symm) (hnot _ _ hx0)
          (hind_u a b hab) (hind_u a d had) (hnot _ _ hxa)
          (hind_u b d hbd) (hnot _ _ hxb) (hnot _ _ hxd)
      have hm1 : E j1 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
      have hm2 : E j2 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
      have hm3 : E j3 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
        Finset.mem_union_left _ (Finset.mem_union_right _ ht)
      have hm4 : E j4 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := Finset.subset_union_right
      by_cases h1 : j1 = j0
      · exact htriple_contra j2 j3 j4 (fun h => h12 (h1.trans h.symm))
          (fun h => h13 (h1.trans h.symm)) (fun h => h14 (h1.trans h.symm)) h23 h24 h34 hm2 hm3 hm4
      · by_cases h2 : j2 = j0
        · exact htriple_contra j1 j3 j4 h1 (fun h => h23 (h2.trans h.symm))
            (fun h => h24 (h2.trans h.symm)) h13 h14 h34 hm1 hm3 hm4
        · by_cases h3 : j3 = j0
          · exact htriple_contra j1 j2 j4 h1 h2 (fun h => h34 (h3.trans h.symm))
              h12 h14 h24 hm1 hm2 hm4
          · exact htriple_contra j1 j2 j3 h1 h2 h3 h12 h13 h23 hm1 hm2 hm3
  · by_cases hk1 : k ≤ 1
    · refine ForestCoverBipartiteF5K44Hall.exists_inj_of_hall_le_four_exact hk E hE1 ?_ ?_ ?_
      · intro j1 j2 h12; omega
      · intro j1 j2 j3 h12 _ _; omega
      · intro j1 j2 j3 j4 h12 _ _ _ _ _; omega
    · have hk2 : 2 ≤ k := by omega
      have hQ : ∀ j : Fin k, Q3Valid (nb (u j)) := by
        intro j
        have ⟨j', hne⟩ : ∃ j' : Fin k, j ≠ j' := by
          by_cases h0 : j.val = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        have hE_ge2 : 2 ≤ (nb (u j) ∩ EvenIdx).card :=
          (hpair_ge2 EvenIdx (by decide) hc_even j j' hne).trans
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_left))
        have hO_ge2 : 2 ≤ (nb (u j) ∩ OddIdx).card :=
          (hpair_ge2 OddIdx (by decide) hc_odd j j' hne).trans
            (Finset.card_le_card (Finset.inter_subset_inter_right Finset.inter_subset_left))
        have hne4 : (nb (u j)).card ≠ 4 := fun h4 => by
          have hp := card_eq_parts (nb (u j))
          exact hD22_ex ⟨j, by omega, by omega⟩
        exact ⟨hE_ge2, hO_ge2, by have := card_eq_parts (nb (u j)); omega⟩
      refine ForestCoverBipartiteF5K44Hall.exists_inj_of_hall_le_four_exact hk E hE1 ?_ ?_ ?_
      · intro j1 j2 _
        exact (ForestCoverBipartiteF5K44Hall.q3_good_edges_ge_two (hQ j1) (hW j1)).trans (Finset.card_le_card Finset.subset_union_left)
      · intro j1 j2 j3 h12 h13 h23
        by_contra hlt
        have hle2 : (E j1 ∪ E j2 ∪ E j3).card ≤ 2 := by omega
        have hm1 : E j1 ⊆ E j1 ∪ E j2 ∪ E j3 := fun t ht =>
          Finset.mem_union_left _ (Finset.mem_union_left _ ht)
        have hm2 : E j2 ⊆ E j1 ∪ E j2 ∪ E j3 := fun t ht =>
          Finset.mem_union_left _ (Finset.mem_union_right _ ht)
        have hm3 : E j3 ⊆ E j1 ∪ E j2 ∪ E j3 := Finset.subset_union_right
        obtain ⟨h12_eq, x, y, hxy, hx1, hy1, hpar⟩ :=
          ForestCoverBipartiteF5K44HallClose.q3_p2_unique_same_parity_misses hle2 (hQ j1) (hW j1) hm1 (hQ j2) (hW j2) hm2
        obtain ⟨h13_eq, _⟩ :=
          ForestCoverBipartiteF5K44HallClose.q3_p2_unique_same_parity_misses hle2 (hQ j1) (hW j1) hm1 (hQ j3) (hW j3) hm3
        have hx2 : x ∉ nb (u j2) := by rwa [← h12_eq]
        have hy2 : y ∉ nb (u j2) := by rwa [← h12_eq]
        have hx3 : x ∉ nb (u j3) := by rwa [← h13_eq]
        have hy3 : y ∉ nb (u j3) := by rwa [← h13_eq]
        have hcxy : ¬ G.Adj (c x) (c y) := by
          rcases hpar with ⟨hxE, hyE⟩ | ⟨hxO, hyO⟩
          · exact hc_even x hxE y hyE
          · exact hc_odd x hxO y hyO
        exact card_five_ind_contra G hno5_ind
          (hu_ne j1 j2 h12) (hu_ne j1 j3 h13) (hu_out j1 x) (hu_out j1 y)
          (hu_ne j2 j3 h23) (hu_out j2 x) (hu_out j2 y)
          (hu_out j3 x) (hu_out j3 y) (hc_inj.ne hxy)
          (hind_u j1 j2 h12) (hind_u j1 j3 h13) (hnot _ _ hx1) (hnot _ _ hy1)
          (hind_u j2 j3 h23) (hnot _ _ hx2) (hnot _ _ hy2)
          (hnot _ _ hx3) (hnot _ _ hy3) hcxy
      · intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
        by_contra hlt
        have hle3 : (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card ≤ 3 := by omega
        have hm1 : E j1 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
        have hm2 : E j2 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht))
        have hm3 : E j3 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun t ht =>
          Finset.mem_union_left _ (Finset.mem_union_right _ ht)
        have hm4 : E j4 ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := Finset.subset_union_right
        have hcm_contra : ∀ (x : Fin 8),
            x ∉ nb (u j1) → x ∉ nb (u j2) → x ∉ nb (u j3) → x ∉ nb (u j4) → False :=
          fun x h1 h2 h3 h4 =>
            card_five_ind_contra G hno5_ind
              (hu_ne j1 j2 h12) (hu_ne j1 j3 h13) (hu_ne j1 j4 h14) (hu_out j1 x)
              (hu_ne j2 j3 h23) (hu_ne j2 j4 h24) (hu_out j2 x)
              (hu_ne j3 j4 h34) (hu_out j3 x) (hu_out j4 x)
              (hind_u j1 j2 h12) (hind_u j1 j3 h13) (hind_u j1 j4 h14) (hnot _ _ h1)
              (hind_u j2 j3 h23) (hind_u j2 j4 h24) (hnot _ _ h2)
              (hind_u j3 j4 h34) (hnot _ _ h3) (hnot _ _ h4)
        rcases ForestCoverBipartiteF5K44HallClose.q3_hall4_dichotomy hle3 with ⟨x, hxm⟩ | ⟨x, y, _, hxy_excl, hxy_int⟩
        · exact hcm_contra x (hxm _ _ (hQ j1) (hW j1) hm1) (hxm _ _ (hQ j2) (hW j2) hm2)
            (hxm _ _ (hQ j3) (hW j3) hm3) (hxm _ _ (hQ j4) (hW j4) hm4)
        · have hall_sub : ∀ j : Fin k, j = j1 ∨ j = j2 ∨ j = j3 ∨ j = j4 →
              E j ⊆ E j1 ∪ E j2 ∪ E j3 ∪ E j4 := fun j hj => by
            rcases hj with rfl | rfl | rfl | rfl
            · exact hm1
            · exact hm2
            · exact hm3
            · exact hm4
          by_cases hx_ex : ∃ a : Fin k, (a = j1 ∨ a = j2 ∨ a = j3 ∨ a = j4) ∧ x ∈ nb (u a)
          · by_cases hy_ex : ∃ b : Fin k, (b = j1 ∨ b = j2 ∨ b = j3 ∨ b = j4) ∧ y ∈ nb (u b)
            · obtain ⟨a, ha_in, hxa⟩ := hx_ex
              obtain ⟨b, hb_in, hyb⟩ := hy_ex
              have hab : a ≠ b := fun heq => by
                subst heq
                rcases hxy_excl _ _ (hQ a) (hW a) (hall_sub a ha_in) with h | h
                · exact h hxa
                · exact h hyb
              rcases hxy_int _ _ _ _ (hQ a) (hW a) (hall_sub a ha_in)
                (hQ b) (hW b) (hall_sub b hb_in) hxa hyb with hE | hO
              · exact Nat.not_succ_le_self 1 ((hpair_ge2 EvenIdx (by decide) hc_even a b hab).trans hE)
              · exact Nat.not_succ_le_self 1 ((hpair_ge2 OddIdx (by decide) hc_odd a b hab).trans hO)
            · push Not at hy_ex
              exact hcm_contra y (hy_ex j1 (Or.inl rfl)) (hy_ex j2 (Or.inr (Or.inl rfl)))
                (hy_ex j3 (Or.inr (Or.inr (Or.inl rfl))))
                (hy_ex j4 (Or.inr (Or.inr (Or.inr rfl))))
          · push Not at hx_ex
            exact hcm_contra x (hx_ex j1 (Or.inl rfl)) (hx_ex j2 (Or.inr (Or.inl rfl)))
              (hx_ex j3 (Or.inr (Or.inr (Or.inl rfl))))
              (hx_ex j4 (Or.inr (Or.inr (Or.inr rfl))))

end ForestCoverBipartiteF5K44Ham
