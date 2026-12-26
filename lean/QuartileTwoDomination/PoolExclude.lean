module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.Bad1Alter

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.PoolExclude

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom
open WrittenOnTheWall.QuartileTwoDomination.Bad1Alter

set_option maxRecDepth 4096

/-- Bad-event count for an excluded vertex `u ∉ P` with `d` neighbors all inside `P` (`|P| = nP`). -/
def gOut (nP k d : ℕ) : ℕ :=
  Nat.choose (nP - d) k + d * Nat.choose (nP - d) (k - 1)

/-- General hypergeometric pool-exclusion theorem. -/
theorem gamma2_lt_of_pool_exclude
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (nP k a B : ℕ) (hk : 1 ≤ k) (hk_le : k ≤ nP)
    (ha : lowDegCount G = a)
    (hU_sub_H : U ⊆ Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)))
    (hnP : ((Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U).card = nP)
    (hU_nbrs : ∀ u ∈ U, ∀ x : V, G.Adj u x →
      x ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U)
    (hbound :
      (a + k) * Nat.choose nP k +
        ∑ u ∈ U, gOut nP k (G.degree u) +
        ∑ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
          gH nP k (G.degree v - (U.filter (G.Adj v)).card) <
      B * Nat.choose nP k) :
    gamma2 G < B := by
  set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  set H : Finset V := Finset.univ \ L
  set P : Finset V := H \ U
  have hL_card : L.card = a := ha
  have hP_card : P.card = nP := hnP
  set F : Finset (Finset V) := P.powersetCard k
  have hF_card : F.card = Nat.choose nP k := by rw [Finset.card_powersetCard, hP_card]
  have hF_pos : 0 < F.card := by rw [hF_card]; exact Nat.choose_pos hk_le
  let bad : Finset V → Finset V :=
    fun A => (H \ A).filter (fun v => ((L ∪ A).filter (G.Adj v)).card ≤ 1)
  have hLA_card : ∀ A ∈ F, (L ∪ A).card = a + k := by
    intro A hA
    have hAsub : A ⊆ P := (Finset.mem_powersetCard.mp hA).1
    have hdisj : Disjoint L A := Finset.disjoint_left.mpr fun v hvL hvA =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hAsub hvA)).1).2 hvL
    rw [Finset.card_union_of_disjoint hdisj, hL_card, (Finset.mem_powersetCard.mp hA).2]
  have hpointwise : ∀ A ∈ F, gamma2 G ≤ a + k + (bad A).card := by
    intro A hA
    have hdom : IsTwoDom G (L ∪ A ∪ bad A) := by
      intro v hv
      have hvLA : v ∉ L ∪ A := fun h => hv (Finset.mem_union_left _ h)
      have hvL : v ∉ L := fun h => hvLA (Finset.mem_union_left _ h)
      have hvA : v ∉ A := fun h => hvLA (Finset.mem_union_right _ h)
      have hvbad : v ∉ bad A := fun h => hv (Finset.mem_union_right _ h)
      have hge2 : 2 ≤ ((L ∪ A).filter (G.Adj v)).card := by
        by_contra hlt; push Not at hlt
        exact hvbad (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩, hvA⟩, by omega⟩)
      exact le_trans hge2 (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))
    have h1 := gamma2_le_card G hdom
    have h2 : (L ∪ A ∪ bad A).card ≤ (L ∪ A).card + (bad A).card := Finset.card_union_le _ _
    rw [hLA_card A hA] at h2; omega
  have hsum_le : F.card * gamma2 G ≤ (a + k) * F.card + ∑ A ∈ F, (bad A).card := by
    have h1 := Finset.sum_le_sum hpointwise
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
    linarith
  have hdouble :
      ∑ A ∈ F, (bad A).card = ∑ v ∈ H, (F.filter (fun A => v ∈ bad A)).card := by
    calc ∑ A ∈ F, (bad A).card
        = ∑ A ∈ F, ∑ v ∈ H, if v ∈ bad A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [Finset.mem_filter, bad, Finset.mem_sdiff]; tauto
      _ = ∑ v ∈ H, ∑ A ∈ F, if v ∈ bad A then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ H, (F.filter (fun A => v ∈ bad A)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
  have hH_split : H = U ∪ P := (Finset.union_sdiff_of_subset hU_sub_H).symm
  have hUP_disj : Disjoint U P := Finset.disjoint_sdiff
  have hsum_split :
      ∑ v ∈ H, (F.filter (fun A => v ∈ bad A)).card =
      ∑ u ∈ U, (F.filter (fun A => u ∈ bad A)).card +
      ∑ v ∈ P, (F.filter (fun A => v ∈ bad A)).card := by
    rw [hH_split, Finset.sum_union hUP_disj]
  -- Bound for u ∈ U: |{A ∈ F | u ∈ bad A}| ≤ gOut nP k (G.degree u)
  have hU_bound : ∀ u ∈ U, (F.filter (fun A => u ∈ bad A)).card ≤ gOut nP k (G.degree u) := by
    intro u hu
    set NP : Finset V := P.filter (G.Adj u)
    set M : Finset V := P \ NP
    have hNP_eq : NP = G.neighborFinset u := by
      ext x; simp only [NP, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h => h.2, fun hx => ⟨hU_nbrs u hu x hx, hx⟩⟩
    have hNP_card : NP.card = G.degree u := by
      rw [hNP_eq, SimpleGraph.card_neighborFinset_eq_degree]
    have hM_card : M.card = nP - G.degree u := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ P : NP ⊆ P)
      change M.card + NP.card = P.card at h; omega
    have hsubU : F.filter (fun A => u ∈ bad A) ⊆
        M.powersetCard k ∪ NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y)) := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      have hubad := (Finset.mem_filter.mp hA).2
      have hAsubP := (Finset.mem_powersetCard.mp hAF).1
      have hAcard := (Finset.mem_powersetCard.mp hAF).2
      have hle1 : (A ∩ NP).card ≤ 1 := by
        have hsub : A ∩ NP ⊆ (L ∪ A).filter (G.Adj u) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1,
            (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2⟩
        exact le_trans (Finset.card_le_card hsub) (Finset.mem_filter.mp hubad).2
      by_cases h0 : (A ∩ NP).card = 0
      · refine Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨fun x hx =>
          Finset.mem_sdiff.mpr ⟨hAsubP hx, fun hxNP => ?_⟩, hAcard⟩)
        have hpos : 0 < (A ∩ NP).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxNP⟩⟩
        omega
      · have h1 : (A ∩ NP).card = 1 := by omega
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
        have hy_mem : y ∈ A ∩ NP := by rw [hy]; exact Finset.mem_singleton_self y
        have hyA : y ∈ A := (Finset.mem_inter.mp hy_mem).1
        have hyNP : y ∈ NP := (Finset.mem_inter.mp hy_mem).2
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨y, hyNP, Finset.mem_image.mpr ⟨A.erase y, ?_, Finset.insert_erase hyA⟩⟩)
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hyA, hAcard]⟩
        have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
        have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
        refine Finset.mem_sdiff.mpr ⟨hAsubP hxA, fun hxNP => hxy ?_⟩
        have hx_in : x ∈ A ∩ NP := Finset.mem_inter.mpr ⟨hxA, hxNP⟩
        rw [hy] at hx_in; exact Finset.mem_singleton.mp hx_in
    calc (F.filter (fun A => u ∈ bad A)).card
        ≤ (M.powersetCard k ∪ NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card :=
          Finset.card_le_card hsubU
      _ ≤ (M.powersetCard k).card + (NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card :=
          Finset.card_union_le _ _
      _ ≤ (M.powersetCard k).card + ∑ y ∈ NP, ((M.powersetCard (k - 1)).image (insert y)).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ (M.powersetCard k).card + ∑ _y ∈ NP, (M.powersetCard (k - 1)).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
      _ = gOut nP k (G.degree u) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard,
              hM_card, hNP_card]; unfold gOut; ring
  -- Bound for v ∈ P: |{A ∈ F | v ∈ bad A}| ≤ gH nP k (G.degree v - (U.filter (G.Adj v)).card)
  have hP_bound : ∀ v ∈ P,
      (F.filter (fun A => v ∈ bad A)).card ≤ gH nP k (G.degree v - (U.filter (G.Adj v)).card) := by
    intro v hvP
    set NL : Finset V := L.filter (G.Adj v)
    set NU : Finset V := U.filter (G.Adj v)
    set NP : Finset V := (P.erase v).filter (G.Adj v)
    set M : Finset V := (P.erase v) \ NP
    have hPerase_card : (P.erase v).card = nP - 1 := by
      rw [Finset.card_erase_of_mem hvP, hP_card]
    have hdeg_split : G.degree v = NL.card + NU.card + NP.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hdisj1 : Disjoint NL NU := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (hU_sub_H (Finset.mem_filter.mp hx2).1)).2 (Finset.mem_filter.mp hx1).1
      have hdisj2 : Disjoint (NL ∪ NU) NP := Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have hxP : x ∈ P := (Finset.mem_erase.mp (Finset.mem_filter.mp hx2).1).2
        rcases Finset.mem_union.mp hx1 with hxL | hxU
        · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxP).1).2 (Finset.mem_filter.mp hxL).1
        · exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_filter.mp hxU).1
      have hunion : G.neighborFinset v = (NL ∪ NU) ∪ NP := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, NL, NU, NP,
          Finset.mem_filter, Finset.mem_erase, P, H, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hxv
          by_cases hxL : x ∈ L
          · exact Or.inl (Or.inl ⟨hxL, hxv⟩)
          · by_cases hxU : x ∈ U
            · exact Or.inl (Or.inr ⟨hxU, hxv⟩)
            · exact Or.inr ⟨⟨fun h => G.loopless.irrefl v (h ▸ hxv), ⟨hxL, hxU⟩⟩, hxv⟩
        · rintro ((⟨_, hxv⟩ | ⟨_, hxv⟩) | ⟨_, hxv⟩) <;> exact hxv
      rw [hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
    set d' : ℕ := G.degree v - NU.card
    have hd'_eq : d' = NL.card + NP.card := by omega
    have hM_card : M.card = nP - 1 - NP.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (P.erase v) : NP ⊆ P.erase v)
      change M.card + NP.card = (P.erase v).card at h; omega
    have hA_prop : ∀ A ∈ F.filter (fun A => v ∈ bad A),
        A ⊆ P.erase v ∧ A.card = k ∧ NL.card + (A ∩ NP).card ≤ 1 := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      have hvbad := (Finset.mem_filter.mp hA).2
      have hAsubP := (Finset.mem_powersetCard.mp hAF).1
      have hAcard := (Finset.mem_powersetCard.mp hAF).2
      have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvbad).1).2
      have hAsub : A ⊆ P.erase v := fun x hx =>
        Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hx), hAsubP hx⟩
      have hcard1 : ((L ∪ A).filter (G.Adj v)).card ≤ 1 := (Finset.mem_filter.mp hvbad).2
      have hdisj_LN : Disjoint NL (A ∩ NP) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp
          (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).1).2).1).2
          (Finset.mem_filter.mp hx1).1
      have hsub_LA : NL ∪ (A ∩ NP) ⊆ (L ∪ A).filter (G.Adj v) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hx1).1, (Finset.mem_filter.mp hx1).2⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx2).1,
             (Finset.mem_filter.mp (Finset.mem_inter.mp hx2).2).2⟩
      have hle := Finset.card_le_card hsub_LA
      rw [Finset.card_union_of_disjoint hdisj_LN] at hle
      exact ⟨hAsub, hAcard, le_trans hle hcard1⟩
    by_cases hNL2 : 2 ≤ NL.card
    · have hempty : F.filter (fun A => v ∈ bad A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA; have := (hA_prop A hA).2.2; omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · by_cases hNL1 : NL.card = 1
      · have hsubM : F.filter (fun A => v ∈ bad A) ⊆ M.powersetCard k := by
          intro A hA
          obtain ⟨hAsub, hAcard, hsum⟩ := hA_prop A hA
          refine Finset.mem_powersetCard.mpr ⟨fun x hx =>
            Finset.mem_sdiff.mpr ⟨hAsub hx, fun hxNP => ?_⟩, hAcard⟩
          have hpos : 0 < (A ∩ NP).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxNP⟩⟩
          omega
        have hle := Finset.card_le_card hsubM
        rw [Finset.card_powersetCard, hM_card] at hle
        by_cases hd_hi : nP ≤ d'
        · have hNP_le : NP.card ≤ nP - 1 := by
            rw [← hPerase_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hNP_eq : NP.card = nP - 1 := by omega
          rw [hNP_eq] at hle
          have hcz : Nat.choose (nP - 1 - (nP - 1)) k = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [hcz] at hle; exact le_trans hle (Nat.zero_le _)
        · have heq_sub : nP - 1 - NP.card = (nP - 1 - d') + 1 := by omega
          have hk_eq : k = (k - 1).succ := by omega
          have hch : Nat.choose (nP - 1 - NP.card) k =
              Nat.choose (nP - 1 - d') (k - 1) + Nat.choose (nP - 1 - d') k := by
            rw [heq_sub, hk_eq, Nat.choose_succ_succ, ← hk_eq]
          rw [hch] at hle
          have hmul : Nat.choose (nP - 1 - d') (k - 1) ≤ d' * Nat.choose (nP - 1 - d') (k - 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          unfold gH; omega
      · have hNL0 : NL.card = 0 := by omega
        have hNP_eq_d : NP.card = d' := by omega
        have hsubU : F.filter (fun A => v ∈ bad A) ⊆
            M.powersetCard k ∪ NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y)) := by
          intro A hA
          obtain ⟨hAsub, hAcard, hsum⟩ := hA_prop A hA
          by_cases h0 : (A ∩ NP).card = 0
          · refine Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨fun x hx =>
              Finset.mem_sdiff.mpr ⟨hAsub hx, fun hxNP => ?_⟩, hAcard⟩)
            have hpos : 0 < (A ∩ NP).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hx, hxNP⟩⟩
            omega
          · have h1 : (A ∩ NP).card = 1 := by omega
            obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1
            have hy_mem : y ∈ A ∩ NP := by rw [hy]; exact Finset.mem_singleton_self y
            have hyA : y ∈ A := (Finset.mem_inter.mp hy_mem).1
            have hyNP : y ∈ NP := (Finset.mem_inter.mp hy_mem).2
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨y, hyNP, Finset.mem_image.mpr ⟨A.erase y, ?_, Finset.insert_erase hyA⟩⟩)
            refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, by rw [Finset.card_erase_of_mem hyA, hAcard]⟩
            have hxy : x ≠ y := (Finset.mem_erase.mp hx).1
            have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
            refine Finset.mem_sdiff.mpr ⟨hAsub hxA, fun hxNP => hxy ?_⟩
            have hx_in : x ∈ A ∩ NP := Finset.mem_inter.mpr ⟨hxA, hxNP⟩
            rw [hy] at hx_in; exact Finset.mem_singleton.mp hx_in
        calc (F.filter (fun A => v ∈ bad A)).card
            ≤ (M.powersetCard k ∪ NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card :=
              Finset.card_le_card hsubU
          _ ≤ (M.powersetCard k).card + (NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card :=
              Finset.card_union_le _ _
          _ ≤ (M.powersetCard k).card + ∑ y ∈ NP, ((M.powersetCard (k - 1)).image (insert y)).card :=
              Nat.add_le_add_left Finset.card_biUnion_le _
          _ ≤ (M.powersetCard k).card + ∑ _y ∈ NP, (M.powersetCard (k - 1)).card :=
              Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _
          _ = gH nP k d' := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_powersetCard,
                  hM_card, hNP_eq_d]; unfold gH; ring
  have hbad_le : ∑ A ∈ F, (bad A).card ≤
      ∑ u ∈ U, gOut nP k (G.degree u) +
      ∑ v ∈ P, gH nP k (G.degree v - (U.filter (G.Adj v)).card) := by
    rw [hdouble, hsum_split]
    exact Nat.add_le_add (Finset.sum_le_sum hU_bound) (Finset.sum_le_sum hP_bound)
  have hstrict : F.card * gamma2 G < B * F.card := by
    rw [hF_card] at hsum_le ⊢
    omega
  exact Nat.lt_of_mul_lt_mul_left (by rw [mul_comm B F.card] at hstrict; exact hstrict)

end WrittenOnTheWall.QuartileTwoDomination.PoolExclude
