module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Q18A0InfClosed

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HubMisP16

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf

section Helpers

lemma deg_const_le :
    (∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10 ≤ (72151 / 10000 : ℚ) := by
  have hIcc : Finset.Icc 3 9 = {3, 4, 5, 6, 7, 8, 9} := by decide
  rw [hIcc]
  norm_num [hValQ, gOutQ, tailT]

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def lowDegSet (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => G.degree v ≤ 2)

def cleanLowPool (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  (lowPool G).filter (fun u => ∀ w ∈ lowDegSet G, ¬ G.Adj w u)

def coveredByClean (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  (cleanLowPool G).filter (fun u => u ∈ S ∨ ∃ x ∈ S, G.Adj x u)

lemma exists_greedy_hubs_avoiding :
    ∃ S : Finset V,
      Disjoint S (lowDegSet G) ∧
      5 * S.card ≤ (coveredByClean G S).card ∧
      ∀ x : V, x ∉ lowDegSet G → x ∉ S →
        ((cleanLowPool G \ coveredByClean G S).filter (G.Adj x)).card ≤ 4 := by
  have hstep : ∀ k : ℕ, ∀ S : Finset V,
      Disjoint S (lowDegSet G) →
      5 * S.card ≤ (coveredByClean G S).card →
      Fintype.card V - S.card ≤ k →
      ∃ S' : Finset V,
        Disjoint S' (lowDegSet G) ∧
        5 * S'.card ≤ (coveredByClean G S').card ∧
        ∀ x : V, x ∉ lowDegSet G → x ∉ S' →
          ((cleanLowPool G \ coveredByClean G S').filter (G.Adj x)).card ≤ 4 := by
    intro k
    induction k with
    | zero =>
      intro S hdisjS h5 hrem
      refine ⟨S, hdisjS, h5, fun x _ hx => ?_⟩
      have hScard : S.card = Fintype.card V := by
        have := Finset.card_le_univ S; omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S hScard
      exact absurd (hSu ▸ Finset.mem_univ x) hx
    | succ k ih =>
      intro S hdisjS h5 hrem
      by_cases hex : ∃ x : V, x ∉ lowDegSet G ∧ x ∉ S ∧
          5 ≤ ((cleanLowPool G \ coveredByClean G S).filter (G.Adj x)).card
      · obtain ⟨x, hxL, hxS, hx5⟩ := hex
        set newCov := (cleanLowPool G \ coveredByClean G S).filter (G.Adj x)
        have hdisj : Disjoint (coveredByClean G S) newCov := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 hu1
        have hsub : coveredByClean G S ∪ newCov ⊆ coveredByClean G (insert x S) := by
          intro u hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · rcases Finset.mem_filter.mp hu1 with ⟨huL, huS | ⟨y, hyS, hadj⟩⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inl (Finset.mem_insert_of_mem huS)⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inr ⟨y, Finset.mem_insert_of_mem hyS, hadj⟩⟩
          · rcases Finset.mem_filter.mp hu2 with ⟨huDiff, hadj⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huDiff).1,
              Or.inr ⟨x, Finset.mem_insert_self x S, hadj⟩⟩
        have hcard_ge : (coveredByClean G S).card + newCov.card ≤
            (coveredByClean G (insert x S)).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        have hdisjS' : Disjoint (insert x S) (lowDegSet G) :=
          Finset.disjoint_insert_left.mpr ⟨hxL, hdisjS⟩
        have h5' : 5 * (insert x S).card ≤ (coveredByClean G (insert x S)).card := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        have hrem' : Fintype.card V - (insert x S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        exact ih (insert x S) hdisjS' h5' hrem'
      · push Not at hex
        refine ⟨S, hdisjS, h5, fun x hxL hxS => Nat.lt_succ_iff.mp (hex x hxL hxS)⟩
  exact hstep (Fintype.card V) ∅ (Finset.disjoint_empty_left _) (by simp [coveredByClean]) (by simp)

end Helpers

section UniversalBound

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Universal Hub+MIS+Bernoulli(1/6) upper bound on `gamma2 G` for ANY finite simple graph `G`. -/
theorem hub_mis_p16_universal_bound :
    (gamma2 G : ℚ) ≤ (Fintype.card V : ℚ) / 6 + (5 / 6 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
  set n := Fintype.card V
  set m := maxDegMult G
  set L := lowDegSet G
  set U0 := cleanLowPool G
  obtain ⟨S, hdisjSL, h5S, hSmax⟩ := exists_greedy_hubs_avoiding G
  set R := coveredByClean G S
  obtain ⟨U, hUsub, hUind, hUmax⟩ := exists_max_indep G (U0 \ R)
  set Sfull := L ∪ S
  set P := (Finset.univ \ Sfull) \ U
  have hdisjSU : Disjoint Sfull U := by
    rw [Finset.disjoint_left]; intro x hxSf hxU
    have hxDiff := hUsub hxU
    have hxU0 := (Finset.mem_sdiff.mp hxDiff).1
    have hxNotR := (Finset.mem_sdiff.mp hxDiff).2
    rcases Finset.mem_union.mp hxSf with hxL | hxS
    · have h1 : G.degree x ≤ 2 := (Finset.mem_filter.mp hxL).2
      have h2 : 3 ≤ G.degree x := (Finset.mem_filter.mp (Finset.mem_filter.mp hxU0).1).2.1
      omega
    · exact hxNotR (Finset.mem_filter.mpr ⟨hxU0, Or.inl hxS⟩)
  have hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ P := by
    intro u huU x hxN
    have hadj : G.Adj u x := (SimpleGraph.mem_neighborFinset G _ _).mp hxN
    have hxNotU : x ∉ U := fun hxU => hUind u huU x hxU hadj
    have huDiff := hUsub huU
    have huU0 := (Finset.mem_sdiff.mp huDiff).1
    have hxNotSf : x ∉ Sfull := by
      intro hxSf
      rcases Finset.mem_union.mp hxSf with hxL | hxS
      · exact (Finset.mem_filter.mp huU0).2 x hxL (G.symm.symm _ _ hadj)
      · exact (Finset.mem_sdiff.mp huDiff).2
          (Finset.mem_filter.mpr ⟨huU0, Or.inr ⟨x, hxS, G.symm.symm _ _ hadj⟩⟩)
    simp [P, hxNotSf, hxNotU]
  have hUdeg : ∀ u ∈ U, G.degree u ≤ 9 := by
    intro u huU
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hUsub huU)).1).1).2.2
  have he_le4 : ∀ v ∈ P, (U.filter (G.Adj v)).card ≤ 4 := by
    intro v hvP
    have hvNotSf : v ∉ Sfull := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).2
    have hvNotL : v ∉ L := fun h => hvNotSf (Finset.mem_union_left S h)
    have hvNotS : v ∉ S := fun h => hvNotSf (Finset.mem_union_right L h)
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hUsub)) (hSmax v hvNotL hvNotS)
  -- Weighted average over `A ∈ P.powerset`
  have havg_nat : 6 ^ P.card * gamma2 G ≤
      ∑ v : V, ∑ A ∈ P.powerset,
        if v ∈ hubDomSet G Sfull U A then (5 : ℕ) ^ (P.card - A.card) else 0 := by
    calc 6 ^ P.card * gamma2 G
        = (∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card)) * gamma2 G := by
          rw [sum_powerset_weight]
      _ = ∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card) * gamma2 G := Finset.sum_mul _ _ _
      _ ≤ ∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card) * (hubDomSet G Sfull U A).card := by
          refine Finset.sum_le_sum (fun A hA => Nat.mul_le_mul_left _ ?_)
          exact gamma2_le_card G (hubDomSet_isTwoDom G Sfull U A (Finset.mem_powerset.mp hA) hdisjSU)
      _ = ∑ A ∈ P.powerset, ∑ v : V,
            if v ∈ hubDomSet G Sfull U A then (5 : ℕ) ^ (P.card - A.card) else 0 := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 2; ext v; simp
      _ = ∑ v : V, ∑ A ∈ P.powerset,
            if v ∈ hubDomSet G Sfull U A then (5 : ℕ) ^ (P.card - A.card) else 0 := Finset.sum_comm
  have h6P_pos : (0 : ℚ) < (6 : ℚ) ^ P.card := by positivity
  let probD : V → ℚ := fun v =>
    ((∑ A ∈ P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A),
      (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
  have havg_rat : (gamma2 G : ℚ) ≤ ∑ v : V, probD v := by
    have hsum_eq : ∑ v : V, probD v =
        ((∑ v : V, ∑ A ∈ P.powerset,
          if v ∈ hubDomSet G Sfull U A then (5 : ℕ) ^ (P.card - A.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ P.card := by
      rw [← Finset.sum_div]
      congr 1; push_cast
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_filter]
    rw [hsum_eq, le_div_iff₀ h6P_pos, mul_comm]
    exact_mod_cast havg_nat
  -- Charge `chg : V → ℚ` transferring `1/6` from `R \ S` to `S`
  let chg : V → ℚ := fun v =>
    if v ∈ S then (if v ∈ U0 then -(4 / 6 : ℚ) else -(5 / 6 : ℚ))
    else if v ∈ R then (1 / 6 : ℚ) else 0
  have hchg_nonneg : 0 ≤ ∑ v : V, chg v := by
    have hR_split : (R ∩ S).card + (R \ S).card = R.card := by
      have := Finset.card_sdiff_add_card_inter R S; omega
    have hR_inter_S : R ∩ S = S ∩ U0 := by
      ext x; simp only [Finset.mem_inter, R, coveredByClean, Finset.mem_filter]
      exact ⟨fun ⟨⟨hxU0, _⟩, hxS⟩ => ⟨hxS, hxU0⟩, fun ⟨hxS, hxU0⟩ => ⟨⟨hxU0, Or.inl hxS⟩, hxS⟩⟩
    have hS_split : (S ∩ U0).card + (S \ U0).card = S.card := by
      have := Finset.card_sdiff_add_card_inter S U0; omega
    have hcharge_ineq : 5 * (S \ U0).card + 4 * (S ∩ U0).card ≤ (R \ S).card := by
      rw [hR_inter_S] at hR_split; omega
    have hsum_chg : ∑ v : V, chg v =
        ((R \ S).card : ℚ) * (1 / 6 : ℚ) -
        ((S \ U0).card : ℚ) * (5 / 6 : ℚ) -
        ((S ∩ U0).card : ℚ) * (4 / 6 : ℚ) := by
      have h1 : ∑ v : V, chg v =
          (∑ v ∈ S ∩ U0, -(4 / 6 : ℚ)) + (∑ v ∈ S \ U0, -(5 / 6 : ℚ)) +
          (∑ v ∈ R \ S, (1 / 6 : ℚ)) := by
        have hdisj1 : Disjoint (S ∩ U0) (S \ U0) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hdisj2 : Disjoint ((S ∩ U0) ∪ (S \ U0)) (R \ S) := by
          rw [Finset.disjoint_left]; intro x h1 h2
          have hxS : x ∈ S := by
            rcases Finset.mem_union.mp h1 with ha | hb
            · exact (Finset.mem_inter.mp ha).1
            · exact (Finset.mem_sdiff.mp hb).1
          exact (Finset.mem_sdiff.mp h2).2 hxS
        have hsupp : ∀ v : V, v ∉ ((S ∩ U0) ∪ (S \ U0)) ∪ (R \ S) → chg v = 0 := by
          intro v hv
          have hvS : v ∉ S := by
            intro hvS; apply hv; apply Finset.mem_union_left
            by_cases hvU0 : v ∈ U0
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvS, hvU0⟩)
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvS, hvU0⟩)
          have hvR : v ∉ R := fun hvR => hv (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvR, hvS⟩))
          simp [chg, hvS, hvR]
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hsupp v hv),
            Finset.sum_union hdisj2, Finset.sum_union hdisj1]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl (fun v hv => ?_)
            simp [chg, (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2]
          · refine Finset.sum_congr rfl (fun v hv => ?_)
            simp [chg, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2]
        · refine Finset.sum_congr rfl (fun v hv => ?_)
          simp [chg, (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2]
      rw [h1, Finset.sum_const, Finset.sum_const, Finset.sum_const,
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    rw [hsum_chg]
    have hcast : (5 : ℚ) * ((S \ U0).card : ℚ) + (4 : ℚ) * ((S ∩ U0).card : ℚ) ≤
        ((R \ S).card : ℚ) := by exact_mod_cast hcharge_ineq
    linarith
  -- Pointwise bound
  let rhs : V → ℚ := fun v =>
    if G.degree v ≤ 2 then 1 else 1 / 6 + hValQ (G.degree v)
  have hpointwise : ∀ v : V, probD v + chg v ≤ rhs v := by
    intro v
    by_cases hvL : v ∈ L
    · have hdv2 : G.degree v ≤ 2 := (Finset.mem_filter.mp hvL).2
      have hvSf : v ∈ Sfull := Finset.mem_union_left S hvL
      have hvNotS : v ∉ S := Finset.disjoint_right.mp hdisjSL hvL
      have hvNotR : v ∉ R := by
        intro hvR
        have h3 : 3 ≤ G.degree v := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvR).1).1).2.1
        omega
      have hprob1 : probD v = 1 := by
        have hf : P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A) = P.powerset := by
          ext A; simp [hubDomSet, hvSf]
        dsimp only [probD]; rw [hf, sum_powerset_weight]; push_cast
        exact div_self (ne_of_gt h6P_pos)
      simp only [rhs, hdv2, ↓reduceIte, chg, hvNotS, hvNotR, add_zero, hprob1, le_refl]
    · have hdv3 : 3 ≤ G.degree v := by
        by_contra hlt; push Not at hlt
        exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have hnot2 : ¬ G.degree v ≤ 2 := by omega
      simp only [rhs, hnot2, ↓reduceIte]
      by_cases hvS : v ∈ S
      · have hvSf : v ∈ Sfull := Finset.mem_union_right L hvS
        have hprob1 : probD v = 1 := by
          have hf : P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A) = P.powerset := by
            ext A; simp [hubDomSet, hvSf]
          dsimp only [probD]; rw [hf, sum_powerset_weight]; push_cast
          exact div_self (ne_of_gt h6P_pos)
        rw [hprob1]
        by_cases hvU0 : v ∈ U0
        · have hdv9 : G.degree v ≤ 9 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvU0).1).2.2
          simp only [chg, hvS, hvU0, ↓reduceIte, hValQ, hdv9]
          have := sixth_le_hValQ_lo (G.degree v) hdv3 hdv9; linarith
        · simp only [chg, hvS, hvU0, ↓reduceIte]
          have := hValQ_nonneg (G.degree v) hdv3; linarith
      · have hvNotSf : v ∉ Sfull := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hvL h1
          · exact hvS h2
        by_cases hvU : v ∈ U
        · have hvNotR : v ∉ R := (Finset.mem_sdiff.mp (hUsub hvU)).2
          have hvNotP : v ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hvU
          have hprobU : probD v = gOutQ (G.degree v) := by
            have hf : P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A) =
                P.powerset.filter (fun A => v ∈ uBad G Sfull U A) := by
              ext A; simp only [Finset.mem_filter, hubDomSet, Finset.mem_union]
              constructor
              · rintro ⟨hAP, ((hvSf' | hvA) | hvUb) | hvPb⟩
                · exact absurd hvSf' hvNotSf
                · exact absurd (Finset.mem_powerset.mp hAP hvA) hvNotP
                · exact ⟨hAP, hvUb⟩
                · exact absurd (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).1 hvNotP
              · rintro ⟨hAP, hvUb⟩; exact ⟨hAP, Or.inl (Or.inr hvUb)⟩
            dsimp only [probD]; rw [hf]
            exact prob_uBad_eq G Sfull U v hvU (hNuP v hvU)
          have hdv9 : G.degree v ≤ 9 := hUdeg v hvU
          rw [hprobU]
          simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValQ, hdv9]
          linarith
        · -- `v ∈ P`
          have hvP : v ∈ P := by simp [P, hvNotSf, hvU]
          have hprobP : probD v = 1 / 6 +
              ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A),
                (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
            have hf : P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A) =
                P.powerset.filter (fun A => v ∈ A) ∪ P.powerset.filter (fun A => v ∈ pBad G Sfull U A) := by
              ext A; simp only [Finset.mem_filter, Finset.mem_union, hubDomSet]
              constructor
              · rintro ⟨hAP, ((hvSf' | hvA) | hvUb) | hvPb⟩
                · exact absurd hvSf' hvNotSf
                · exact Or.inl ⟨hAP, hvA⟩
                · exact absurd (Finset.mem_filter.mp hvUb).1 hvU
                · exact Or.inr ⟨hAP, hvPb⟩
              · rintro (⟨hAP, hvA⟩ | ⟨hAP, hvPb⟩)
                · exact ⟨hAP, Or.inl (Or.inl (Or.inr hvA))⟩
                · exact ⟨hAP, Or.inr hvPb⟩
            have hdisjAP : Disjoint (P.powerset.filter (fun A => v ∈ A))
                (P.powerset.filter (fun A => v ∈ pBad G Sfull U A)) := by
              rw [Finset.disjoint_left]; intro A h1 h2
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).1).2
                (Finset.mem_filter.mp h1).2
            dsimp only [probD]
            rw [hf, Finset.sum_union hdisjAP, Nat.cast_add, add_div, prob_mem_A_eq P v hvP]
          rw [hprobP]
          set sv := (Sfull.filter (G.Adj v)).card
          set ev := (U.filter (G.Adj v)).card
          set Np := P.filter (G.Adj v)
          have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
          have hev4 : ev ≤ 4 := he_le4 v hvP
          have hdeg_part : sv + ev + Np.card = G.degree v := by
            have hpart : G.neighborFinset v = (Sfull.filter (G.Adj v)) ∪ (U.filter (G.Adj v)) ∪ Np := by
              ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
                Finset.mem_sdiff, Finset.mem_univ, true_and, Np, P]
              constructor
              · intro hadj
                by_cases hxSf : x ∈ Sfull
                · exact Or.inl (Or.inl ⟨hxSf, hadj⟩)
                · by_cases hxU : x ∈ U
                  · exact Or.inl (Or.inr ⟨hxU, hadj⟩)
                  · exact Or.inr ⟨⟨hxSf, hxU⟩, hadj⟩
              · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
            have hd1 : Disjoint (Sfull.filter (G.Adj v)) (U.filter (G.Adj v)) :=
              Finset.disjoint_filter_filter hdisjSU
            have hd2 : Disjoint ((Sfull.filter (G.Adj v)) ∪ (U.filter (G.Adj v))) Np := by
              rw [Finset.disjoint_left]; intro x hx1 hx2
              have hxP := (Finset.mem_filter.mp hx2).1
              rcases Finset.mem_union.mp hx1 with hxSf | hxU
              · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxP).1).2 (Finset.mem_filter.mp hxSf).1
              · exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_filter.mp hxU).1
            change sv + ev + Np.card = (G.neighborFinset v).card
            rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
          by_cases hsv2 : 2 ≤ sv
          · have hemp : P.powerset.filter (fun A => v ∈ pBad G Sfull U A) = ∅ := by
              ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro _ hvPb
              have := (Finset.mem_filter.mp hvPb).2; change sv + _ + _ ≤ 1 at this; omega
            rw [hemp]; simp only [Finset.sum_empty, Nat.cast_zero, zero_div, add_zero]
            by_cases hvR : v ∈ R
            · have hdv9 : G.degree v ≤ 9 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvR).1).1).2.2
              simp only [chg, hvS, hvR, ↓reduceIte, hValQ, hdv9]
              have := sixth_le_hValQ_lo (G.degree v) hdv3 hdv9; linarith
            · simp only [chg, hvS, hvR, ↓reduceIte, add_zero]
              have := hValQ_nonneg (G.degree v) hdv3; linarith
          · by_cases hsv1 : sv = 1
            · have hpbad_le : ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A),
                  (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
                  (if ev = 0 then (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (G.degree v - 1)
                   else (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (G.degree v - 1 - ev) * pGe2Q 8) := by
                by_cases he0 : ev = 0
                · simp only [he0, ↓reduceIte]
                  have hNp_eq : Np.card = G.degree v - 1 := by omega
                  have hsub : P.powerset.filter (fun A => v ∈ pBad G Sfull U A) ⊆
                      P.powerset.filter (fun A => A ∩ insert v Np = ∅) := by
                    intro A hA
                    rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
                    rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hle1⟩
                    have hvA : v ∉ A := (Finset.mem_sdiff.mp hvPA).2
                    have hA0 : (A.filter (G.Adj v)).card = 0 := by change sv + _ + _ ≤ 1 at hle1; omega
                    refine Finset.mem_filter.mpr ⟨hAP, ?_⟩
                    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
                    rintro hxA (rfl | hxNp)
                    · exact hvA hxA
                    · have : x ∈ A.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxA, (Finset.mem_filter.mp hxNp).2⟩
                      rw [Finset.card_eq_zero.mp hA0] at this; exact Finset.notMem_empty x this
                  calc _ ≤ ((∑ A ∈ P.powerset.filter (fun A => A ∩ insert v Np = ∅),
                        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
                        apply div_le_div_of_nonneg_right _ (by positivity)
                        exact_mod_cast Finset.sum_le_sum_of_subset hsub
                    _ = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card :=
                        prob_empty_insert P Np v hvP (Finset.filter_subset _ P) hvNp
                    _ = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (G.degree v - 1) := by rw [hNp_eq]
                · simp only [he0, ↓reduceIte]
                  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (show 0 < (U.filter (G.Adj v)).card by omega)
                  have hNp_eq : Np.card = G.degree v - 1 - ev := by omega
                  have h := prob_pBad_s1_ge1 G Sfull U v hvP hsv1 hNuP hUdeg u0
                    (Finset.mem_filter.mp hu0).1 (Finset.mem_filter.mp hu0).2
                  dsimp only at h
                  rwa [hNp_eq] at h
              by_cases hdv9 : G.degree v ≤ 9
              · have hchg_le : chg v ≤ 1 / 6 := by
                  simp only [chg, hvS, ↓reduceIte]; split_ifs <;> norm_num
                simp only [hValQ, hdv9, ↓reduceIte]
                have hlo := ubS1_le_lo (G.degree v) ev hdv3 hdv9 hev4 (by omega)
                linarith
              · have hvNotR : v ∉ R := fun h => hdv9
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2.2
                simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValQ, hdv9]
                have hhi := ubS1_le_hi (G.degree v) ev (by omega) hev4
                linarith
            · -- `sv = 0`: no neighbor in `L ∪ S`, so `v ∉ R` and `deg v ≤ 9 → v ∈ U0 \ R`
              have hsv0 : sv = 0 := by omega
              have hvNotR : v ∉ R := by
                intro hvR
                rcases (Finset.mem_filter.mp hvR).2 with hvS' | ⟨x, hxS, hadj⟩
                · exact hvS hvS'
                · have : x ∈ Sfull.filter (G.Adj v) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_union_right L hxS, G.symm.symm _ _ hadj⟩
                  rw [Finset.card_eq_zero.mp hsv0] at this; exact Finset.notMem_empty x this
              simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero]
              by_cases hev0 : ev = 0
              · have hdv10 : 10 ≤ G.degree v := by
                  by_contra hlt; push Not at hlt
                  have hvNoL : ∀ w ∈ L, ¬ G.Adj w v := by
                    intro w hwL hadj
                    have : w ∈ Sfull.filter (G.Adj v) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_union_left S hwL, G.symm.symm _ _ hadj⟩
                    rw [Finset.card_eq_zero.mp hsv0] at this; exact Finset.notMem_empty w this
                  have hvU0 : v ∈ U0 := Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdv3, by omega⟩, hvNoL⟩
                  obtain ⟨u, huU, hadj⟩ := hUmax v (Finset.mem_sdiff.mpr ⟨hvU0, hvNotR⟩) hvU
                  have : u ∈ U.filter (G.Adj v) := Finset.mem_filter.mpr ⟨huU, hadj⟩
                  rw [Finset.card_eq_zero.mp hev0] at this; exact Finset.notMem_empty u this
                have hnot9 : ¬ G.degree v ≤ 9 := by omega
                simp only [hValQ, hnot9, ↓reduceIte]
                have hNp_eq : Np.card = G.degree v := by omega
                have hsub : P.powerset.filter (fun A => v ∈ pBad G Sfull U A) ⊆
                    P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1) := by
                  intro A hA
                  rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
                  rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hle1⟩
                  have hANp : A ∩ Np = A.filter (G.Adj v) := by
                    ext x; simp only [Finset.mem_inter, Finset.mem_filter, Np]
                    exact ⟨fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩,
                           fun ⟨hxA, hadj⟩ => ⟨hxA, Finset.mem_powerset.mp hAP hxA, hadj⟩⟩
                  exact Finset.mem_filter.mpr ⟨hAP, (Finset.mem_sdiff.mp hvPA).2, by rw [hANp]; omega⟩
                have hle := calc
                  ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A),
                      (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
                    ≤ ((∑ A ∈ P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1),
                        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
                        apply div_le_div_of_nonneg_right _ (by positivity)
                        exact_mod_cast Finset.sum_le_sum_of_subset hsub
                  _ = (5 / 6 : ℚ) * gOutQ Np.card :=
                        prob_le_one_insert P Np v hvP (Finset.filter_subset _ P) hvNp
                  _ = (5 / 6 : ℚ) * gOutQ (G.degree v) := by rw [hNp_eq]
                linarith
              · have hev1 : 1 ≤ ev := by omega
                have hpb := prob_pBad_s0_ge1 G Sfull U v hvP hsv0 hNuP hUdeg hev1 hev4
                by_cases hdv9 : G.degree v ≤ 9
                · simp only [hValQ, hdv9, ↓reduceIte]
                  have hlo := ubS0_le_lo (G.degree v) ev hdv3 hdv9 hev1 hev4 (by omega)
                  linarith
                · simp only [hValQ, hdv9, ↓reduceIte]
                  have hhi := ubS0_le_hi (G.degree v) ev (by omega) hev1 hev4
                  linarith
  -- Sum over all `v : V`
  have hsum_all : (gamma2 G : ℚ) ≤
      (n : ℚ) / 6 + (5 / 6 : ℚ) * (L.card : ℚ) +
        ∑ v ∈ Finset.univ \ L, hValQ (G.degree v) := by
    have hsplit : ∑ v : V, rhs v =
        (∑ v ∈ L, (1 : ℚ)) + ∑ v ∈ Finset.univ \ L, (1 / 6 + hValQ (G.degree v)) := by
      have hU : Finset.univ = L ∪ (Finset.univ \ L) := (Finset.union_sdiff_of_subset (Finset.subset_univ L)).symm
      conv_lhs => rw [hU]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        simp [rhs, (Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        have hnot2 : ¬ G.degree v ≤ 2 := by
          intro h2; exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        simp [rhs, hnot2]
    have hcard_sdiff : (Finset.univ \ L).card + L.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
      simpa [n] using this
    have hcard_rat : ((Finset.univ \ L).card : ℚ) = (n : ℚ) - (L.card : ℚ) := by
      have : ((Finset.univ \ L).card : ℚ) + (L.card : ℚ) = (n : ℚ) := by exact_mod_cast hcard_sdiff
      linarith
    calc (gamma2 G : ℚ)
        ≤ ∑ v : V, probD v := havg_rat
      _ ≤ (∑ v : V, probD v) + (∑ v : V, chg v) := le_add_of_nonneg_right hchg_nonneg
      _ = ∑ v : V, (probD v + chg v) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ v : V, rhs v := Finset.sum_le_sum (fun v _ => hpointwise v)
      _ = (L.card : ℚ) + ((Finset.univ \ L).card : ℚ) / 6 +
            ∑ v ∈ Finset.univ \ L, hValQ (G.degree v) := by
          rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib,
              Finset.sum_const, nsmul_eq_mul]; ring
      _ = (n : ℚ) / 6 + (5 / 6 : ℚ) * (L.card : ℚ) +
            ∑ v ∈ Finset.univ \ L, hValQ (G.degree v) := by
          rw [hcard_rat]; ring
  set N := max 10 n
  have hdeg_group : ∑ v ∈ Finset.univ \ L, hValQ (G.degree v) ≤
      (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
    have hmaps : ∀ v ∈ Finset.univ \ L, G.degree v ∈ Finset.Ico 3 N := by
      intro v hv
      have h3 : 3 ≤ G.degree v := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      exact Finset.mem_Ico.mpr ⟨h3, lt_of_lt_of_le (G.degree_lt_card_verts v) (le_max_right 10 n)⟩
    have hfiber : ∑ v ∈ Finset.univ \ L, hValQ (G.degree v) =
        ∑ d ∈ Finset.Ico 3 N,
          (((Finset.univ \ L).filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
          Finset.sum_const, nsmul_eq_mul]
    rw [hfiber]
    have hle_m : ∑ d ∈ Finset.Ico 3 N,
        (((Finset.univ \ L).filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d ≤
        (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hValQ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd3 : 3 ≤ d := (Finset.mem_Ico.mp hd).1
      have hcard_le : ((Finset.univ \ L).filter (fun v : V => G.degree v = d)).card ≤ m :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
          (card_filter_deg_eq_le G d)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hValQ_nonneg d hd3)
    have hsplit : ∑ d ∈ Finset.Ico 3 N, hValQ d =
        (∑ d ∈ Finset.Icc 3 9, hValQ d) + ∑ d ∈ Finset.Ico 10 N, (5 / 6 : ℚ) * gOutQ d := by
      have h10N : 10 ≤ N := le_max_left 10 n
      have hIco_eq : Finset.Ico 3 10 = Finset.Icc 3 9 := by decide
      rw [← Finset.sum_Ico_consecutive hValQ (show 3 ≤ 10 by omega) h10N, hIco_eq]
      congr 1
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hnot9 : ¬ d ≤ 9 := by have := (Finset.mem_Ico.mp hd).1; omega
      simp [hValQ, hnot9]
    have htail := sum_hValQ_Ico_le N (le_max_left 10 n)
    have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    calc ∑ d ∈ Finset.Ico 3 N,
          (((Finset.univ \ L).filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d
        ≤ (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hValQ d := hle_m
      _ ≤ (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) hm_nn
  have hLcard : L.card = lowDegCount G := rfl
  rw [hLcard] at hsum_all
  linarith

/-- Master linear-arithmetic closure theorem from `hub_mis_p16_universal_bound`. -/
theorem hub_mis_p16_close_of_ineq
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hineq : (m : ℚ) * ((2 : ℚ) * ((q - 2 : ℕ) : ℚ) / 3 + 72151 / 10000) +
        (3 / 2 : ℚ) * (a : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ))) :
    gamma2 G < m * (q + a) := by
  have hub := hub_mis_p16_universal_bound G
  rw [hm, ha] at hub
  have hconst := deg_const_le
  have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have hn_rat : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
    exact_mod_cast hn
  have hlt_rat : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) := by
    have hmul : (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) ≤
        (m : ℚ) * (72151 / 10000 : ℚ) := mul_le_mul_of_nonneg_left hconst hm_nn
    linarith
  exact_mod_cast hlt_rat

/-- New infinite families closed unconditionally by `hub_mis_p16_close_of_ineq`. -/
def inHubMisP16Inf (q m a : ℕ) : Prop :=
  (18 ≤ q ∧ 2 ≤ m) ∨
  (17 ≤ q ∧ 2 ≤ m ∧ 1 ≤ a) ∨
  (16 ≤ q ∧ 4 ≤ m ∧ 1 ≤ a) ∨
  (15 ≤ q ∧ 13 ≤ m ∧ 1 ≤ a) ∨
  (14 ≤ q ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (14 ≤ q ∧ 2 ≤ m ∧ 5 ≤ a) ∨
  (13 ≤ q ∧ 7 ≤ m ∧ 2 ≤ a) ∨
  (13 ≤ q ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (12 ≤ q ∧ 26 ≤ m ∧ 2 ≤ a) ∨
  (12 ≤ q ∧ 5 ≤ m ∧ 3 ≤ a) ∨
  (11 ≤ q ∧ 6 ≤ m ∧ 3 ≤ a) ∨
  (10 ≤ q ∧ 10 ≤ m ∧ 3 ≤ a)

theorem hub_mis_p16_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inHubMisP16Inf q m a) :
    gamma2 G < m * (q + a) := by
  apply hub_mis_p16_close_of_ineq G q m a hm ha hn
  have hcast : ∀ n : ℕ, 2 ≤ n → ((n - 2 : ℕ) : ℚ) = (n : ℚ) - 2 := by
    intro n hn2; rw [Nat.cast_sub hn2]; norm_num
  unfold inHubMisP16Inf at hinf
  rcases hinf with
    ⟨hq, hm2⟩ | ⟨hq, hm2, ha1⟩ | ⟨hq, hm4, ha1⟩ | ⟨hq, hm13, ha1⟩ |
    ⟨hq, hm4, ha2⟩ | ⟨hq, hm2, ha5⟩ | ⟨hq, hm7, ha2⟩ | ⟨hq, hm4, ha3⟩ |
    ⟨hq, hm26, ha2⟩ | ⟨hq, hm5, ha3⟩ | ⟨hq, hm6, ha3⟩ | ⟨hq, hm10, ha3⟩
  all_goals
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr ‹_ ≤ m›
    try (have ha' := (Nat.cast_le (α := ℚ)).mpr ‹_ ≤ a›)
    push_cast at *
    nlinarith

end UniversalBound

end WrittenOnTheWall.QuartileTwoDomination.HubMisP16
