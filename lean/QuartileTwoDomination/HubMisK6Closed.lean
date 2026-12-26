module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Q18A0InfClosed
public import QuartileTwoDomination.HubMisParamClosed

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HubMisK6

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf
open WrittenOnTheWall.QuartileTwoDomination.HubMisParam

section GreedyK6

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma exists_greedy_hubs_avoiding_K6 (D : ℕ) :
    ∃ S : Finset V,
      Disjoint S (lowDegSetP G) ∧
      6 * S.card ≤ (coveredByCleanD G D S).card ∧
      ∀ x : V, x ∉ lowDegSetP G → x ∉ S →
        ((cleanLowPoolD G D \ coveredByCleanD G D S).filter (G.Adj x)).card ≤ 5 := by
  have hstep : ∀ k : ℕ, ∀ S : Finset V,
      Disjoint S (lowDegSetP G) →
      6 * S.card ≤ (coveredByCleanD G D S).card →
      Fintype.card V - S.card ≤ k →
      ∃ S' : Finset V,
        Disjoint S' (lowDegSetP G) ∧
        6 * S'.card ≤ (coveredByCleanD G D S').card ∧
        ∀ x : V, x ∉ lowDegSetP G → x ∉ S' →
          ((cleanLowPoolD G D \ coveredByCleanD G D S').filter (G.Adj x)).card ≤ 5 := by
    intro k
    induction k with
    | zero =>
      intro S hdisjS h6 hrem
      refine ⟨S, hdisjS, h6, fun x _ hx => ?_⟩
      have hScard : S.card = Fintype.card V := by have := Finset.card_le_univ S; omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S hScard
      exact absurd (hSu ▸ Finset.mem_univ x) hx
    | succ k ih =>
      intro S hdisjS h6 hrem
      by_cases hex : ∃ x : V, x ∉ lowDegSetP G ∧ x ∉ S ∧
          6 ≤ ((cleanLowPoolD G D \ coveredByCleanD G D S).filter (G.Adj x)).card
      · obtain ⟨x, hxL, hxS, hx6⟩ := hex
        set newCov := (cleanLowPoolD G D \ coveredByCleanD G D S).filter (G.Adj x)
        have hdisj : Disjoint (coveredByCleanD G D S) newCov := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 hu1
        have hsub : coveredByCleanD G D S ∪ newCov ⊆ coveredByCleanD G D (insert x S) := by
          intro u hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · rcases Finset.mem_filter.mp hu1 with ⟨huL, huS | ⟨y, hyS, hadj⟩⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inl (Finset.mem_insert_of_mem huS)⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inr ⟨y, Finset.mem_insert_of_mem hyS, hadj⟩⟩
          · rcases Finset.mem_filter.mp hu2 with ⟨huDiff, hadj⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huDiff).1,
              Or.inr ⟨x, Finset.mem_insert_self x S, hadj⟩⟩
        have hcard_ge : (coveredByCleanD G D S).card + newCov.card ≤
            (coveredByCleanD G D (insert x S)).card := by
          rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
        have hdisjS' : Disjoint (insert x S) (lowDegSetP G) :=
          Finset.disjoint_insert_left.mpr ⟨hxL, hdisjS⟩
        have h6' : 6 * (insert x S).card ≤ (coveredByCleanD G D (insert x S)).card := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        have hrem' : Fintype.card V - (insert x S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        exact ih (insert x S) hdisjS' h6' hrem'
      · push Not at hex
        refine ⟨S, hdisjS, h6, fun x hxL hxS => Nat.lt_succ_iff.mp (hex x hxL hxS)⟩
  exact hstep (Fintype.card V) ∅ (Finset.disjoint_empty_left _) (by simp [coveredByCleanD]) (by simp)

/-- Universal Hub+MIS+Bernoulli(`p = 33/100, D = 3, K = 6`) degree-sum bound for ANY finite simple graph `G`. -/
theorem hub_mis_k6_p33_D3_sum_bound :
    (gamma2 G : ℚ) ≤ (33 / 100 : ℚ) * (Fintype.card V : ℚ) + (67 / 100 : ℚ) * (lowDegCount G : ℚ) +
      ∑ v ∈ Finset.univ \ lowDegSetP G, hValP (33 / 100) 3 (G.degree v) := by
  set p : ℚ := 33 / 100
  set D : ℕ := 3
  set M : ℚ := 2211 / 10000
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have htri : ∀ t : ℕ, t ≤ D - 1 → (t : ℚ) * (pGe1P p (D - 1 - t) - pGe2P p (D - 1)) ≤ M := by
    intro t ht; interval_cases t <;> unfold pGe1P pGe2P <;> norm_num [p, D, M]
  have hhc : (1 - p) / 6 ≤ gOutP p 3 - p := by unfold gOutP; norm_num [p]
  have hhVal_nn : ∀ d : ℕ, 3 ≤ d → 0 ≤ hValP p D d := by
    intro d hd3; unfold hValP
    by_cases hd3' : d ≤ 3
    · have hdeq : d = 3 := by omega
      subst hdeq; simp only [D, le_refl, ↓reduceIte]; unfold gOutP; norm_num [p]
    · simp only [hd3', ↓reduceIte, D]
      exact mul_nonneg (by linarith) (gOutP_nonneg p hp0' hp1' d)
  have hubS0_lo : ∀ e : ℕ, 1 ≤ e → e ≤ 3 → ubS0P p D M 3 e ≤ gOutP p 3 - p := by
    intro e he1 he3; interval_cases e <;> unfold ubS0P c1CoefP pGe2P gOutP <;> norm_num [p, D, M]
  have hubS1_lo : ∀ e : ℕ, e ≤ 2 → ubS1P p D 3 e + (1 - p) / 6 ≤ gOutP p 3 - p := by
    intro e he2; interval_cases e <;> unfold ubS1P pGe2P gOutP <;> norm_num [p, D]
  have hubS0_hi : ∀ d e : ℕ, 4 ≤ d → 1 ≤ e → e ≤ 5 → e ≤ d →
      ubS0P p D M d e ≤ (1 - p) * gOutP p d := by
    intro d e hd4 he1 he5 hed
    by_cases hde : d = e
    · subst hde
      interval_cases d <;> unfold ubS0P c1CoefP pGe2P gOutP <;> norm_num [p, D, M]
    · unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - p) ^ d = (67 / 100 : ℚ) * (67 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [p, pow_succ']
      have hpow_r : (1 - p) ^ (d - e) = (67 / 100 : ℚ) * (67 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show 1 - p = 67 / 100 by norm_num [p], ← hsub, pow_succ']
      have hpow_rel : (67 / 100 : ℚ) ^ (d - 1) = (67 / 100 : ℚ) ^ e * (67 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (67 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show 1 - p = 67 / 100 by norm_num [p], hpow_rel, hsub_cast]
      have hd4Q : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
      have hdeQ : (e : ℚ) + 1 ≤ (d : ℚ) := by exact_mod_cast (show e + 1 ≤ d by omega)
      have hlin : (67 / 100 : ℚ) * (67 / 100 : ℚ) * c1CoefP (33 / 100) 3 e +
          (67 / 100 : ℚ) * (33 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (33 / 100) 2 + 2211 / 10000) ≤
          (67 / 100 : ℚ) * ((67 / 100 : ℚ) * (67 / 100 : ℚ) ^ e + (d : ℚ) * (33 / 100 : ℚ) * (67 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num at hdeQ ⊢ <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      dsimp only [p, D, M] at *; linarith
  have hubS1_hi : ∀ d e : ℕ, 4 ≤ d → e ≤ 5 → 1 + e ≤ d →
      ubS1P p D d e ≤ (1 - p) * gOutP p d := by
    intro d e hd4 he5 hed
    unfold ubS1P gOutP
    have hpow_d : (1 - p) ^ d = (67 / 100 : ℚ) * (67 / 100 : ℚ) ^ (d - 1) := by
      cases d with | zero => omega | succ k => norm_num [p, pow_succ']
    rw [hpow_d, show 1 - p = 67 / 100 by norm_num [p]]
    by_cases he0 : e = 0
    · subst he0; simp only [↓reduceIte]
      have hpos : (0 : ℚ) ≤ (67 / 100 : ℚ) ^ (d - 1) := by positivity
      have hd_cast : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
      dsimp only [p] at *; nlinarith
    · simp only [he0, ↓reduceIte]
      have hpow_rel : (67 / 100 : ℚ) ^ (d - 1) = (67 / 100 : ℚ) ^ e * (67 / 100 : ℚ) ^ (d - 1 - e) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_rel]
      have hpos : (0 : ℚ) ≤ (67 / 100 : ℚ) ^ (d - 1 - e) := by positivity
      have hd4Q : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
      have hdeQ : (e : ℚ) + 1 ≤ (d : ℚ) := by exact_mod_cast (show e + 1 ≤ d by omega)
      have he1 : 1 ≤ e := by omega
      have hlin : (67 / 100 : ℚ) * pGe2P (33 / 100) 2 ≤
          (67 / 100 : ℚ) * ((67 / 100 : ℚ) * (67 / 100 : ℚ) ^ e + (d : ℚ) * (33 / 100 : ℚ) * (67 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold pGe2P <;> norm_num at hdeQ ⊢ <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      dsimp only [p, D] at *; linarith
  set n := Fintype.card V
  set m := maxDegMult G
  set L := lowDegSetP G
  set U0 := cleanLowPoolD G D
  obtain ⟨S, hdisjSL, h6S, hSmax⟩ := exists_greedy_hubs_avoiding_K6 G D
  set R := coveredByCleanD G D S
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
  have hUdeg : ∀ u ∈ U, G.degree u ≤ D := fun u huU =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hUsub huU)).1).1).2.2
  have he_le5 : ∀ v ∈ P, (U.filter (G.Adj v)).card ≤ 5 := by
    intro v hvP
    have hvNotSf : v ∉ Sfull := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).2
    have hvNotL : v ∉ L := fun h => hvNotSf (Finset.mem_union_left S h)
    have hvNotS : v ∉ S := fun h => hvNotSf (Finset.mem_union_right L h)
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hUsub)) (hSmax v hvNotL hvNotS)
  let probD : V → ℚ := fun v =>
    ∑ A ∈ P.powerset.filter (fun A => v ∈ hubDomSet G Sfull U A), bernW P A p
  have havg_rat : (gamma2 G : ℚ) ≤ ∑ v : V, probD v := by
    calc (gamma2 G : ℚ)
        = (∑ A ∈ P.powerset, bernW P A p) * (gamma2 G : ℚ) := by rw [sum_powerset_bern, one_mul]
      _ = ∑ A ∈ P.powerset, bernW P A p * (gamma2 G : ℚ) := Finset.sum_mul _ _ _
      _ ≤ ∑ A ∈ P.powerset, bernW P A p * ((hubDomSet G Sfull U A).card : ℚ) := by
          refine Finset.sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left ?_ (bernW_nonneg P A p hp0' hp1'))
          exact_mod_cast gamma2_le_card G (hubDomSet_isTwoDom G Sfull U A (Finset.mem_powerset.mp hA) hdisjSU)
      _ = ∑ A ∈ P.powerset, ∑ v : V,
            if v ∈ hubDomSet G Sfull U A then bernW P A p else 0 := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hfeq : Finset.univ.filter (fun v : V => v ∈ hubDomSet G Sfull U A) = hubDomSet G Sfull U A := by
            ext v; simp
          rw [hfeq]
      _ = ∑ v : V, ∑ A ∈ P.powerset,
            if v ∈ hubDomSet G Sfull U A then bernW P A p else 0 := Finset.sum_comm
      _ = ∑ v : V, probD v := by
          refine Finset.sum_congr rfl (fun v _ => ?_); rw [← Finset.sum_filter]
  -- Discharging `chg : V → ℚ` transferring `(1 - p)/6` from `R \ S` to `S`
  let chg : V → ℚ := fun v =>
    if v ∈ S then (if v ∈ U0 then -(5 * (1 - p) / 6) else -(1 - p))
    else if v ∈ R then (1 - p) / 6 else 0
  have hchg_nonneg : 0 ≤ ∑ v : V, chg v := by
    have hR_split : (R ∩ S).card + (R \ S).card = R.card := by
      have := Finset.card_sdiff_add_card_inter R S; omega
    have hR_inter_S : R ∩ S = S ∩ U0 := by
      ext x; simp only [Finset.mem_inter, R, coveredByCleanD, Finset.mem_filter]
      exact ⟨fun ⟨⟨hxU0, _⟩, hxS⟩ => ⟨hxS, hxU0⟩, fun ⟨hxS, hxU0⟩ => ⟨⟨hxU0, Or.inl hxS⟩, hxS⟩⟩
    have hS_split : (S ∩ U0).card + (S \ U0).card = S.card := by
      have := Finset.card_sdiff_add_card_inter S U0; omega
    have hcharge_ineq : 6 * (S \ U0).card + 5 * (S ∩ U0).card ≤ (R \ S).card := by
      rw [hR_inter_S] at hR_split; omega
    have hsum_chg : ∑ v : V, chg v =
        ((R \ S).card : ℚ) * ((1 - p) / 6) -
        ((S \ U0).card : ℚ) * (1 - p) -
        ((S ∩ U0).card : ℚ) * (5 * (1 - p) / 6) := by
      have h1 : ∑ v : V, chg v =
          (∑ v ∈ S ∩ U0, -(5 * (1 - p) / 6)) + (∑ v ∈ S \ U0, -(1 - p)) +
          (∑ v ∈ R \ S, (1 - p) / 6) := by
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
          nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [hsum_chg]
    have hcast : (6 : ℚ) * ((S \ U0).card : ℚ) + (5 : ℚ) * ((S ∩ U0).card : ℚ) ≤
        ((R \ S).card : ℚ) := by exact_mod_cast hcharge_ineq
    nlinarith
  let rhs : V → ℚ := fun v =>
    if G.degree v ≤ 2 then 1 else p + hValP p D (G.degree v)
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
        dsimp only [probD]; rw [hf, sum_powerset_bern]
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
          dsimp only [probD]; rw [hf, sum_powerset_bern]
        rw [hprob1]
        by_cases hvU0 : v ∈ U0
        · have hdv3' : G.degree v ≤ 3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvU0).1).2.2
          have hdeq : G.degree v = 3 := by omega
          simp only [chg, hvS, hvU0, hValP, hdeq, D, le_refl, ↓reduceIte]; linarith
        · simp only [chg, hvS, hvU0, ↓reduceIte]
          have := hhVal_nn (G.degree v) hdv3; linarith
      · have hvNotSf : v ∉ Sfull := by
          intro h; rcases Finset.mem_union.mp h with h1 | h2
          · exact hvL h1
          · exact hvS h2
        by_cases hvU : v ∈ U
        · have hvNotR : v ∉ R := (Finset.mem_sdiff.mp (hUsub hvU)).2
          have hvNotP : v ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hvU
          have hprobU : probD v = gOutP p (G.degree v) := by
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
            exact bern_uBad_eq G Sfull U v hvU (hNuP v hvU) p
          have hdvD : G.degree v ≤ D := hUdeg v hvU
          rw [hprobU]; simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValP, hdvD]; linarith
        · have hvP : v ∈ P := by simp [P, hvNotSf, hvU]
          have hprobP : probD v = p +
              ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A), bernW P A p := by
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
            dsimp only [probD]; rw [hf, Finset.sum_union hdisjAP, bern_mem_A_eq P v hvP p]
          rw [hprobP]
          set sv := (Sfull.filter (G.Adj v)).card
          set ev := (U.filter (G.Adj v)).card
          set Np := P.filter (G.Adj v)
          have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
          have hev5 : ev ≤ 5 := he_le5 v hvP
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
              intro _ hvPb; have := (Finset.mem_filter.mp hvPb).2; change sv + _ + _ ≤ 1 at this; omega
            rw [hemp]; simp only [Finset.sum_empty, add_zero]
            by_cases hvR : v ∈ R
            · have hdv3' : G.degree v ≤ 3 :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvR).1).1).2.2
              have hdeq : G.degree v = 3 := by omega
              simp only [chg, hvS, hvR, hValP, hdeq, D, le_refl, ↓reduceIte]; linarith
            · simp only [chg, hvS, hvR, ↓reduceIte, add_zero]
              have := hhVal_nn (G.degree v) hdv3; linarith
          · by_cases hsv1 : sv = 1
            · have hpbad_le : ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A), bernW P A p ≤
                  ubS1P p D (G.degree v) ev := by
                unfold ubS1P
                by_cases he0 : ev = 0
                · simp only [he0, ↓reduceIte]
                  have hNp_eq : Np.card = G.degree v - 1 := by omega
                  have hsub : P.powerset.filter (fun A => v ∈ pBad G Sfull U A) ⊆
                      P.powerset.filter (fun A => A ∩ insert v Np = ∅) := by
                    intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
                    rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hle1⟩
                    have hvA : v ∉ A := (Finset.mem_sdiff.mp hvPA).2
                    have hA0 : (A.filter (G.Adj v)).card = 0 := by change sv + _ + _ ≤ 1 at hle1; omega
                    refine Finset.mem_filter.mpr ⟨hAP, ?_⟩
                    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and]
                    rintro hxA (rfl | hxNp)
                    · exact hvA hxA
                    · have : x ∈ A.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxA, (Finset.mem_filter.mp hxNp).2⟩
                      rw [Finset.card_eq_zero.mp hA0] at this; exact Finset.notMem_empty x this
                  calc _ ≤ ∑ A ∈ P.powerset.filter (fun A => A ∩ insert v Np = ∅), bernW P A p :=
                        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => bernW_nonneg P A p hp0' hp1')
                    _ = (1 - p) * (1 - p) ^ Np.card :=
                        bern_empty_insert P Np v hvP (Finset.filter_subset _ P) hvNp p
                    _ = (1 - p) * (1 - p) ^ (G.degree v - 1) := by rw [hNp_eq]
                · simp only [he0, ↓reduceIte]
                  obtain ⟨u0, hu0⟩ := Finset.card_pos.mp (show 0 < (U.filter (G.Adj v)).card by omega)
                  have hNp_eq : Np.card = G.degree v - 1 - ev := by omega
                  have h := prob_pBad_s1_ge1_P G p hp0' hp1' D Sfull U v hvP hsv1 hNuP hUdeg u0
                    (Finset.mem_filter.mp hu0).1 (Finset.mem_filter.mp hu0).2
                  dsimp only at h; rwa [hNp_eq] at h
              by_cases hdv3' : G.degree v ≤ 3
              · have hdeq : G.degree v = 3 := by omega
                have hchg_le : chg v ≤ (1 - p) / 6 := by
                  simp only [chg, hvS, ↓reduceIte]; split_ifs <;> linarith
                simp only [hValP, hdeq, D, le_refl, ↓reduceIte] at hpbad_le ⊢
                have hlo := hubS1_lo ev (by omega)
                dsimp only [D] at hlo
                have hstep1 : (∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A), bernW P A p) +
                    chg v ≤ ubS1P p 3 3 ev + (1 - p) / 6 := add_le_add hpbad_le hchg_le
                have hstep2 : (∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A), bernW P A p) +
                    chg v ≤ gOutP p 3 - p := le_trans hstep1 hlo
                linarith [hstep2]
              · have hvNotR : v ∉ R := fun h => hdv3'
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2.2
                simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValP, hdv3', D]
                have hhi := hubS1_hi (G.degree v) ev (by omega) hev5 (by omega)
                linarith
            · have hsv0 : sv = 0 := by omega
              have hvNotR : v ∉ R := by
                intro hvR
                rcases (Finset.mem_filter.mp hvR).2 with hvS' | ⟨x, hxS, hadj⟩
                · exact hvS hvS'
                · have : x ∈ Sfull.filter (G.Adj v) :=
                    Finset.mem_filter.mpr ⟨Finset.mem_union_right L hxS, G.symm.symm _ _ hadj⟩
                  rw [Finset.card_eq_zero.mp hsv0] at this; exact Finset.notMem_empty x this
              simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero]
              by_cases hev0 : ev = 0
              · have hdv4 : 4 ≤ G.degree v := by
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
                have hnot3 : ¬ G.degree v ≤ 3 := by omega
                simp only [hValP, hnot3, ↓reduceIte, D]
                have hNp_eq : Np.card = G.degree v := by omega
                have hsub : P.powerset.filter (fun A => v ∈ pBad G Sfull U A) ⊆
                    P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1) := by
                  intro A hA; rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
                  rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hle1⟩
                  have hANp : A ∩ Np = A.filter (G.Adj v) := by
                    ext x; simp only [Finset.mem_inter, Finset.mem_filter, Np]
                    exact ⟨fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩,
                           fun ⟨hxA, hadj⟩ => ⟨hxA, Finset.mem_powerset.mp hAP hxA, hadj⟩⟩
                  exact Finset.mem_filter.mpr ⟨hAP, (Finset.mem_sdiff.mp hvPA).2, by rw [hANp]; omega⟩
                have hle := calc
                  ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G Sfull U A), bernW P A p
                    ≤ ∑ A ∈ P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1), bernW P A p :=
                        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => bernW_nonneg P A p hp0' hp1')
                  _ = (1 - p) * gOutP p Np.card :=
                        bern_le_one_insert P Np v hvP (Finset.filter_subset _ P) hvNp p
                  _ = (1 - p) * gOutP p (G.degree v) := by rw [hNp_eq]
                linarith
              · have hev1 : 1 ≤ ev := by omega
                have hpb := prob_pBad_s0_ge1_P G p hp0' hp1' D M htri Sfull U v hvP hsv0 hNuP hUdeg hev1
                by_cases hdv3' : G.degree v ≤ 3
                · have hdeq : G.degree v = 3 := by omega
                  simp only [hValP, hdeq, D, le_refl, ↓reduceIte] at hpb ⊢
                  have hlo := hubS0_lo ev hev1 (by omega)
                  linarith
                · simp only [hValP, hdv3', ↓reduceIte, D]
                  have hhi := hubS0_hi (G.degree v) ev (by omega) hev1 hev5 (by omega)
                  linarith
  have hsum_all : (gamma2 G : ℚ) ≤
      p * (n : ℚ) + (1 - p) * (L.card : ℚ) + ∑ v ∈ Finset.univ \ L, hValP p D (G.degree v) := by
    have hsplit : ∑ v : V, rhs v =
        (∑ v ∈ L, (1 : ℚ)) + ∑ v ∈ Finset.univ \ L, (p + hValP p D (G.degree v)) := by
      have hU : Finset.univ = L ∪ (Finset.univ \ L) := (Finset.union_sdiff_of_subset (Finset.subset_univ L)).symm
      conv_lhs => rw [hU]
      rw [Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      · refine Finset.sum_congr rfl (fun v hv => ?_); simp [rhs, (Finset.mem_filter.mp hv).2]
      · refine Finset.sum_congr rfl (fun v hv => ?_)
        have hnot2 : ¬ G.degree v ≤ 2 := fun h2 =>
          (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
        simp [rhs, hnot2]
    have hcard_sdiff : (Finset.univ \ L).card + L.card = n := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L); simpa [n] using this
    have hcard_rat : ((Finset.univ \ L).card : ℚ) = (n : ℚ) - (L.card : ℚ) := by
      have : ((Finset.univ \ L).card : ℚ) + (L.card : ℚ) = (n : ℚ) := by exact_mod_cast hcard_sdiff
      linarith
    calc (gamma2 G : ℚ)
        ≤ ∑ v : V, probD v := havg_rat
      _ ≤ (∑ v : V, probD v) + ∑ v : V, chg v := by linarith
      _ = ∑ v : V, (probD v + chg v) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ v : V, rhs v := Finset.sum_le_sum (fun v _ => hpointwise v)
      _ = (L.card : ℚ) + (((Finset.univ \ L).card : ℚ) * p +
            ∑ v ∈ Finset.univ \ L, hValP p D (G.degree v)) := by
          rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = p * (n : ℚ) + (1 - p) * (L.card : ℚ) +
            ∑ v ∈ Finset.univ \ L, hValP p D (G.degree v) := by rw [hcard_rat]; ring
  have hLcard : L.card = lowDegCount G := rfl
  rw [hLcard] at hsum_all
  dsimp only [p, D, n, L] at hsum_all ⊢
  linarith

/-- Universal Hub+MIS+Bernoulli(`p = 33/100, D = 3, K = 6`) infinite-sum bound for ANY finite simple graph `G`. -/
theorem hub_mis_k6_p33_D3_bound :
    (gamma2 G : ℚ) ≤ (33 / 100 : ℚ) * (Fintype.card V : ℚ) + (67 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (2039477 / 1000000 : ℚ) := by
  set p : ℚ := 33 / 100
  set D : ℕ := 3
  set n := Fintype.card V
  set m := maxDegMult G
  set L := lowDegSetP G
  have hp0 : 0 < p := by norm_num [p]
  have hp1 : p < 1 := by norm_num [p]
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hhVal_nn : ∀ d : ℕ, 3 ≤ d → 0 ≤ hValP p D d := by
    intro d hd
    by_cases hle : d ≤ 3
    · have hdeq : d = 3 := by omega
      subst hdeq; simp only [hValP, D, le_refl, ↓reduceIte]; unfold gOutP; norm_num [p]
    · simp only [hValP, D, hle, ↓reduceIte]
      exact mul_nonneg (by linarith) (gOutP_nonneg p hp0' hp1' d)
  have hsum_all := hub_mis_k6_p33_D3_sum_bound G
  have hfiber : ∑ v ∈ Finset.univ \ L, hValP p D (G.degree v) ≤
      (m : ℚ) * ((gOutP p 3 - p) + tailTP p 4) := by
    set N := max 4 n
    have hmaps : ∀ v ∈ Finset.univ \ L, G.degree v ∈ Finset.Ico 3 N := by
      intro v hv
      have hdv3 : 3 ≤ G.degree v := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      exact Finset.mem_Ico.mpr ⟨hdv3, lt_of_lt_of_le (G.degree_lt_card_verts v) (le_max_right _ _)⟩
    have hgroup : ∑ v ∈ Finset.univ \ L, hValP p D (G.degree v) =
        ∑ d ∈ Finset.Ico 3 N, ((Finset.univ \ L).filter (fun v => G.degree v = d)).card * hValP p D d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have hcongr : ∑ v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), hValP p D (G.degree v) =
          ∑ _v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), hValP p D d :=
        Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    have hle_m : ∑ d ∈ Finset.Ico 3 N,
        (((Finset.univ \ L).filter (fun v => G.degree v = d)).card : ℚ) * hValP p D d ≤
        (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hValP p D d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd3 : 3 ≤ d := (Finset.mem_Ico.mp hd).1
      have hcard_le : ((Finset.univ \ L).filter (fun v => G.degree v = d)).card ≤ m :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
          (card_filter_deg_eq_le G d)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hhVal_nn d hd3)
    have hsplit_Ico : Finset.Ico 3 N = {3} ∪ Finset.Ico 4 N := by
      ext d; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      have h4N : 4 ≤ N := le_max_left _ _; omega
    have hdisj_Ico : Disjoint ({3} : Finset ℕ) (Finset.Ico 4 N) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rw [Finset.mem_singleton] at h1; have := (Finset.mem_Ico.mp h2).1; omega
    have hsum_Ico_le : ∑ d ∈ Finset.Ico 3 N, hValP p D d ≤ (gOutP p 3 - p) + tailTP p 4 := by
      rw [hsplit_Ico, Finset.sum_union hdisj_Ico, Finset.sum_singleton]
      have h3v : hValP p D 3 = gOutP p 3 - p := by simp [hValP, D]
      rw [h3v]
      have := sum_hValP_Ico_le p hp0 hp1 3 N (by omega) (le_max_left _ _)
      linarith
    exact le_trans hle_m (mul_le_mul_of_nonneg_left hsum_Ico_le (Nat.cast_nonneg m))
  have hC : (gOutP p 3 - p) + tailTP p 4 ≤ (2039477 / 1000000 : ℚ) := by
    unfold gOutP tailTP; norm_num [p]
  have hm_nn : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  dsimp only [p, D, n, m, L] at *
  nlinarith

private lemma gOutP_succ_le (p : ℚ) (hp1 : p ≤ 1) (d : ℕ) (hd : 1 ≤ d) :
    gOutP p (d + 1) ≤ gOutP p d := by
  unfold gOutP
  have hsub : d + 1 - 1 = d := by omega
  rw [hsub]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hpow : (1 - p) ^ (k + 1) = (1 - p) * (1 - p) ^ k := by ring
  have hpow2 : (1 - p) ^ (k + 1 + 1) = (1 - p) ^ 2 * (1 - p) ^ k := by ring
  have hk_sub : k + 1 - 1 = k := by omega
  rw [hk_sub, hpow2, hpow]
  have hnn : 0 ≤ ((k + 1 : ℕ) : ℚ) * p ^ 2 * (1 - p) ^ k := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have hid : ((1 - p) * (1 - p) ^ k + ((k + 1 : ℕ) : ℚ) * p * (1 - p) ^ k) -
      ((1 - p) ^ 2 * (1 - p) ^ k + ((k + 1 + 1 : ℕ) : ℚ) * p * ((1 - p) * (1 - p) ^ k)) =
      ((k + 1 : ℕ) : ℚ) * p ^ 2 * (1 - p) ^ k := by push_cast; ring
  linarith

private lemma hValP_p33_D3_le_15 (d : ℕ) (hd : 15 ≤ d) :
    hValP (33 / 100) 3 d ≤ (14276 / 1000000 : ℚ) := by
  have hle : gOutP (33 / 100) d ≤ gOutP (33 / 100) 15 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    induction k with
    | zero => simp
    | succ k ih =>
      exact le_trans (gOutP_succ_le (33 / 100) (by norm_num) (15 + k) (by omega)) (ih (by omega))
  have hnot3 : ¬ d ≤ 3 := by omega
  simp only [hValP, hnot3, ↓reduceIte]
  have h15 : (1 - (33 / 100 : ℚ)) * gOutP (33 / 100) 15 ≤ (14276 / 1000000 : ℚ) := by
    unfold gOutP; norm_num
  have hmul : (1 - (33 / 100 : ℚ)) * gOutP (33 / 100) d ≤ (1 - (33 / 100 : ℚ)) * gOutP (33 / 100) 15 :=
    mul_le_mul_of_nonneg_left hle (by norm_num)
  linarith

/-- Finite-pivot (`d = 15`) Hub+MIS+Bernoulli(`p = 33/100, D = 3, K = 6`) bound for ANY finite simple graph `G`.
Reduces the sufficient threshold for q = 5, a ≥ 1 from `m ≥ 3805` down to `m ≥ 43` and `q = 5, a ≥ 3` down to `m ≥ 3`. -/
theorem hub_mis_k6_p33_D3_fin15_bound :
    (gamma2 G : ℚ) ≤
      (344276 / 1000000 : ℚ) * (Fintype.card V : ℚ) +
      (655724 / 1000000 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (1821260 / 1000000 : ℚ) := by
  set H : ℚ := 14276 / 1000000
  set L := lowDegSetP G
  set A := Finset.univ \ L
  set A1 := A.filter (fun v => G.degree v < 15)
  set A2 := A.filter (fun v => ¬ G.degree v < 15)
  have hsum_all := hub_mis_k6_p33_D3_sum_bound G
  have hA_card : (A.card : ℚ) = (Fintype.card V : ℚ) - (lowDegCount G : ℚ) := by
    have hc : A.card + L.card = Fintype.card V :=
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    have hLc : L.card = lowDegCount G := rfl
    have hq : (A.card : ℚ) + (lowDegCount G : ℚ) = (Fintype.card V : ℚ) := by
      rw [← hLc]; exact_mod_cast hc
    linarith
  have hdiff_split : ∑ v ∈ A, (hValP (33 / 100) 3 (G.degree v) - H) =
      (∑ v ∈ A1, (hValP (33 / 100) 3 (G.degree v) - H)) +
      (∑ v ∈ A2, (hValP (33 / 100) 3 (G.degree v) - H)) :=
    (Finset.sum_filter_add_sum_filter_not A (fun v => G.degree v < 15) _).symm
  have hA2_le : ∑ v ∈ A2, (hValP (33 / 100) 3 (G.degree v) - H) ≤ 0 := by
    refine Finset.sum_nonpos (fun v hv => ?_)
    have h15 : 15 ≤ G.degree v := by
      have := (Finset.mem_filter.mp hv).2; omega
    have := hValP_p33_D3_le_15 (G.degree v) h15
    dsimp only [H]; linarith
  have hmaps1 : ∀ v ∈ A1, G.degree v ∈ Finset.Ico 3 15 := by
    intro v hv
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hlt15 : G.degree v < 15 := (Finset.mem_filter.mp hv).2
    have hdv3 : 3 ≤ G.degree v := by
      by_contra hlt; push Not at hlt
      exact (Finset.mem_sdiff.mp hvA).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    exact Finset.mem_Ico.mpr ⟨hdv3, hlt15⟩
  have hA1_group : ∑ v ∈ A1, (hValP (33 / 100) 3 (G.degree v) - H) =
      ∑ d ∈ Finset.Ico 3 15, ((A1.filter (fun v => G.degree v = d)).card : ℚ) *
        (hValP (33 / 100) 3 d - H) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps1]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    have hcongr : ∑ v ∈ A1.filter (fun v => G.degree v = d), (hValP (33 / 100) 3 (G.degree v) - H) =
        ∑ _v ∈ A1.filter (fun v => G.degree v = d), (hValP (33 / 100) 3 d - H) :=
      Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hterm_nn : ∀ d ∈ Finset.Ico 3 15, 0 ≤ hValP (33 / 100) 3 d - H := by
    intro d hd
    have hd3 : 3 ≤ d := (Finset.mem_Ico.mp hd).1
    have hd15 : d < 15 := (Finset.mem_Ico.mp hd).2
    interval_cases d <;> simp only [hValP, gOutP, H] <;> norm_num
  have hA1_le : ∑ v ∈ A1, (hValP (33 / 100) 3 (G.degree v) - H) ≤
      (maxDegMult G : ℚ) * ∑ d ∈ Finset.Ico 3 15, (hValP (33 / 100) 3 d - H) := by
    rw [hA1_group, Finset.mul_sum]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hcard_le : (A1.filter (fun v => G.degree v = d)).card ≤ maxDegMult G :=
      le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
        (card_filter_deg_eq_le G d)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hterm_nn d hd)
  have hS12 : ∑ d ∈ Finset.Ico 3 15, (hValP (33 / 100) 3 d - H) ≤ (1821260 / 1000000 : ℚ) := by
    have hIco : Finset.Ico 3 15 = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
    rw [hIco]
    simp only [hValP, gOutP, H]
    norm_num
  have hsum_A : ∑ v ∈ A, hValP (33 / 100) 3 (G.degree v) =
      (A.card : ℚ) * H + ∑ v ∈ A, (hValP (33 / 100) 3 (G.degree v) - H) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  have hA_le : ∑ v ∈ A, hValP (33 / 100) 3 (G.degree v) ≤
      ((Fintype.card V : ℚ) - (lowDegCount G : ℚ)) * H +
      (maxDegMult G : ℚ) * (1821260 / 1000000 : ℚ) := by
    have hmul := mul_le_mul_of_nonneg_left hS12 hm_nn
    rw [hsum_A, hA_card, hdiff_split]; linarith
  dsimp only [H, A, L] at hA_le
  linarith

/-- New infinite families closed by `QuartileHubMisK6Closed` (without `4 ∣ n`). -/
def inHubMisK6Inf (q m a : ℕ) : Prop :=
  (q = 5 ∧ 43 ≤ m ∧ 1 ≤ a) ∨
  (q = 5 ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (q = 5 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (q = 6 ∧ 6 ≤ m ∧ 2 ≤ a) ∨
  (q = 7 ∧ 12 ≤ m ∧ 2 ≤ a)

theorem hub_mis_k6_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inHubMisK6Inf q m a) :
    gamma2 G < m * (q + a) := by
  have hnQ : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q : ℚ) - 2) + (a : ℚ)) := by
    have hq2 : 2 ≤ q := by
      unfold inHubMisK6Inf at hinf
      rcases hinf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsub : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub hq2
    have hcast : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
      exact_mod_cast hn
    rwa [hsub] at hcast
  suffices hlt : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) by exact_mod_cast hlt
  unfold inHubMisK6Inf at hinf
  rcases hinf with ⟨rfl, hm43, ha1⟩ | ⟨rfl, hm4, ha2⟩ | ⟨rfl, hm3, ha3⟩ | ⟨rfl, hm6, ha2⟩ | ⟨rfl, hm12, ha2⟩
  · have h := hub_mis_k6_p33_D3_fin15_bound G; rw [hm, ha] at h
    have hmQ : (43 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm43
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_k6_p33_D3_fin15_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_k6_p33_D3_fin15_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_k6_p33_D3_bound G; rw [hm, ha] at h
    have hmQ : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_k6_p33_D3_bound G; rw [hm, ha] at h
    have hmQ : (12 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm12
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith

end GreedyK6

end WrittenOnTheWall.QuartileTwoDomination.HubMisK6
