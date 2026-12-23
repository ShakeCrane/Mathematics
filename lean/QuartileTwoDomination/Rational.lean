module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Bands

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.Rational

section GeneralRationalBernoulli

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pure-`ℕ` binomial weight `r^|S| * (s - r)^(|U| - |S|)` corresponding to `p = r / s`. -/
def wRS (r s : ℕ) (U S : Finset V) : ℕ :=
  r ^ S.card * (s - r) ^ (U.card - S.card)

omit [Fintype V] in
/-- Exact total weight identity: `∑ S ∈ U.powerset, wRS r s U S = s ^ U.card` for `r ≤ s`. -/
lemma sum_wRS_powerset (r s : ℕ) (hrs : r ≤ s) (U : Finset V) :
    ∑ S ∈ U.powerset, wRS r s U S = s ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp [wRS]
  | @insert a U ha ih =>
    rw [powerset_insert, sum_union]
    · have h1 : ∑ S ∈ U.powerset, wRS r s (insert a U) S =
          (s - r) * ∑ S ∈ U.powerset, wRS r s U S := by
        rw [mul_sum]
        apply sum_congr rfl; intro S hS
        have hle : S.card ≤ U.card := card_le_card (mem_powerset.mp hS)
        simp only [wRS, card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]; ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), wRS r s (insert a U) S =
          r * ∑ S ∈ U.powerset, wRS r s U S := by
        rw [sum_image]
        · rw [mul_sum]
          apply sum_congr rfl; intro S hS
          have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
          simp only [wRS, card_insert_of_notMem ha, card_insert_of_notMem haS]
          have hsub : U.card + 1 - (S.card + 1) = U.card - S.card := by omega
          rw [hsub, pow_succ]; ring
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (mem_powerset.mp hS₂ h)
          have := congr_arg (fun T => T.erase a) heq
          simpa [erase_insert ha₁, erase_insert ha₂] using this
      rw [h1, h2, ih, card_insert_of_notMem ha, pow_succ]
      have hadd : (s - r) + r = s := by omega
      calc (s - r) * s ^ U.card + r * s ^ U.card
          = ((s - r) + r) * s ^ U.card := by ring
        _ = s * s ^ U.card := by rw [hadd]
        _ = s ^ U.card * s := by ring
    · rw [Finset.disjoint_left]
      intro T hT hI
      obtain ⟨S, _, rfl⟩ := mem_image.mp hI
      exact ha (mem_powerset.mp hT (mem_insert_self a S))

/-- Weighted sum over subsets disjoint from `A`. -/
lemma sum_wRS_disjoint (r s : ℕ) (hrs : r ≤ s) (A : Finset V) :
    ∑ S ∈ (univ : Finset V).powerset.filter (fun S => Disjoint S A), wRS r s univ S =
      (s - r) ^ A.card * s ^ (Fintype.card V - A.card) := by
  have hfe : (univ : Finset V).powerset.filter (fun S => Disjoint S A) =
      ((univ : Finset V) \ A).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨fun hd x hx => mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp hd hx⟩,
      fun hsub => Finset.disjoint_left.mpr (fun x hx hA => (mem_sdiff.mp (hsub hx)).2 hA)⟩
  rw [hfe]
  have hcs : ((univ : Finset V) \ A).card = Fintype.card V - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
  have hA_le : A.card ≤ Fintype.card V := card_le_univ A
  have hrew : ∀ S ∈ ((univ : Finset V) \ A).powerset,
      wRS r s univ S = (s - r) ^ A.card * wRS r s (univ \ A) S := by
    intro S hS
    have hle : S.card ≤ ((univ : Finset V) \ A).card := card_le_card (mem_powerset.mp hS)
    simp only [wRS, card_univ]
    rw [hcs] at hle ⊢
    have hsub : Fintype.card V - S.card = A.card + (Fintype.card V - A.card - S.card) := by omega
    rw [hsub, pow_add]; ring
  rw [sum_congr rfl hrew, ← mul_sum, sum_wRS_powerset r s hrs (univ \ A), hcs]

/-- Weighted sum over subsets containing `v`. -/
lemma sum_wRS_mem (r s : ℕ) (hrs : r ≤ s) (v : V) :
    ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), wRS r s univ S =
      r * s ^ (Fintype.card V - 1) := by
  have hce : ((univ : Finset V).erase v).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ v), card_univ]
  have hbij :
      ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ S), wRS r s univ S =
        r * ∑ T ∈ ((univ : Finset V).erase v).powerset, wRS r s ((univ : Finset V).erase v) T := by
    rw [mul_sum]
    apply Finset.sum_nbij (fun S => S.erase v)
    · intro S _
      rw [mem_powerset]; intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      rw [← insert_erase (mem_filter.mp hS₁).2, ← insert_erase (mem_filter.mp hS₂).2, heq]
    · intro T hT
      have hvT : v ∉ T := fun h => (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
      exact ⟨insert v T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self v T⟩,
        erase_insert hvT⟩
    · intro S hS
      have hvS : v ∈ S := (mem_filter.mp hS).2
      have hpos : 1 ≤ S.card := card_pos.mpr ⟨v, hvS⟩
      simp only [wRS, card_univ, card_erase_of_mem hvS, hce]
      have hsub : Fintype.card V - S.card = Fintype.card V - 1 - (S.card - 1) := by omega
      have hSp : S.card = (S.card - 1) + 1 := by omega
      have hsub' : Fintype.card V - 1 - (S.card - 1 + 1 - 1) = Fintype.card V - 1 - (S.card - 1) := by omega
      rw [hsub]
      conv_lhs => rw [hSp, pow_succ]
      rw [hsub']
      ring
  rw [hbij, sum_wRS_powerset r s hrs ((univ : Finset V).erase v), hce]

/-- Weighted sum over subsets avoiding `B` and intersecting `N` in exactly one element (`v ∉ N`, `B = {v}`). -/
private lemma sum_wRS_miss_one (r s : ℕ) (hrs : r ≤ s) (v : V) :
    ∑ S ∈ (univ : Finset V).powerset.filter
        (fun S => v ∉ S ∧ (G.neighborFinset v ∩ S).card = 1), wRS r s univ S =
      G.degree v * r * (s - r) ^ G.degree v * s ^ (Fintype.card V - G.degree v - 1) := by
  let N := G.neighborFinset v
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  have hpart : (univ : Finset V).powerset.filter (fun S => v ∉ S ∧ (N ∩ S).card = 1) =
      N.biUnion (fun x => (univ : Finset V).powerset.filter (fun S => x ∈ S ∧ Disjoint S ((insert v N).erase x))) := by
    ext S
    simp only [mem_biUnion, mem_filter, mem_powerset, subset_univ, true_and]
    constructor
    · rintro ⟨hvS, h1⟩
      obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxmem : x ∈ N ∩ S := by rw [hx]; simp
      refine ⟨x, (mem_inter.mp hxmem).1, (mem_inter.mp hxmem).2, ?_⟩
      rw [Finset.disjoint_left]
      intro y hyS hyE
      have hyne : y ≠ x := (mem_erase.mp hyE).1
      rcases mem_insert.mp (mem_erase.mp hyE).2 with rfl | hyN
      · exact hvS hyS
      · have : y ∈ N ∩ S := mem_inter.mpr ⟨hyN, hyS⟩
        rw [hx, mem_singleton] at this; exact hyne this
    · rintro ⟨x, hxN, hxS, hdisj⟩
      refine ⟨fun hvS => Finset.disjoint_left.mp hdisj hvS
        (mem_erase.mpr ⟨fun h => hvN (h ▸ hxN), mem_insert_self v N⟩), ?_⟩
      have heq : N ∩ S = {x} := by
        ext y; simp only [mem_inter, mem_singleton]
        constructor
        · rintro ⟨hyN, hyS⟩
          by_contra hyne
          exact Finset.disjoint_left.mp hdisj hyS (mem_erase.mpr ⟨hyne, mem_insert_of_mem hyN⟩)
        · rintro rfl; exact ⟨hxN, hxS⟩
      rw [heq, card_singleton]
  have hpair_disj : Set.PairwiseDisjoint (N : Set V)
      (fun x => (univ : Finset V).powerset.filter (fun S => x ∈ S ∧ Disjoint S ((insert v N).erase x))) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro S hSx hSy
    have h1 := (mem_filter.mp hSx).2
    have h2 := (mem_filter.mp hSy).2
    exact Finset.disjoint_left.mp h1.2 h2.1 (mem_erase.mpr ⟨hxy.symm, mem_insert_of_mem hy⟩)
  rw [hpart, sum_biUnion hpair_disj]
  have heach : ∀ x ∈ N,
      ∑ S ∈ (univ : Finset V).powerset.filter (fun S => x ∈ S ∧ Disjoint S ((insert v N).erase x)),
          wRS r s univ S =
        r * (s - r) ^ G.degree v * s ^ (Fintype.card V - G.degree v - 1) := by
    intro x hxN
    let Rest : Finset V := (univ : Finset V) \ insert v N
    have hcard_ins : (insert v N).card = G.degree v + 1 := by
      rw [card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
    have hcard_rest : Rest.card = Fintype.card V - G.degree v - 1 := by
      simp only [Rest, card_sdiff_of_subset (subset_univ _), card_univ, hcard_ins]; omega
    have hx_not_rest : x ∉ Rest := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem hxN)
    have hle_tot : G.degree v + 1 ≤ Fintype.card V := by
      rw [← hcard_ins]; exact card_le_univ _
    have hbij :
        ∑ S ∈ (univ : Finset V).powerset.filter (fun S => x ∈ S ∧ Disjoint S ((insert v N).erase x)),
            wRS r s univ S =
          r * (s - r) ^ G.degree v * ∑ T ∈ Rest.powerset, wRS r s Rest T := by
      rw [mul_sum]
      apply Finset.sum_nbij (fun S => S.erase x)
      · intro S hS
        rw [mem_powerset]; intro y hy
        have ⟨hyne, hyS⟩ := mem_erase.mp hy
        refine mem_sdiff.mpr ⟨mem_univ y, fun hyI => ?_⟩
        exact Finset.disjoint_left.mp (mem_filter.mp hS).2.2 hyS (mem_erase.mpr ⟨hyne, hyI⟩)
      · intro S₁ hS₁ S₂ hS₂ heq
        dsimp only at heq
        rw [← insert_erase (mem_filter.mp hS₁).2.1, ← insert_erase (mem_filter.mp hS₂).2.1, heq]
      · intro T hT
        have hxT : x ∉ T := fun h => hx_not_rest (mem_powerset.mp hT h)
        refine ⟨insert x T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self x T, ?_⟩,
          erase_insert hxT⟩
        rw [Finset.disjoint_left]
        intro y hyI hyE
        rcases mem_insert.mp hyI with rfl | hyT
        · exact (mem_erase.mp hyE).1 rfl
        · exact (mem_sdiff.mp (mem_powerset.mp hT hyT)).2 (mem_erase.mp hyE).2
      · intro S hS
        have hxS : x ∈ S := (mem_filter.mp hS).2.1
        have hpos : 1 ≤ S.card := card_pos.mpr ⟨x, hxS⟩
        have hsub_rest : S.erase x ⊆ Rest := fun y hy => by
          have ⟨hyne, hyS⟩ := mem_erase.mp hy
          exact mem_sdiff.mpr ⟨mem_univ y, fun hyI =>
            Finset.disjoint_left.mp (mem_filter.mp hS).2.2 hyS (mem_erase.mpr ⟨hyne, hyI⟩)⟩
        have hle_T : (S.erase x).card ≤ Rest.card := card_le_card hsub_rest
        rw [card_erase_of_mem hxS] at hle_T
        simp only [wRS, card_univ, card_erase_of_mem hxS]
        rw [hcard_rest] at hle_T ⊢
        have hSp : S.card = (S.card - 1) + 1 := by omega
        have hrem : Fintype.card V - S.card = G.degree v + (Fintype.card V - G.degree v - 1 - (S.card - 1)) := by omega
        rw [hrem, pow_add]
        have hSp' : r ^ S.card = r ^ (S.card - 1) * r := by rw [← pow_succ, ← hSp]
        rw [hSp']
        ring
    rw [hbij, sum_wRS_powerset r s hrs Rest, hcard_rest]
  rw [sum_congr rfl heach, sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  push_cast
  ring

/-- Tail term `((s - r) + r * d) / s * ((s - r) / s)^d` for general `p = r / s`. -/
def bernTailRS (r s d : ℕ) : ℚ :=
  (((s : ℚ) - (r : ℚ)) + (r : ℚ) * (d : ℚ)) / (s : ℚ) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ d

/-- Exact telescoping potential `(d + 2*s/r - 2) * ((s - r) / s)^d` for general `p = r / s`. -/
def teleTRS (r s d : ℕ) : ℚ :=
  ((d : ℚ) + 2 * (s : ℚ) / (r : ℚ) - 2) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ^ d

lemma teleTRS_sub_succ (r s d : ℕ) (hr : 0 < r) (hs : 0 < s) :
    teleTRS r s d - teleTRS r s (d + 1) = bernTailRS r s d := by
  unfold teleTRS bernTailRS
  have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rw [pow_succ]; push_cast; field_simp [hr0, hs0]; ring

lemma sum_bernTailRS_Ico_lt (r s D : ℕ) (hr : 0 < r) (hlt : r < s) (hD : 3 ≤ D) :
    ∑ d ∈ Ico 3 D, bernTailRS r s d < teleTRS r s 3 := by
  have hs : 0 < s := by omega
  have htel : ∀ t : ℕ, ∑ d ∈ Ico 3 (3 + t), bernTailRS r s d = teleTRS r s 3 - teleTRS r s (3 + t) := by
    intro t; induction t with
    | zero => simp
    | succ t ih =>
      rw [show 3 + (t + 1) = (3 + t) + 1 by omega, sum_Ico_succ_top (by omega), ih,
          ← teleTRS_sub_succ r s (3 + t) hr hs]; ring
  rw [show D = 3 + (D - 3) by omega, htel (D - 3)]
  have hpos : 0 < teleTRS r s (3 + (D - 3)) := by
    unfold teleTRS
    have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
    have hrs_q : (r : ℚ) < (s : ℚ) := by exact_mod_cast hlt
    have hs_q : (0 : ℚ) < (s : ℚ) := by exact_mod_cast hs
    have hdiv : (1 : ℚ) < (s : ℚ) / (r : ℚ) := (one_lt_div hr_q).mpr hrs_q
    have h1 : (0 : ℚ) < (3 : ℚ) + ((D - 3 : ℕ) : ℚ) + 2 * ((s : ℚ) / (r : ℚ)) - 2 := by
      have : (0 : ℚ) ≤ ((D - 3 : ℕ) : ℚ) := by positivity
      linarith
    have h1' : (0 : ℚ) < ((3 + (D - 3) : ℕ) : ℚ) + 2 * (s : ℚ) / (r : ℚ) - 2 := by
      push_cast; rw [mul_div_assoc]; linarith
    exact mul_pos h1' (pow_pos (div_pos (by linarith) hs_q) _)
  linarith

/-- Exact inclusion probability for any vertex `v` under `p = r / s`. -/
lemma vertex_weightRS_div_eq (r s : ℕ) (hr : 0 < r) (hlt : r < s) (v : V) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V =
      (r : ℚ) / (s : ℚ) + bernTailRS r s (G.degree v) := by
  have hrs : r ≤ s := by omega
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hsr : ((s - r : ℕ) : ℚ) = (s : ℚ) - (r : ℚ) := Nat.cast_sub hrs
  let N := G.neighborFinset v
  have hvN : v ∉ N := fun h => G.loopless.irrefl v ((G.mem_neighborFinset v v).mp h)
  let A1 := (univ : Finset V).powerset.filter (fun S => v ∈ S)
  let A2 := (univ : Finset V).powerset.filter (fun S => Disjoint S (insert v N))
  let A3 := (univ : Finset V).powerset.filter (fun S => v ∉ S ∧ (N ∩ S).card = 1)
  have hfilt : (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S) = A1 ∪ A2 ∪ A3 := by
    ext S
    simp only [A1, A2, A3, mem_union, mem_filter, mem_powerset, subset_univ, true_and, bernRepair]
    constructor
    · rintro (hS | hlt2)
      · left; left; exact hS
      · by_cases hvS : v ∈ S
        · left; left; exact hvS
        · have hNS : S.filter (G.Adj v) = N ∩ S := by
            ext y; simp only [N, mem_filter, mem_inter, G.mem_neighborFinset]; tauto
          rw [hNS] at hlt2
          have hcases : (N ∩ S).card = 0 ∨ (N ∩ S).card = 1 := by omega
          rcases hcases with h0 | h1
          · left; right
            rw [Finset.disjoint_left]; intro y hyS hyI
            rcases mem_insert.mp hyI with rfl | hyN
            · exact hvS hyS
            · have : y ∈ N ∩ S := mem_inter.mpr ⟨hyN, hyS⟩
              rw [card_eq_zero.mp h0] at this; exact notMem_empty y this
          · right; exact ⟨hvS, h1⟩
    · rintro ((hS | hdisj) | ⟨_, h1⟩)
      · left; exact hS
      · right
        have hNS : S.filter (G.Adj v) = N ∩ S := by
          ext y; simp only [N, mem_filter, mem_inter, G.mem_neighborFinset]; tauto
        have he : N ∩ S = ∅ := by
          ext y; simp only [mem_inter, notMem_empty, iff_false]
          rintro ⟨hyN, hyS⟩
          exact Finset.disjoint_left.mp hdisj hyS (mem_insert_of_mem hyN)
        refine ⟨mem_univ v, fun hvS => Finset.disjoint_left.mp hdisj hvS (mem_insert_self v N), ?_⟩
        rw [hNS, he, card_empty]; norm_num
      · right
        have hNS : S.filter (G.Adj v) = N ∩ S := by
          ext y; simp only [N, mem_filter, mem_inter, G.mem_neighborFinset]; tauto
        refine ⟨mem_univ v, by assumption, by rw [hNS, h1]⟩
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mp h1).2 (mem_insert_self v N)
  have hd123 : Disjoint (A1 ∪ A2) A3 := by
    rw [Finset.disjoint_left]; intro S h12 h3
    have ⟨hvS, h1⟩ := (mem_filter.mp h3).2
    rcases mem_union.mp h12 with h | h
    · exact hvS (mem_filter.mp h).2
    · obtain ⟨x, hx⟩ := card_eq_one.mp h1
      have hxm : x ∈ N ∩ S := by rw [hx]; simp
      exact Finset.disjoint_left.mp (mem_filter.mp h).2 (mem_inter.mp hxm).2
        (mem_insert_of_mem (mem_inter.mp hxm).1)
  have hcard_ins : (insert v N).card = G.degree v + 1 := by
    rw [card_insert_of_notMem hvN, SimpleGraph.card_neighborFinset_eq_degree]
  have hle_tot : G.degree v + 1 ≤ Fintype.card V := by
    rw [← hcard_ins]; exact card_le_univ _
  rw [hfilt, sum_union hd123, sum_union hd12,
      sum_wRS_mem r s hrs v, sum_wRS_disjoint r s hrs (insert v N), hcard_ins,
      sum_wRS_miss_one G r s hrs v]
  push_cast
  rw [hsr]
  unfold bernTailRS
  have hpow1 : (s : ℚ) ^ Fintype.card V = (s : ℚ) ^ (Fintype.card V - 1) * (s : ℚ) := by
    rw [← pow_succ, show Fintype.card V - 1 + 1 = Fintype.card V by omega]
  have hpow2 : (s : ℚ) ^ Fintype.card V =
      (s : ℚ) ^ (Fintype.card V - (G.degree v + 1)) * (s : ℚ) ^ G.degree v * (s : ℚ) := by
    have heq : Fintype.card V - (G.degree v + 1) + G.degree v + 1 = Fintype.card V := by omega
    rw [← pow_add, ← pow_succ, heq]
  have hsub_eq : Fintype.card V - G.degree v - 1 = Fintype.card V - (G.degree v + 1) := by omega
  rw [hsub_eq, div_pow, pow_succ]
  rw [add_div, add_div]
  have ht1 : (r : ℚ) * (s : ℚ) ^ (Fintype.card V - 1) / (s : ℚ) ^ Fintype.card V = (r : ℚ) / (s : ℚ) := by
    rw [hpow1]; field_simp [hs0]
  have ht2 : ((s : ℚ) - (r : ℚ)) ^ G.degree v * ((s : ℚ) - (r : ℚ)) *
        (s : ℚ) ^ (Fintype.card V - (G.degree v + 1)) / (s : ℚ) ^ Fintype.card V =
      ((s : ℚ) - (r : ℚ)) / (s : ℚ) * (((s : ℚ) - (r : ℚ)) ^ G.degree v / (s : ℚ) ^ G.degree v) := by
    rw [hpow2]; field_simp [hs0]
  have ht3 : (G.degree v : ℚ) * (r : ℚ) * ((s : ℚ) - (r : ℚ)) ^ G.degree v *
        (s : ℚ) ^ (Fintype.card V - (G.degree v + 1)) / (s : ℚ) ^ Fintype.card V =
      (r : ℚ) * (G.degree v : ℚ) / (s : ℚ) * (((s : ℚ) - (r : ℚ)) ^ G.degree v / (s : ℚ) ^ G.degree v) := by
    rw [hpow2]; field_simp [hs0]
  rw [ht1, ht2, ht3]; ring

theorem universal_prs_gamma2_lt_with_deg2 (r s : ℕ) (hr : 0 < r) (hlt : r < s)
    (hm_pos : 1 ≤ maxDegMult G) (hex3 : ∃ v : V, 3 ≤ G.degree v) :
    (gamma2 G : ℚ) <
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) +
        teleTRS r s 3 * (maxDegMult G : ℚ) +
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) *
          (((univ : Finset V).filter (fun v => G.degree v ≤ 1)).card : ℚ) +
        bernTailRS r s 2 *
          (((univ : Finset V).filter (fun v => G.degree v = 2)).card : ℚ) := by
  have hrs : r ≤ s := by omega
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hpos : (0 : ℚ) < (s : ℚ) ^ Fintype.card V := by positivity
  let wt : V → ℚ := fun v =>
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
        wRS r s univ S : ℕ) : ℚ) / (s : ℚ) ^ Fintype.card V
  have hgamma_le : (gamma2 G : ℚ) ≤ ∑ v : V, wt v := by
    simp only [wt]
    rw [← sum_div, le_div_iff₀ hpos]
    have hnat : gamma2 G * s ^ Fintype.card V ≤
        ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
          wRS r s univ S := by
      have htot := sum_wRS_powerset r s hrs (univ : Finset V)
      rw [card_univ] at htot
      have hswap :
          ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
              wRS r s univ S =
            ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * wRS r s univ S := by
        calc ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S),
                wRS r s univ S
            = ∑ v : V, ∑ S ∈ (univ : Finset V).powerset,
                (if v ∈ bernRepair G S then wRS r s univ S else 0) := by
              apply sum_congr rfl; intro v _; rw [sum_filter]
          _ = ∑ S ∈ (univ : Finset V).powerset,
                ∑ v : V, (if v ∈ bernRepair G S then wRS r s univ S else 0) := sum_comm
          _ = ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * wRS r s univ S := by
              apply sum_congr rfl; intro S _
              rw [← sum_filter]
              have hfe : (univ : Finset V).filter (fun v => v ∈ bernRepair G S) = bernRepair G S := by
                ext v; simp
              rw [hfe, sum_const, smul_eq_mul]
      rw [hswap]
      calc gamma2 G * s ^ Fintype.card V
          = gamma2 G * ∑ S ∈ (univ : Finset V).powerset, wRS r s univ S := by rw [htot]
        _ = ∑ S ∈ (univ : Finset V).powerset, gamma2 G * wRS r s univ S := by rw [mul_sum]
        _ ≤ ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * wRS r s univ S := by
            apply sum_le_sum; intro S _
            exact Nat.mul_le_mul_right _ (gamma2_le_card G (bernRepair_isTwoDom G S))
    exact_mod_cast hnat
  let L1 := (univ : Finset V).filter (fun v => G.degree v ≤ 1)
  let L2 := (univ : Finset V).filter (fun v => G.degree v = 2)
  let H := (univ : Finset V).filter (fun v => 3 ≤ G.degree v)
  have hd12 : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hd12H : Disjoint (L1 ∪ L2) H := by
    rw [Finset.disjoint_left]; intro v h12 hH
    have := (mem_filter.mp hH).2
    rcases mem_union.mp h12 with h | h <;> (have := (mem_filter.mp h).2; omega)
  have hunion : (L1 ∪ L2) ∪ H = univ := by
    ext v
    simp only [L1, L2, H, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hL1_le : ∑ v ∈ L1, wt v ≤ (L1.card : ℚ) := by
    calc ∑ v ∈ L1, wt v
        ≤ ∑ _v ∈ L1, (1 : ℚ) := by
          apply sum_le_sum; intro v _; simp only [wt]
          rw [div_le_one hpos]
          have hsum := Finset.sum_le_sum_of_subset (filter_subset (fun S => v ∈ bernRepair G S) univ.powerset)
            (f := fun S => wRS r s univ S)
          rw [sum_wRS_powerset r s hrs univ, card_univ] at hsum
          exact_mod_cast hsum
      _ = (L1.card : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_one]
  have hL2_eq : ∑ v ∈ L2, wt v = (L2.card : ℚ) * ((r : ℚ) / (s : ℚ) + bernTailRS r s 2) := by
    have he : ∀ v ∈ L2, wt v = (r : ℚ) / (s : ℚ) + bernTailRS r s 2 := by
      intro v hv; simp only [wt]; rw [vertex_weightRS_div_eq G r s hr hlt v, (mem_filter.mp hv).2]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
  have hH_lt : ∑ v ∈ H, bernTailRS r s (G.degree v) < teleTRS r s 3 * (maxDegMult G : ℚ) := by
    let D := H.sup (fun v => G.degree v) + 1
    have hD3 : 3 ≤ D := by
      obtain ⟨v₀, hv₀⟩ := hex3
      have hv₀H : v₀ ∈ H := mem_filter.mpr ⟨mem_univ v₀, hv₀⟩
      have := le_sup (f := fun v => G.degree v) hv₀H; omega
    have hfiber : ∑ v ∈ H, bernTailRS r s (G.degree v) =
        ∑ d ∈ Ico 3 D, ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTailRS r s d := by
      have hmaps : ∀ v ∈ H, G.degree v ∈ Ico 3 D := fun v hv =>
        mem_Ico.mpr ⟨(mem_filter.mp hv).2, Nat.lt_succ_of_le (le_sup (f := fun v => G.degree v) hv)⟩
      rw [← sum_fiberwise_of_maps_to hmaps]
      apply sum_congr rfl; intro d _
      calc ∑ v ∈ H.filter (fun v => G.degree v = d), bernTailRS r s (G.degree v)
          = ∑ _v ∈ H.filter (fun v => G.degree v = d), bernTailRS r s d := by
            apply sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2]
        _ = ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTailRS r s d := by
            rw [sum_const, nsmul_eq_mul]
    rw [hfiber]
    have hm_qpos : (0 : ℚ) < (maxDegMult G : ℚ) := by exact_mod_cast hm_pos
    calc ∑ d ∈ Ico 3 D, ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTailRS r s d
        ≤ ∑ d ∈ Ico 3 D, (maxDegMult G : ℚ) * bernTailRS r s d := by
          apply sum_le_sum; intro d _
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast le_trans (card_le_card (filter_subset_filter _ (subset_univ _)))
              (card_filter_deg_eq_le G d)
          · unfold bernTailRS
            have hrs_q : (r : ℚ) < (s : ℚ) := by exact_mod_cast hlt
            have hs_q : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
            exact mul_nonneg (div_nonneg (by positivity) (by positivity))
              (pow_nonneg (div_nonneg (by linarith) (by positivity)) _)
      _ = (maxDegMult G : ℚ) * ∑ d ∈ Ico 3 D, bernTailRS r s d := by rw [← mul_sum]
      _ < (maxDegMult G : ℚ) * teleTRS r s 3 :=
          mul_lt_mul_of_pos_left (sum_bernTailRS_Ico_lt r s D hr hlt hD3) hm_qpos
      _ = teleTRS r s 3 * (maxDegMult G : ℚ) := by ring
  have hH_eq : ∑ v ∈ H, wt v = (H.card : ℚ) * ((r : ℚ) / (s : ℚ)) + ∑ v ∈ H, bernTailRS r s (G.degree v) := by
    have he : ∀ v ∈ H, wt v = (r : ℚ) / (s : ℚ) + bernTailRS r s (G.degree v) := by
      intro v _; simp only [wt]; exact vertex_weightRS_div_eq G r s hr hlt v
    rw [sum_congr rfl he, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hcard : (L1.card : ℚ) + (L2.card : ℚ) + (H.card : ℚ) = (Fintype.card V : ℚ) := by
    exact_mod_cast (by rw [← card_union_of_disjoint hd12, ← card_union_of_disjoint hd12H, hunion, card_univ] :
      L1.card + L2.card + H.card = Fintype.card V)
  have hsplit : ∑ v : V, wt v = ∑ v ∈ L1, wt v + ∑ v ∈ L2, wt v + ∑ v ∈ H, wt v := by
    conv_lhs => rw [← hunion]
    rw [sum_union hd12H, sum_union hd12]
  have hrew : (L1.card : ℚ) + (L2.card : ℚ) * ((r : ℚ) / (s : ℚ) + bernTailRS r s 2) +
      ((H.card : ℚ) * ((r : ℚ) / (s : ℚ)) + teleTRS r s 3 * (maxDegMult G : ℚ)) =
      (Fintype.card V : ℚ) * ((r : ℚ) / (s : ℚ)) + teleTRS r s 3 * (maxDegMult G : ℚ) +
        (((s : ℚ) - (r : ℚ)) / (s : ℚ)) * (L1.card : ℚ) + bernTailRS r s 2 * (L2.card : ℚ) := by
    rw [← hcard]; field_simp [hs0]; ring
  linarith

/-- Helper: `bernTailRS r s 2 ≤ (s - r) / s` for all `0 < r < s` (`L1 + L2 = a ⇒` worst case `L1 = a, L2 = 0`). -/
private lemma bernTailRS_two_le (r s : ℕ) (hr : 0 < r) (hlt : r < s) :
    bernTailRS r s 2 ≤ ((s : ℚ) - (r : ℚ)) / (s : ℚ) := by
  unfold bernTailRS
  have hs0 : (s : ℚ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hrs_q : (r : ℚ) < (s : ℚ) := by exact_mod_cast hlt
  have hpos : (0 : ℚ) ≤ ((s : ℚ) - (r : ℚ)) / (s : ℚ) := div_nonneg (by linarith) (by linarith)
  have hfac : ((s : ℚ) - (r : ℚ) + (r : ℚ) * 2) / (s : ℚ) * (((s : ℚ) - (r : ℚ)) / (s : ℚ)) ≤ 1 := by
    have hp : (0 : ℚ) < (r : ℚ) / (s : ℚ) := div_pos hr_q (by linarith)
    have hq_eq : ((s : ℚ) - (r : ℚ)) / (s : ℚ) = 1 - (r : ℚ) / (s : ℚ) := by field_simp [hs0]
    have hl_eq : ((s : ℚ) - (r : ℚ) + (r : ℚ) * 2) / (s : ℚ) = 1 + (r : ℚ) / (s : ℚ) := by field_simp [hs0]; ring
    rw [hl_eq, hq_eq]; nlinarith
  rw [pow_succ]; nlinarith

theorem q16_a2_unique_order_unconditional (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 16)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G = 2 ∧ Fintype.card V = 120 := by
  have h2 := Bands.q16_a2_exact_two_orders G hconn hn h4 ha hq hfail
  obtain ⟨hm, hn2⟩ := h2
  rcases hn2 with hn116 | hn120
  · exfalso
    have hex3 : ∃ v : V, 3 ≤ G.degree v := by
      by_contra hno; push Not at hno
      have hsub : (univ : Finset V) ⊆ (univ : Finset V).filter (fun v => G.degree v ≤ 2) :=
        fun v _ => mem_filter.mpr ⟨mem_univ v, by have := hno v; omega⟩
      have := card_le_card hsub; rw [card_univ, hn116] at this
      change 116 ≤ lowDegCount G at this; omega
    let L1 := (univ : Finset V).filter (fun v => G.degree v ≤ 1)
    let L2 := (univ : Finset V).filter (fun v => G.degree v = 2)
    have hLsum : (L1.card : ℚ) + (L2.card : ℚ) = 2 := by
      have hd : Disjoint L1 L2 := by
        rw [Finset.disjoint_left]; intro v h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hu : L1 ∪ L2 = (univ : Finset V).filter (fun v => G.degree v ≤ 2) := by
        ext v; simp only [L1, L2, mem_union, mem_filter, mem_univ, true_and]; omega
      have hc : L1.card + L2.card = 2 := by rw [← card_union_of_disjoint hd, hu]; exact ha
      exact_mod_cast hc
    have hbt := bernTailRS_two_le 2 11 (by norm_num) (by norm_num)
    have hb := universal_prs_gamma2_lt_with_deg2 G 2 11 (by norm_num) (by norm_num) (by omega) hex3
    rw [hn116, hm] at hb
    rw [hm, hq, ha] at hfail
    have hgam : (36 : ℚ) ≤ (gamma2 G : ℚ) := by exact_mod_cast (show 36 ≤ gamma2 G by omega)
    have hnum : (116 : ℚ) * ((2 : ℚ) / 11) + teleTRS 2 11 3 * 2 +
        (((11 : ℚ) - 2) / 11) * 2 < 36 := by
      unfold teleTRS; norm_num
    nlinarith
  · exact ⟨hm, hn120⟩

theorem q17_a2_two_leaves_forced (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (ha : lowDegCount G = 2) (hq : quartileDeg G = 17)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G = 2 ∧ Fintype.card V = 128 ∧
    ((univ : Finset V).filter (fun v => G.degree v ≤ 1)).card = 2 ∧
    ((univ : Finset V).filter (fun v => G.degree v = 2)).card = 0 := by
  obtain ⟨hm, hn128⟩ := Bands.q17_a2_exact_unique_order G hconn hn h4 ha hq hfail
  let L1 := (univ : Finset V).filter (fun v => G.degree v ≤ 1)
  let L2 := (univ : Finset V).filter (fun v => G.degree v = 2)
  have hLsum : L1.card + L2.card = 2 := by
    have hd : Disjoint L1 L2 := by
      rw [Finset.disjoint_left]; intro v h1 h2
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : L1 ∪ L2 = (univ : Finset V).filter (fun v => G.degree v ≤ 2) := by
      ext v; simp only [L1, L2, mem_union, mem_filter, mem_univ, true_and]; omega
    rw [← card_union_of_disjoint hd, hu]; exact ha
  have hL1_eq : L1.card = 2 := by
    by_contra hne
    have hL1_le1 : L1.card ≤ 1 := by omega
    have hex3 : ∃ v : V, 3 ≤ G.degree v := by
      by_contra hno; push Not at hno
      have hsub : (univ : Finset V) ⊆ (univ : Finset V).filter (fun v => G.degree v ≤ 2) :=
        fun v _ => mem_filter.mpr ⟨mem_univ v, by have := hno v; omega⟩
      have := card_le_card hsub; rw [card_univ, hn128] at this
      change 128 ≤ lowDegCount G at this; omega
    have hb := universal_prs_gamma2_lt_with_deg2 G 4 23 (by norm_num) (by norm_num) (by omega) hex3
    rw [hn128, hm] at hb
    rw [hm, hq, ha] at hfail
    have hgam : (38 : ℚ) ≤ (gamma2 G : ℚ) := by
      have : 38 ≤ gamma2 G := by omega
      exact_mod_cast this
    have hbt := bernTailRS_two_le 4 23 (by norm_num) (by norm_num)
    have hLsum_q : (L1.card : ℚ) + (L2.card : ℚ) = 2 := by exact_mod_cast hLsum
    have hL1_q : (L1.card : ℚ) ≤ 1 := by exact_mod_cast hL1_le1
    have hnum : (128 : ℚ) * ((4 : ℚ) / 23) + teleTRS 4 23 3 * 2 +
        (((23 : ℚ) - 4) / 23) * 1 + bernTailRS 4 23 2 * 1 < 38 := by
      unfold teleTRS bernTailRS; norm_num
    have hlin : (((23 : ℚ) - 4) / 23) * (L1.card : ℚ) + bernTailRS 4 23 2 * (L2.card : ℚ) ≤
        (((23 : ℚ) - 4) / 23) * 1 + bernTailRS 4 23 2 * 1 := by
      nlinarith
    linarith
  have hL2_eq : L2.card = 0 := by omega
  exact ⟨hm, hn128, hL1_eq, hL2_eq⟩

end GeneralRationalBernoulli

end WrittenOnTheWall.QuartileTwoDomination.Rational
