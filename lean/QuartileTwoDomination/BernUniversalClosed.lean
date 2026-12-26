module
public import Mathlib
public import QuartileTwoDomination.Core

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.BernUniversal

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core

section BernoulliPowerset

variable {α : Type*} [DecidableEq α]

private lemma sum_powerset_bern (U : Finset α) (p : ℚ) :
    ∑ A ∈ U.powerset, p ^ A.card * (1 - p) ^ (U.card - A.card) = 1 := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ ((insert x s).card - A.card) =
          (1 - p) * ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [Finset.card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]
        ring
      have h2 : ∑ A ∈ s.powerset.image (insert x),
            p ^ A.card * (1 - p) ^ ((insert x s).card - A.card) =
          p * ∑ A ∈ s.powerset, p ^ A.card * (1 - p) ^ (s.card - A.card) := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun A hA => ?_)
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          rw [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hx,
              Nat.succ_sub_succ, pow_succ]
          ring
        · intro A hA B hB hEq
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun t => t.erase x) hEq
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

private lemma sum_powerset_bern_split (U T : Finset α) (hTU : T ⊆ U) (p : ℚ)
    (f : Finset α → ℚ) :
    ∑ A ∈ U.powerset, f (A ∩ T) * (p ^ A.card * (1 - p) ^ (U.card - A.card)) =
      ∑ B ∈ T.powerset, f B * (p ^ B.card * (1 - p) ^ (T.card - B.card)) := by
  set R := U \ T
  have hdisj : Disjoint T R := Finset.disjoint_sdiff
  have hunion : T ∪ R = U := Finset.union_sdiff_of_subset hTU
  have hcard : U.card = T.card + R.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : ∑ A ∈ U.powerset, f (A ∩ T) * (p ^ A.card * (1 - p) ^ (U.card - A.card)) =
      ∑ B ∈ T.powerset, ∑ C ∈ R.powerset,
        f B * (p ^ B.card * (1 - p) ^ (T.card - B.card)) *
          (p ^ C.card * (1 - p) ^ (R.card - C.card)) := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun A _ => (A ∩ T, A \ T)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨Finset.mem_powerset.mp hA hx.1, hx.2⟩
    · intro A1 _ A2 _ hEq
      have h1 : A1 ∩ T = A2 ∩ T := congrArg Prod.fst hEq
      have h2 : A1 \ T = A2 \ T := congrArg Prod.snd hEq
      have hu1 : (A1 ∩ T) ∪ (A1 \ T) = A1 := by ext x; simp
      have hu2 : (A2 ∩ T) ∪ (A2 \ T) = A2 := by ext x; simp
      calc A1 = (A1 ∩ T) ∪ (A1 \ T) := hu1.symm
        _ = (A2 ∩ T) ∪ (A2 \ T) := by rw [h1, h2]
        _ = A2 := hu2
    · intro ⟨B, C⟩ hBC
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hBC
      refine ⟨B ∪ C, ?_, ?_⟩
      · rw [Finset.mem_powerset]
        intro x hx
        rcases Finset.mem_union.mp hx with hB | hC
        · exact hTU (hBC.1 hB)
        · exact (Finset.mem_sdiff.mp (hBC.2 hC)).1
      · have hdisjBC : Disjoint B C := Disjoint.mono hBC.1 hBC.2 hdisj
        ext x
        · simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hB | hC, hT⟩
            · exact hB
            · exact absurd hT (Finset.mem_sdiff.mp (hBC.2 hC)).2
          · intro hB; exact ⟨Or.inl hB, hBC.1 hB⟩
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hB | hC, hnT⟩
            · exact absurd (hBC.1 hB) hnT
            · exact hC
          · intro hC; exact ⟨Or.inr hC, (Finset.mem_sdiff.mp (hBC.2 hC)).2⟩
    · intro A hA
      have hdisjA : Disjoint (A ∩ T) (A \ T) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have huA : (A ∩ T) ∪ (A \ T) = A := by ext x; simp
      have hAc : A.card = (A ∩ T).card + (A \ T).card := by
        rw [← Finset.card_union_of_disjoint hdisjA, huA]
      have hle1 : (A ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
      have hle2 : (A \ T).card ≤ R.card := by
        refine Finset.card_le_card (fun x hx => ?_)
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨Finset.mem_powerset.mp hA hx.1, hx.2⟩
      have hsub : U.card - A.card = (T.card - (A ∩ T).card) + (R.card - (A \ T).card) := by omega
      rw [hsub, hAc, pow_add, pow_add]; ring
  rw [hbij]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [← Finset.mul_sum, sum_powerset_bern R p, mul_one]

private lemma sum_powerset_mem (U : Finset α) (v : α) (hv : v ∈ U) (p : ℚ) :
    ∑ A ∈ U.powerset, (if v ∈ A then (1 : ℚ) else 0) *
      (p ^ A.card * (1 - p) ^ (U.card - A.card)) = p := by
  have hsub : ({v} : Finset α) ⊆ U := Finset.singleton_subset_iff.mpr hv
  have hrewrite :
      ∑ A ∈ U.powerset, (if v ∈ A then (1 : ℚ) else 0) *
        (p ^ A.card * (1 - p) ^ (U.card - A.card)) =
      ∑ A ∈ U.powerset, (if v ∈ A ∩ {v} then (1 : ℚ) else 0) *
        (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    simp [Finset.mem_inter]
  rw [hrewrite, sum_powerset_bern_split U {v} hsub p (fun B => if v ∈ B then (1 : ℚ) else 0)]
  have hps : ({v} : Finset α).powerset = {∅, {v}} := by
    ext B; simp [Finset.subset_singleton_iff]
  rw [hps]
  simp

private lemma sum_powerset_not_mem_and_card_le_one (U N : Finset α) (v : α)
    (hv : v ∈ U) (hNU : N ⊆ U) (hvN : v ∉ N) (p : ℚ) :
    ∑ A ∈ U.powerset, (if v ∉ A ∧ (A ∩ N).card ≤ 1 then (1 : ℚ) else 0) *
      (p ^ A.card * (1 - p) ^ (U.card - A.card)) =
      (1 - p) ^ (N.card + 1) + (N.card : ℚ) * p * (1 - p) ^ N.card := by
  set T := insert v N
  have hTU : T ⊆ U := Finset.insert_subset hv hNU
  have hTcard : T.card = N.card + 1 := Finset.card_insert_of_notMem hvN
  have hrewrite :
      ∑ A ∈ U.powerset, (if v ∉ A ∧ (A ∩ N).card ≤ 1 then (1 : ℚ) else 0) *
        (p ^ A.card * (1 - p) ^ (U.card - A.card)) =
      ∑ A ∈ U.powerset, (if v ∉ A ∩ T ∧ ((A ∩ T) ∩ N).card ≤ 1 then (1 : ℚ) else 0) *
        (p ^ A.card * (1 - p) ^ (U.card - A.card)) := by
    refine Finset.sum_congr rfl (fun A _ => ?_)
    have hv1 : v ∈ A ∩ T ↔ v ∈ A := by simp [T]
    have hNT : (A ∩ T) ∩ N = A ∩ N := by ext x; simp [T]
    simp only [hv1, hNT]
  rw [hrewrite, sum_powerset_bern_split U T hTU p
    (fun B => if v ∉ B ∧ (B ∩ N).card ≤ 1 then (1 : ℚ) else 0)]
  -- Only subsets B of N with B.card ≤ 1 contribute
  have hfilt :
      ∑ B ∈ T.powerset, (if v ∉ B ∧ (B ∩ N).card ≤ 1 then (1 : ℚ) else 0) *
        (p ^ B.card * (1 - p) ^ (T.card - B.card)) =
      ∑ B ∈ N.powerset.filter (fun B => B.card ≤ 1),
        p ^ B.card * (1 - p) ^ (N.card + 1 - B.card) := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hset : T.powerset.filter (fun B => v ∉ B ∧ (B ∩ N).card ≤ 1) =
        N.powerset.filter (fun B => B.card ≤ 1) := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hBT, hvB, hcard1⟩
        have hBN : B ⊆ N := by
          intro x hx
          have := Finset.mem_insert.mp (hBT hx)
          rcases this with rfl | hxN
          · exact absurd hx hvB
          · exact hxN
        have hinter : B ∩ N = B := Finset.inter_eq_left.mpr hBN
        exact ⟨hBN, hinter ▸ hcard1⟩
      · rintro ⟨hBN, hcard1⟩
        have hvB : v ∉ B := fun h => hvN (hBN h)
        have hinter : B ∩ N = B := Finset.inter_eq_left.mpr hBN
        exact ⟨Finset.Subset.trans hBN (Finset.subset_insert v N), hvB, by rwa [hinter]⟩
    rw [hset]
    refine Finset.sum_congr rfl (fun B _ => ?_)
    rw [hTcard]
  rw [hfilt]
  -- Split into B.card = 0 (B = ∅) and B.card = 1 (B = {u} for u ∈ N)
  have hsplit : N.powerset.filter (fun B => B.card ≤ 1) =
      {∅} ∪ N.image (fun u => ({u} : Finset α)) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hBN, hle⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · rcases Finset.card_eq_one.mp h1 with ⟨u, rfl⟩
        exact Or.inr ⟨u, hBN (Finset.mem_singleton_self u), rfl⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨Finset.empty_subset N, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hu, by simp⟩
  have hdisj : Disjoint ({∅} : Finset (Finset α)) (N.image (fun u => ({u} : Finset α))) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rw [Finset.mem_singleton] at hB1
    rcases Finset.mem_image.mp hB2 with ⟨u, _, hEq⟩
    exact Finset.singleton_ne_empty u (hEq.trans hB1)
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
  rw [Finset.sum_image (fun u _ w _ h => Finset.singleton_injective h)]
  simp only [Finset.card_empty, pow_zero, Nat.sub_zero, one_mul, Finset.card_singleton,
    pow_one, Nat.add_sub_cancel, Finset.sum_const, nsmul_eq_mul]
  ring

end BernoulliPowerset

section TelescopingTail

def gBern (p : ℚ) (d : ℕ) : ℚ :=
  (1 - p) ^ (d + 1) + (d : ℚ) * p * (1 - p) ^ d

def tailBern (p : ℚ) (d : ℕ) : ℚ :=
  (1 - p) ^ d * (2 + ((d : ℚ) - 2) * p) / p

lemma gBern_eq_sub_tailBern (p : ℚ) (hp : p ≠ 0) (d : ℕ) :
    gBern p d = tailBern p d - tailBern p (d + 1) := by
  unfold gBern tailBern
  push_cast
  rw [pow_succ]
  field_simp [hp]
  ring

lemma tailBern_nonneg (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (d : ℕ) (hd : 2 ≤ d) :
    0 ≤ tailBern p d := by
  unfold tailBern
  have h1p : 0 ≤ 1 - p := by linarith
  have hd2 : (0 : ℚ) ≤ (d : ℚ) - 2 := by
    have : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  have hnum : 0 ≤ (1 - p) ^ d * (2 + ((d : ℚ) - 2) * p) :=
    mul_nonneg (pow_nonneg h1p d) (by nlinarith)
  exact div_nonneg hnum (le_of_lt hp0)

lemma sum_gBern_Icc_le (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (D : ℕ) :
    ∑ d ∈ Finset.Icc 3 D, gBern p d ≤ (1 - p) ^ 3 * (2 + p) / p := by
  have htel : ∀ k : ℕ, ∑ d ∈ Finset.Icc 3 (3 + k), gBern p d =
      tailBern p 3 - tailBern p (3 + k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton]
      exact gBern_eq_sub_tailBern p (ne_of_gt hp0) 3
    | succ k ih =>
      have hsplit : Finset.Icc 3 (3 + (k + 1)) = insert (3 + k + 1) (Finset.Icc 3 (3 + k)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : 3 + k + 1 ∉ Finset.Icc 3 (3 + k) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem, ih, gBern_eq_sub_tailBern p (ne_of_gt hp0) (3 + k + 1)]
      have hring : 3 + (k + 1) + 1 = 3 + k + 1 + 1 := by omega
      rw [hring]; ring
  have hT3 : tailBern p 3 = (1 - p) ^ 3 * (2 + p) / p := by
    unfold tailBern; norm_num
  by_cases hD : D < 3
  · have hempty : Finset.Icc 3 D = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, ← hT3]
    exact tailBern_nonneg p hp0 hp1 3 (by omega)
  · have hEq : D = 3 + (D - 3) := by omega
    rw [hEq, htel (D - 3), hT3]
    have hnn := tailBern_nonneg p hp0 hp1 (3 + (D - 3) + 1) (by omega)
    linarith

end TelescopingTail

section UniversalBound

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem pure_bernoulli_universal_bound (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) :
    (gamma2 G : ℚ) ≤
      p * (Fintype.card V : ℚ) + (1 - p) * (lowDegCount G : ℚ) +
        (maxDegMult G : ℚ) * ((1 - p) ^ 3 * (2 + p) / p) := by
  set n := Fintype.card V
  set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  have hLcard : L.card = lowDegCount G := rfl
  let wt : Finset V → ℚ := fun A => p ^ A.card * (1 - p) ^ (n - A.card)
  have hwt_nonneg : ∀ A : Finset V, 0 ≤ wt A := fun A =>
    mul_nonneg (pow_nonneg (le_of_lt hp0) _) (pow_nonneg (by linarith) _)
  have hwt_sum : ∑ A ∈ (Finset.univ : Finset V).powerset, wt A = 1 :=
    sum_powerset_bern Finset.univ p
  let bad : Finset V → Finset V := fun A =>
    (Finset.univ \ L).filter (fun v => v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1)
  let domSet : Finset V → Finset V := fun A => L ∪ A ∪ bad A
  have hdom : ∀ A : Finset V, IsTwoDom G (domSet A) := by
    intro A v hv
    have hvL : v ∉ L := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvA : v ∉ A := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvBad : v ∉ bad A := fun h => hv (Finset.mem_union_right _ h)
    have hge2 : 2 ≤ (A ∩ G.neighborFinset v).card := by
      by_contra hlt
      push Not at hlt
      apply hvBad
      refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩, hvA, ?_⟩
      omega
    have hsub : A ∩ G.neighborFinset v ⊆ (domSet A).filter (G.Adj v) := by
      intro u hu
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hu
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hu.1), hu.2⟩
    exact le_trans hge2 (Finset.card_le_card hsub)
  -- Weighted average bound: gamma2 G ≤ ∑ A, wt A * (domSet A).card
  have havg : (gamma2 G : ℚ) ≤
      ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * ((domSet A).card : ℚ) := by
    calc (gamma2 G : ℚ)
        = (gamma2 G : ℚ) * 1 := (mul_one _).symm
      _ = (gamma2 G : ℚ) * ∑ A ∈ (Finset.univ : Finset V).powerset, wt A := by rw [hwt_sum]
      _ = ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * (gamma2 G : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun A _ => by ring)
      _ ≤ ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * ((domSet A).card : ℚ) := by
          refine Finset.sum_le_sum (fun A _ => ?_)
          exact mul_le_mul_of_nonneg_left
            (by exact_mod_cast gamma2_le_card G (hdom A)) (hwt_nonneg A)
  -- Pointwise indicator upper bound on (domSet A).card
  have hcard_le : ∀ A : Finset V, ((domSet A).card : ℚ) ≤
      (L.card : ℚ) +
        ∑ v ∈ Finset.univ \ L,
          ((if v ∈ A then (1 : ℚ) else 0) +
           (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0)) := by
    intro A
    have hsub : domSet A ⊆ L ∪ ((Finset.univ \ L).filter (fun v => v ∈ A)) ∪ bad A := by
      intro v hv
      rcases Finset.mem_union.mp hv with hLA | hB
      · rcases Finset.mem_union.mp hLA with hL | hA
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hL)
        · by_cases hvL : v ∈ L
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ hvL)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩, hA⟩))
      · exact Finset.mem_union_right _ hB
    have hnat : (domSet A).card ≤
        L.card + ((Finset.univ \ L).filter (fun v => v ∈ A)).card + (bad A).card := by
      calc (domSet A).card
          ≤ (L ∪ ((Finset.univ \ L).filter (fun v => v ∈ A)) ∪ bad A).card :=
            Finset.card_le_card hsub
        _ ≤ (L ∪ ((Finset.univ \ L).filter (fun v => v ∈ A))).card + (bad A).card :=
            Finset.card_union_le _ _
        _ ≤ L.card + ((Finset.univ \ L).filter (fun v => v ∈ A)).card + (bad A).card := by
            have := Finset.card_union_le L ((Finset.univ \ L).filter (fun v => v ∈ A))
            omega
    have hq : ((domSet A).card : ℚ) ≤
        (L.card : ℚ) + (((Finset.univ \ L).filter (fun v => v ∈ A)).card : ℚ) +
          ((bad A).card : ℚ) := by exact_mod_cast hnat
    have h1 : (((Finset.univ \ L).filter (fun v => v ∈ A)).card : ℚ) =
        ∑ v ∈ Finset.univ \ L, (if v ∈ A then (1 : ℚ) else 0) := by
      rw [Finset.sum_boole]
    have h2 : ((bad A).card : ℚ) =
        ∑ v ∈ Finset.univ \ L,
          (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0) := by
      rw [Finset.sum_boole]
    rw [Finset.sum_add_distrib, ← h1, ← h2]
    linarith
  -- Swap sums and evaluate each vertex expectation
  have hexp :
      ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * ((domSet A).card : ℚ) ≤
      (L.card : ℚ) + ∑ v ∈ Finset.univ \ L, (p + gBern p (G.degree v)) := by
    calc ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * ((domSet A).card : ℚ)
        ≤ ∑ A ∈ (Finset.univ : Finset V).powerset, wt A *
            ((L.card : ℚ) + ∑ v ∈ Finset.univ \ L,
              ((if v ∈ A then (1 : ℚ) else 0) +
               (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0))) := by
          refine Finset.sum_le_sum (fun A _ => mul_le_mul_of_nonneg_left (hcard_le A) (hwt_nonneg A))
      _ = (L.card : ℚ) * (∑ A ∈ (Finset.univ : Finset V).powerset, wt A) +
          ∑ v ∈ Finset.univ \ L,
            ((∑ A ∈ (Finset.univ : Finset V).powerset,
                (if v ∈ A then (1 : ℚ) else 0) * wt A) +
             (∑ A ∈ (Finset.univ : Finset V).powerset,
                (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0) * wt A)) := by
          have h1 : ∑ A ∈ (Finset.univ : Finset V).powerset, wt A * (L.card : ℚ) =
              (L.card : ℚ) * ∑ A ∈ (Finset.univ : Finset V).powerset, wt A := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun A _ => by ring)
          have h2 : ∑ A ∈ (Finset.univ : Finset V).powerset,
              wt A * ∑ v ∈ Finset.univ \ L,
                ((if v ∈ A then (1 : ℚ) else 0) +
                 (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0)) =
              ∑ v ∈ Finset.univ \ L,
                ((∑ A ∈ (Finset.univ : Finset V).powerset,
                    (if v ∈ A then (1 : ℚ) else 0) * wt A) +
                 (∑ A ∈ (Finset.univ : Finset V).powerset,
                    (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0) * wt A)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun A _ => by ring)
          rw [Finset.sum_congr rfl (fun A _ => mul_add (wt A) _ _), Finset.sum_add_distrib, h1, h2]
      _ = (L.card : ℚ) + ∑ v ∈ Finset.univ \ L, (p + gBern p (G.degree v)) := by
          rw [hwt_sum, mul_one]
          congr 1
          refine Finset.sum_congr rfl (fun v _ => ?_)
          have hm1 : ∑ A ∈ (Finset.univ : Finset V).powerset,
              (if v ∈ A then (1 : ℚ) else 0) * wt A = p :=
            sum_powerset_mem Finset.univ v (Finset.mem_univ v) p
          have hm2 : ∑ A ∈ (Finset.univ : Finset V).powerset,
              (if v ∉ A ∧ (A ∩ G.neighborFinset v).card ≤ 1 then (1 : ℚ) else 0) * wt A =
              gBern p (G.degree v) := by
            have hvN : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
            have h := sum_powerset_not_mem_and_card_le_one Finset.univ (G.neighborFinset v) v
              (Finset.mem_univ v) (Finset.subset_univ _) hvN p
            simpa [wt, gBern, SimpleGraph.card_neighborFinset_eq_degree] using h
          rw [hm1, hm2]
  -- Group ∑ v ∈ univ \ L, gBern p (G.degree v) by degree d ∈ Icc 3 n
  have hdeg_sum : ∑ v ∈ Finset.univ \ L, gBern p (G.degree v) ≤
      (maxDegMult G : ℚ) * ((1 - p) ^ 3 * (2 + p) / p) := by
    have hmaps : ∀ v ∈ Finset.univ \ L, G.degree v ∈ Finset.Icc 3 n := by
      intro v hv
      rw [Finset.mem_Icc]
      have hnot2 : ¬ G.degree v ≤ 2 := by
        intro h2
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h2⟩)
      have hlt : G.degree v < n := G.degree_lt_card_verts v
      omega
    have hfiber : ∑ v ∈ Finset.univ \ L, gBern p (G.degree v) =
        ∑ d ∈ Finset.Icc 3 n,
          ∑ _v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), gBern p d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun v hv => ?_))
      rw [(Finset.mem_filter.mp hv).2]
    rw [hfiber]
    have hg_nonneg : ∀ d : ℕ, 0 ≤ gBern p d := fun d => by
      unfold gBern
      have h1p : 0 ≤ 1 - p := by linarith
      exact add_nonneg (pow_nonneg h1p _)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (le_of_lt hp0)) (pow_nonneg h1p _))
    calc ∑ d ∈ Finset.Icc 3 n,
            ∑ _v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), gBern p d
        = ∑ d ∈ Finset.Icc 3 n,
            (((Finset.univ \ L).filter (fun v => G.degree v = d)).card : ℚ) * gBern p d := by
          refine Finset.sum_congr rfl (fun d _ => by simp [Finset.sum_const, nsmul_eq_mul])
      _ ≤ ∑ d ∈ Finset.Icc 3 n, (maxDegMult G : ℚ) * gBern p d := by
          refine Finset.sum_le_sum (fun d _ => ?_)
          apply mul_le_mul_of_nonneg_right _ (hg_nonneg d)
          have hsub : (Finset.univ \ L).filter (fun v => G.degree v = d) ⊆
              Finset.univ.filter (fun v => G.degree v = d) :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          have hle : ((Finset.univ \ L).filter (fun v => G.degree v = d)).card ≤ maxDegMult G :=
            le_trans (Finset.card_le_card hsub) (card_filter_deg_eq_le G d)
          exact_mod_cast hle
      _ = (maxDegMult G : ℚ) * ∑ d ∈ Finset.Icc 3 n, gBern p d := (Finset.mul_sum _ _ _).symm
      _ ≤ (maxDegMult G : ℚ) * ((1 - p) ^ 3 * (2 + p) / p) := by
          exact mul_le_mul_of_nonneg_left (sum_gBern_Icc_le p hp0 hp1 n) (Nat.cast_nonneg _)
  -- Combine everything
  have hcard_sdiff : (Finset.univ \ L).card + L.card = n := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    simpa [n] using this
  have hcard_rat : ((Finset.univ \ L).card : ℚ) = (n : ℚ) - (L.card : ℚ) := by
    have : ((Finset.univ \ L).card : ℚ) + (L.card : ℚ) = (n : ℚ) := by exact_mod_cast hcard_sdiff
    linarith
  have hsum_p : ∑ v ∈ Finset.univ \ L, (p + gBern p (G.degree v)) =
      ((Finset.univ \ L).card : ℚ) * p + ∑ v ∈ Finset.univ \ L, gBern p (G.degree v) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  calc (gamma2 G : ℚ)
      ≤ (L.card : ℚ) + ∑ v ∈ Finset.univ \ L, (p + gBern p (G.degree v)) := le_trans havg hexp
    _ = (L.card : ℚ) + ((n : ℚ) - (L.card : ℚ)) * p +
          ∑ v ∈ Finset.univ \ L, gBern p (G.degree v) := by rw [hsum_p, hcard_rat]; ring
    _ ≤ p * (n : ℚ) + (1 - p) * (L.card : ℚ) +
          (maxDegMult G : ℚ) * ((1 - p) ^ 3 * (2 + p) / p) := by linarith
    _ = p * (Fintype.card V : ℚ) + (1 - p) * (lowDegCount G : ℚ) +
          (maxDegMult G : ℚ) * ((1 - p) ^ 3 * (2 + p) / p) := by rw [hLcard]

lemma pure_bernoulli_close_of_ineq
    (q m a : ℕ) (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hineq :
      (m : ℚ) * (4 * p * ((q - 2 : ℕ) : ℚ) + (1 - p) ^ 3 * (2 + p) / p) +
        (1 + 3 * p) * (a : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ))) :
    gamma2 G < m * (q + a) := by
  have hub := pure_bernoulli_universal_bound G p hp0 hp1
  rw [hm, ha] at hub
  have hn' : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
    exact_mod_cast hn
  have hlt : (gamma2 G : ℚ) < ((m * (q + a) : ℕ) : ℚ) := by
    push_cast
    have hpn : p * (Fintype.card V : ℚ) ≤
        p * (4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ))) :=
      mul_le_mul_of_nonneg_left hn' (le_of_lt hp0)
    linarith
  exact_mod_cast hlt

def inBernUniversalInf (q m a : ℕ) : Prop :=
  -- Global `q ≥ 4` families (via `p = 1/4`)
  (4 ≤ q ∧ 18 ≤ m ∧ 2 ≤ a) ∨
  (4 ≤ q ∧ 5 ≤ m ∧ 3 ≤ a) ∨
  (4 ≤ q ∧ 4 ≤ m ∧ 4 ≤ a) ∨
  -- Low-`q` `a = 1` breakthrough (`q = 4, m ≥ 5, a ≥ 1` via `p = 37/100`)
  (q = 4 ∧ 5 ≤ m ∧ 1 ≤ a) ∨
  -- Tighter low-`q` `a ≥ 2` and `a ≥ 3` families
  (q = 4 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (q = 5 ∧ 5 ≤ m ∧ 2 ≤ a) ∨
  (q = 5 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 6 ∧ 7 ≤ m ∧ 2 ≤ a) ∨
  (q = 6 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 7 ∧ 11 ≤ m ∧ 2 ≤ a) ∨
  (q = 8 ∧ 15 ≤ m ∧ 2 ≤ a) ∨
  -- Mid-`q` `a ≥ 2` and `a ≥ 3` families (via `p = 1/5` / `p = 17/100`)
  (10 ≤ q ∧ 16 ≤ m ∧ 2 ≤ a) ∨
  (11 ≤ q ∧ 12 ≤ m ∧ 2 ≤ a) ∨
  (11 ≤ q ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (12 ≤ q ∧ 8 ≤ m ∧ 2 ≤ a) ∨
  (13 ≤ q ∧ 6 ≤ m ∧ 2 ≤ a) ∨
  (14 ≤ q ∧ 5 ≤ m ∧ 2 ≤ a) ∨
  (14 ≤ q ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (15 ≤ q ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (16 ≤ q ∧ 7 ≤ m ∧ 1 ≤ a) ∨
  (16 ≤ q ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (17 ≤ q ∧ 3 ≤ m ∧ 1 ≤ a) ∨
  (17 ≤ q ∧ 2 ≤ m ∧ 3 ≤ a)

theorem pure_bernoulli_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inBernUniversalInf q m a) :
    gamma2 G < m * (q + a) := by
  have hcast : ∀ k : ℕ, 2 ≤ k → ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
    intro k hk; rw [Nat.cast_sub hk]; norm_num
  unfold inBernUniversalInf at hinf
  rcases hinf with
    ⟨hq, hm18, ha2⟩ | ⟨hq, hm5, ha3⟩ | ⟨hq, hm4, ha4⟩ |
    ⟨rfl, hm5, ha1⟩ |
    ⟨rfl, hm3, ha2⟩ | ⟨rfl, hm5, ha2⟩ | ⟨rfl, hm4, ha3⟩ |
    ⟨rfl, hm7, ha2⟩ | ⟨rfl, hm4, ha3⟩ | ⟨rfl, hm11, ha2⟩ | ⟨rfl, hm15, ha2⟩ |
    ⟨hq, hm16, ha2⟩ | ⟨hq, hm12, ha2⟩ | ⟨hq, hm4, ha3⟩ |
    ⟨hq, hm8, ha2⟩ | ⟨hq, hm6, ha2⟩ | ⟨hq, hm5, ha2⟩ | ⟨hq, hm3, ha3⟩ |
    ⟨hq, hm4, ha2⟩ | ⟨hq, hm7, ha1⟩ | ⟨hq, hm3, ha2⟩ | ⟨hq, hm3, ha1⟩ | ⟨hq, hm2, ha3⟩
  · -- 4 ≤ q, 18 ≤ m, 2 ≤ a (p = 1/4)
    apply pure_bernoulli_close_of_ineq G q m a (1 / 4) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm18
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 4 ≤ q, 5 ≤ m, 3 ≤ a (p = 1/4)
    apply pure_bernoulli_close_of_ineq G q m a (1 / 4) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm5
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at *; nlinarith
  · -- 4 ≤ q, 4 ≤ m, 4 ≤ a (p = 1/4)
    apply pure_bernoulli_close_of_ineq G q m a (1 / 4) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm4
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha4
    push_cast at *; nlinarith
  · -- q = 4, 5 ≤ m, 1 ≤ a (p = 37/100)
    apply pure_bernoulli_close_of_ineq G 4 m a (37 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm5
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha1
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 4, 3 ≤ m, 2 ≤ a (p = 36/100)
    apply pure_bernoulli_close_of_ineq G 4 m a (36 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm3
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 5, 5 ≤ m, 2 ≤ a (p = 3/10)
    apply pure_bernoulli_close_of_ineq G 5 m a (3 / 10) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm5
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 5, 4 ≤ m, 3 ≤ a (p = 26/100)
    apply pure_bernoulli_close_of_ineq G 5 m a (26 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm4
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 6, 7 ≤ m, 2 ≤ a (p = 3/10)
    apply pure_bernoulli_close_of_ineq G 6 m a (3 / 10) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm7
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 6, 4 ≤ m, 3 ≤ a (p = 27/100)
    apply pure_bernoulli_close_of_ineq G 6 m a (27 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm4
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 7, 11 ≤ m, 2 ≤ a (p = 27/100)
    apply pure_bernoulli_close_of_ineq G 7 m a (27 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm11
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at hm' ha'; norm_num; nlinarith
  · -- q = 8, 15 ≤ m, 2 ≤ a (p = 26/100)
    apply pure_bernoulli_close_of_ineq G 8 m a (26 / 100) (by norm_num) (by norm_num) hm ha hn
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm15
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at hm' ha'; norm_num; nlinarith
  · -- 10 ≤ q, 16 ≤ m, 2 ≤ a (p = 23/100)
    apply pure_bernoulli_close_of_ineq G q m a (23 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm16
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 11 ≤ q, 12 ≤ m, 2 ≤ a (p = 22/100)
    apply pure_bernoulli_close_of_ineq G q m a (22 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm12
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 11 ≤ q, 4 ≤ m, 3 ≤ a (p = 21/100)
    apply pure_bernoulli_close_of_ineq G q m a (21 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm4
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at *; nlinarith
  · -- 12 ≤ q, 8 ≤ m, 2 ≤ a (p = 21/100)
    apply pure_bernoulli_close_of_ineq G q m a (21 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm8
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 13 ≤ q, 6 ≤ m, 2 ≤ a (p = 1/5)
    apply pure_bernoulli_close_of_ineq G q m a (1 / 5) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm6
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 14 ≤ q, 5 ≤ m, 2 ≤ a (p = 18/100)
    apply pure_bernoulli_close_of_ineq G q m a (18 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm5
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 14 ≤ q, 3 ≤ m, 3 ≤ a (p = 17/100)
    apply pure_bernoulli_close_of_ineq G q m a (17 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm3
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at *; nlinarith
  · -- 15 ≤ q, 4 ≤ m, 2 ≤ a (p = 17/100)
    apply pure_bernoulli_close_of_ineq G q m a (17 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm4
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 16 ≤ q, 7 ≤ m, 1 ≤ a (p = 18/100)
    apply pure_bernoulli_close_of_ineq G q m a (18 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm7
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha1
    push_cast at *; nlinarith
  · -- 16 ≤ q, 3 ≤ m, 2 ≤ a (p = 16/100)
    apply pure_bernoulli_close_of_ineq G q m a (16 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm3
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha2
    push_cast at *; nlinarith
  · -- 17 ≤ q, 3 ≤ m, 1 ≤ a (p = 18/100)
    apply pure_bernoulli_close_of_ineq G q m a (18 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm3
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha1
    push_cast at *; nlinarith
  · -- 17 ≤ q, 2 ≤ m, 3 ≤ a (p = 15/100)
    apply pure_bernoulli_close_of_ineq G q m a (15 / 100) (by norm_num) (by norm_num) hm ha hn
    rw [hcast q (by omega)]
    have hq' := (Nat.cast_le (α := ℚ)).mpr hq
    have hm' := (Nat.cast_le (α := ℚ)).mpr hm2
    have ha' := (Nat.cast_le (α := ℚ)).mpr ha3
    push_cast at *; nlinarith

end UniversalBound

end WrittenOnTheWall.QuartileTwoDomination.BernUniversal
