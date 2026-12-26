module
public import Mathlib
public import QuartileTwoDomination.Core

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core

section RationalHelpers

def gOutQ (d : ℕ) : ℚ :=
  (5 / 6 : ℚ) ^ d + (d : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1)

def pGe1Q (z : ℕ) : ℚ :=
  1 - (5 / 6 : ℚ) ^ z

def pGe2Q (z : ℕ) : ℚ :=
  if z ≤ 1 then 0 else 1 - (5 / 6 : ℚ) ^ z - (z : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ (z - 1)

def hValQ (d : ℕ) : ℚ :=
  if d ≤ 9 then gOutQ d - 1 / 6 else (5 / 6 : ℚ) * gOutQ d

def tailT (k : ℕ) : ℚ :=
  ((k : ℚ) + 10) * (5 / 6 : ℚ) ^ k

lemma gOutQ_nonneg (d : ℕ) : 0 ≤ gOutQ d := by
  unfold gOutQ; positivity

lemma pGe1Q_mono {a b : ℕ} (h : a ≤ b) : pGe1Q a ≤ pGe1Q b := by
  unfold pGe1Q
  have hpow : (5 / 6 : ℚ) ^ b ≤ (5 / 6 : ℚ) ^ a :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith

lemma pGe2Q_succ_ge (z : ℕ) : pGe2Q z ≤ pGe2Q (z + 1) := by
  unfold pGe2Q
  by_cases hz0 : z = 0
  · subst hz0; norm_num
  · by_cases hz1 : z = 1
    · subst hz1; norm_num
    · have hge2 : ¬ z ≤ 1 := by omega
      have hge2' : ¬ z + 1 ≤ 1 := by omega
      simp only [hge2, hge2', ↓reduceIte, Nat.add_sub_cancel]
      have hzpow : (5 / 6 : ℚ) ^ z = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (z - 1) := by
        cases z with
        | zero => omega
        | succ k => simp [pow_succ']
      have hzpow1 : (5 / 6 : ℚ) ^ (z + 1) = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ z := by
        rw [pow_succ']
      have hnonneg : (0 : ℚ) ≤ (5 / 6 : ℚ) ^ (z - 1) := by positivity
      rw [hzpow1, hzpow]
      push_cast
      nlinarith

lemma pGe2Q_mono {a b : ℕ} (h : a ≤ b) : pGe2Q a ≤ pGe2Q b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (pGe2Q_succ_ge _)

lemma pGe2Q_8_val : pGe2Q 8 = 663991 / 1679616 := by
  unfold pGe2Q; norm_num

lemma tri_bound (t : ℕ) (ht : t ≤ 8) :
    (t : ℚ) * (pGe1Q (8 - t) - pGe2Q 8) ≤ 2 / 3 := by
  interval_cases t <;> unfold pGe1Q pGe2Q <;> norm_num

lemma hValQ_nonneg (d : ℕ) (hd : 3 ≤ d) : 0 ≤ hValQ d := by
  unfold hValQ
  by_cases h9 : d ≤ 9
  · simp only [h9, ↓reduceIte]
    interval_cases d <;> unfold gOutQ <;> norm_num
  · simp only [h9, ↓reduceIte]
    have := gOutQ_nonneg d; linarith

lemma tailT_sub_succ (k : ℕ) (hk : 1 ≤ k) :
    tailT k - tailT (k + 1) = (5 / 6 : ℚ) * gOutQ k := by
  unfold tailT gOutQ
  have hk1 : (5 / 6 : ℚ) ^ k = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [pow_succ']
  rw [pow_succ', hk1]
  push_cast
  ring

lemma sum_hValQ_Ico_le (N : ℕ) (hN : 10 ≤ N) :
    ∑ d ∈ Finset.Ico 10 N, (5 / 6 : ℚ) * gOutQ d ≤ tailT 10 := by
  have htel : ∑ d ∈ Finset.Ico 10 N, (5 / 6 : ℚ) * gOutQ d = tailT 10 - tailT N := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih, ← tailT_sub_succ k (by omega)]
      ring
  rw [htel]
  have hpos : 0 ≤ tailT N := by unfold tailT; positivity
  linarith

lemma total_const_lt_18 :
    (64 / 6 : ℚ) + (∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10 < 18 := by
  have hIcc : Finset.Icc 3 9 = {3, 4, 5, 6, 7, 8, 9} := by decide
  have hsum : ∑ d ∈ Finset.Icc 3 9, hValQ d =
      hValQ 3 + hValQ 4 + hValQ 5 + hValQ 6 + hValQ 7 + hValQ 8 + hValQ 9 := by
    rw [hIcc]; simp [add_assoc]
  rw [hsum]
  unfold hValQ gOutQ tailT
  norm_num

end RationalHelpers

section AlgebraicBounds

/-- Helper: `c1_coef(e)` for `e ∈ {1, 2, 3, 4}`. -/
def c1Coef (e : ℕ) : ℚ :=
  if e = 1 then 1 else ((e : ℚ) / ((e : ℚ) - 1)) * pGe2Q 8

/-- Simplified upper bound on `Pr[v ∈ P_bad]` when `s = 0, 1 ≤ e ≤ 4, r = d - e`. -/
def ubS0 (d e : ℕ) : ℚ :=
  let r := d - e
  (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ r * c1Coef e +
    (if 1 ≤ r then (5 / 6 : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ (r - 1) *
      ((r : ℚ) * pGe2Q 8 + 2 / 3) else 0)

/-- For all `d ≥ 10` and `1 ≤ e ≤ 4`, `ubS0 d e ≤ (5/6) * gOutQ d`. -/
lemma ubS0_le_hi (d e : ℕ) (hd : 10 ≤ d) (he1 : 1 ≤ e) (he4 : e ≤ 4) :
    ubS0 d e ≤ (5 / 6 : ℚ) * gOutQ d := by
  unfold ubS0 gOutQ
  have hr1 : 1 ≤ d - e := by omega
  simp only [hr1, ↓reduceIte]
  have hpow_d : (5 / 6 : ℚ) ^ d = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1) := by
    cases d with | zero => omega | succ k => simp [pow_succ']
  have hpow_r : (5 / 6 : ℚ) ^ (d - e) = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - e - 1) := by
    have hsub : (d - e - 1) + 1 = d - e := by omega
    conv_lhs => rw [← hsub, pow_succ']
  have hpow_rel : (5 / 6 : ℚ) ^ (d - 1) = (5 / 6 : ℚ) ^ e * (5 / 6 : ℚ) ^ (d - e - 1) := by
    rw [← pow_add]; congr 1; omega
  have hpos : (0 : ℚ) ≤ (5 / 6 : ℚ) ^ (d - e - 1) := by positivity
  rw [hpow_d, hpow_r, hpow_rel]
  have hd_cast : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
  have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
  rw [hsub_cast]
  have hlin : (5 / 6 : ℚ) * (5 / 6 : ℚ) * c1Coef e +
      (5 / 6 : ℚ) * (1 / 6 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2Q 8 + 2 / 3) ≤
      (5 / 6 : ℚ) * ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ e + (d : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ e) := by
    interval_cases e <;> unfold c1Coef pGe2Q <;> norm_num <;> linarith
  have hmul := mul_le_mul_of_nonneg_right hlin hpos
  linarith

/-- For all `d ≥ 10` and `0 ≤ e ≤ 4`, `s = 1` gives `Pr[v ∈ P_bad] ≤ (5/6) * gOutQ d`. -/
lemma ubS1_le_hi (d e : ℕ) (hd : 10 ≤ d) (he4 : e ≤ 4) :
    (if e = 0 then (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1)
     else (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1 - e) * pGe2Q 8) ≤ (5 / 6 : ℚ) * gOutQ d := by
  unfold gOutQ
  have hpow_d : (5 / 6 : ℚ) ^ d = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1) := by
    cases d with | zero => omega | succ k => simp [pow_succ']
  rw [hpow_d]
  by_cases he0 : e = 0
  · subst he0; simp only [↓reduceIte]
    have hpos : (0 : ℚ) ≤ (5 / 6 : ℚ) ^ (d - 1) := by positivity
    have hd_cast : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    nlinarith
  · simp only [he0, ↓reduceIte]
    have hpow_rel : (5 / 6 : ℚ) ^ (d - 1) = (5 / 6 : ℚ) ^ e * (5 / 6 : ℚ) ^ (d - 1 - e) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_rel]
    have hpos : (0 : ℚ) ≤ (5 / 6 : ℚ) ^ (d - 1 - e) := by positivity
    have hd_cast : (10 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have he1 : 1 ≤ e := by omega
    have hlin : (5 / 6 : ℚ) * pGe2Q 8 ≤ (5 / 6 : ℚ) * ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ e +
        (d : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ e) := by
      interval_cases e <;> unfold pGe2Q <;> norm_num <;> linarith
    have hmul := mul_le_mul_of_nonneg_right hlin hpos
    linarith

/-- For `3 ≤ d ≤ 9` and `1 ≤ e ≤ 4`, `e ≤ d`: `ubS0 d e ≤ gOutQ d - 1/6`. -/
lemma ubS0_le_lo (d e : ℕ) (hd3 : 3 ≤ d) (hd9 : d ≤ 9) (he1 : 1 ≤ e) (he4 : e ≤ 4) (hed : e ≤ d) :
    ubS0 d e ≤ gOutQ d - 1 / 6 := by
  interval_cases d <;> interval_cases e <;>
    first | omega | (unfold ubS0 c1Coef pGe2Q gOutQ; norm_num)

/-- For `3 ≤ d ≤ 9`, `s = 1`, `e ≤ 4`, `1 + e ≤ d`: `ubS1 + 1/6 ≤ gOutQ d - 1/6`. -/
lemma ubS1_le_lo (d e : ℕ) (hd3 : 3 ≤ d) (hd9 : d ≤ 9) (he4 : e ≤ 4) (hed : 1 + e ≤ d) :
    (if e = 0 then (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1)
     else (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (d - 1 - e) * pGe2Q 8) + 1 / 6 ≤ gOutQ d - 1 / 6 := by
  interval_cases d <;> interval_cases e <;>
    first | omega | (unfold pGe2Q gOutQ; norm_num)

/-- For `3 ≤ d ≤ 9`: `1/6 ≤ gOutQ d - 1/6` (covers `S ∩ U₀` and `R \ S` with `s ≥ 2`). -/
lemma sixth_le_hValQ_lo (d : ℕ) (hd3 : 3 ≤ d) (hd9 : d ≤ 9) :
    (1 / 6 : ℚ) ≤ gOutQ d - 1 / 6 := by
  interval_cases d <;> unfold gOutQ <;> norm_num

end AlgebraicBounds

section BernoulliPowerset

variable {V : Type} [DecidableEq V]

/-- Total weight `∑_{A ⊆ P} 5^(|P| - |A|) = 6^|P|`. -/
lemma sum_powerset_weight (P : Finset V) :
    ∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card) = 6 ^ P.card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
      have h1 : ∑ A ∈ s.powerset, (5 : ℕ) ^ ((insert a s).card - A.card) =
          5 * ∑ A ∈ s.powerset, (5 : ℕ) ^ (s.card - A.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        rw [hcard, show s.card + 1 - A.card = (s.card - A.card) + 1 by omega, pow_succ']
      have h2 : ∑ A ∈ s.powerset.image (insert a), (5 : ℕ) ^ ((insert a s).card - A.card) =
          ∑ A ∈ s.powerset, (5 : ℕ) ^ (s.card - A.card) := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl (fun A hA => ?_)
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          rw [hcard, Finset.card_insert_of_notMem haA, Nat.add_sub_add_right]
        · intro A hA B hB hEq
          have haA : a ∉ A := fun h => ha (Finset.mem_powerset.mp hA h)
          have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert haA, Finset.erase_insert haB] using this
      rw [h1, h2, ih, hcard, pow_succ']
      ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self a B))

/-- Exact weight of `{A ⊆ P : A ∩ B = B0}` for `B0 ⊆ B ⊆ P`. -/
lemma sum_powerset_restrict (P B B0 : Finset V) (hBP : B ⊆ P) (hB0 : B0 ⊆ B) :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0), (5 : ℕ) ^ (P.card - A.card) =
      5 ^ (B.card - B0.card) * 6 ^ (P.card - B.card) := by
  set Q := P \ B
  have hQcard : Q.card = P.card - B.card := Finset.card_sdiff_of_subset hBP
  have hdisj_BQ : Disjoint B Q := Finset.disjoint_sdiff
  have hdisj_B0Q : Disjoint B0 Q := Disjoint.mono_left hB0 hdisj_BQ
  have hB0_le : B0.card ≤ B.card := Finset.card_le_card hB0
  have hB_le : B.card ≤ P.card := Finset.card_le_card hBP
  have hbij : ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0), (5 : ℕ) ^ (P.card - A.card) =
      ∑ C ∈ Q.powerset, (5 : ℕ) ^ (B.card - B0.card) * (5 : ℕ) ^ (Q.card - C.card) := by
    refine Finset.sum_nbij (fun A => A \ B) ?_ ?_ ?_ ?_
    · intro A hA
      have hAP : A ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hAP Subset.rfl)
    · intro A1 hA1 A2 hA2 hEq
      have e1 : A1 ∩ B = B0 := (Finset.mem_filter.mp hA1).2
      have e2 : A2 ∩ B = B0 := (Finset.mem_filter.mp hA2).2
      have h1 : A1 = (A1 \ B) ∪ (A1 ∩ B) := (Finset.sdiff_union_inter A1 B).symm
      have h2 : A2 = (A2 \ B) ∪ (A2 ∩ B) := (Finset.sdiff_union_inter A2 B).symm
      dsimp only at hEq; rw [h1, h2, hEq, e1, e2]
    · intro C hC
      have hCQ : C ⊆ Q := Finset.mem_powerset.mp hC
      refine ⟨C ∪ B0, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · exact Finset.union_subset (Subset.trans hCQ Finset.sdiff_subset) (Subset.trans hB0 hBP)
        · ext x; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxC | hxB0, hxB⟩
            · exact absurd hxB (Finset.mem_sdiff.mp (hCQ hxC)).2
            · exact hxB0
          · intro hxB0; exact ⟨Or.inr hxB0, hB0 hxB0⟩
      · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxC | hxB0, hxB⟩
          · exact hxC
          · exact absurd (hB0 hxB0) hxB
        · intro hxC; exact ⟨Or.inl hxC, (Finset.mem_sdiff.mp (hCQ hxC)).2⟩
    · intro A hA
      have hAP : A ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hAB : A ∩ B = B0 := (Finset.mem_filter.mp hA).2
      have hCsub : A \ B ⊆ Q := Finset.sdiff_subset_sdiff hAP Subset.rfl
      have hCle : (A \ B).card ≤ Q.card := Finset.card_le_card hCsub
      have hAcard : A.card = (A \ B).card + B0.card := by
        have h := Finset.card_sdiff_add_card_inter A B
        rw [hAB] at h; exact h.symm
      rw [← pow_add]
      congr 1
      omega
  rw [hbij, ← Finset.mul_sum, sum_powerset_weight, hQcard]

/-- Weight of `{A ⊆ P : A ∩ B = B0 ∧ 1 ≤ |A ∩ Z|}` for disjoint `B, Z ⊆ P`. -/
lemma sum_powerset_restrict_ge1 (P B B0 Z : Finset V)
    (hBP : B ⊆ P) (hZP : Z ⊆ P) (hdisj : Disjoint B Z) (hB0 : B0 ⊆ B) :
    ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ 1 ≤ (A ∩ Z).card),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
      (1 / 6 : ℚ) ^ B0.card * (5 / 6 : ℚ) ^ (B.card - B0.card) * pGe1Q Z.card := by
  set F := P.powerset.filter (fun A => A ∩ B = B0)
  set F0 := P.powerset.filter (fun A => A ∩ B = B0 ∧ (A ∩ Z).card = 0)
  set F1 := P.powerset.filter (fun A => A ∩ B = B0 ∧ 1 ≤ (A ∩ Z).card)
  have hF_eq : F = F0 ∪ F1 := by
    ext A; simp only [F, F0, F1, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases hc : (A ∩ Z).card = 0
      · exact Or.inl ⟨h.1, h.2, hc⟩
      · exact Or.inr ⟨h.1, h.2, by omega⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
  have hdisj01 : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]; intro A h0 h1
    have := (Finset.mem_filter.mp h0).2.2
    have := (Finset.mem_filter.mp h1).2.2
    omega
  have hF0_eq : F0 = P.powerset.filter (fun A => A ∩ (B ∪ Z) = B0) := by
    ext A; simp only [F0, Finset.mem_filter, Finset.card_eq_zero]
    constructor
    · rintro ⟨hA, hAB, hAZ⟩
      refine ⟨hA, ?_⟩
      rw [Finset.inter_union_distrib_left, hAB, hAZ, Finset.union_empty]
    · rintro ⟨hA, hABZ⟩
      refine ⟨hA, ?_, ?_⟩
      · ext x; simp only [Finset.mem_inter]
        constructor
        · rintro ⟨hxA, hxB⟩
          have : x ∈ A ∩ (B ∪ Z) := Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_left Z hxB⟩
          rwa [hABZ] at this
        · intro hx0
          have : x ∈ A ∩ (B ∪ Z) := hABZ.symm ▸ hx0
          exact ⟨(Finset.mem_inter.mp this).1, hB0 hx0⟩
      · ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hxA hxZ
        have : x ∈ A ∩ (B ∪ Z) := Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_right B hxZ⟩
        rw [hABZ] at this
        exact Finset.disjoint_left.mp hdisj (hB0 this) hxZ
  have hsumF : ∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) =
      5 ^ (B.card - B0.card) * 6 ^ (P.card - B.card) :=
    sum_powerset_restrict P B B0 hBP hB0
  have hsumF0 : ∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) =
      5 ^ (B.card + Z.card - B0.card) * 6 ^ (P.card - (B.card + Z.card)) := by
    rw [hF0_eq, sum_powerset_restrict P (B ∪ Z) B0 (Finset.union_subset hBP hZP)
      (Subset.trans hB0 Finset.subset_union_left), Finset.card_union_of_disjoint hdisj]
  have hsum_add : (∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card)) +
      (∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card)) = ∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) := by
    rw [hF_eq, Finset.sum_union hdisj01]
  have hBZ_le : B.card + Z.card ≤ P.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hBP hZP)
  have hB0_le : B0.card ≤ B.card := Finset.card_le_card hB0
  have hF1_rat : ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) =
      ((5 : ℚ) ^ (B.card - B0.card)) * (6 : ℚ) ^ (P.card - B.card) -
      ((5 : ℚ) ^ (B.card + Z.card - B0.card)) * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
    have hcast : ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) +
        ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) =
        ((∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) := by exact_mod_cast hsum_add
    rw [hsumF, hsumF0] at hcast
    push_cast at hcast ⊢
    linarith
  rw [hF1_rat]
  unfold pGe1Q
  have h6ne : (6 : ℚ) ≠ 0 := by norm_num
  have h6P : (6 : ℚ) ^ P.card = (6 : ℚ) ^ B0.card * (6 : ℚ) ^ (B.card - B0.card) *
      (6 : ℚ) ^ Z.card * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have h6PB : (6 : ℚ) ^ (P.card - B.card) = (6 : ℚ) ^ Z.card * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
    rw [← pow_add]; congr 1; omega
  have h5BZ : (5 : ℚ) ^ (B.card + Z.card - B0.card) = (5 : ℚ) ^ (B.card - B0.card) * (5 : ℚ) ^ Z.card := by
    rw [← pow_add]; congr 1; omega
  rw [h6PB, h5BZ, h6P]
  have hp1 : (6 : ℚ) ^ B0.card ≠ 0 := by positivity
  have hp2 : (6 : ℚ) ^ (B.card - B0.card) ≠ 0 := by positivity
  have hp3 : (6 : ℚ) ^ Z.card ≠ 0 := by positivity
  have hp4 : (6 : ℚ) ^ (P.card - (B.card + Z.card)) ≠ 0 := by positivity
  rw [div_pow, div_pow, div_pow]
  field_simp
  ring

/-- Weight of `{A ⊆ P : A ∩ B = B0 ∧ 2 ≤ |A ∩ Z|}` for disjoint `B, Z ⊆ P`. -/
lemma sum_powerset_restrict_ge2 (P B B0 Z : Finset V)
    (hBP : B ⊆ P) (hZP : Z ⊆ P) (hdisj : Disjoint B Z) (hB0 : B0 ⊆ B) :
    ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ 2 ≤ (A ∩ Z).card),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
      (1 / 6 : ℚ) ^ B0.card * (5 / 6 : ℚ) ^ (B.card - B0.card) * pGe2Q Z.card := by
  by_cases hZ1 : Z.card ≤ 1
  · have hemp : P.powerset.filter (fun A => A ∩ B = B0 ∧ 2 ≤ (A ∩ Z).card) = ∅ := by
      ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro _ _ h2
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := Z))
      omega
    rw [hemp]; unfold pGe2Q; simp [hZ1]
  · set F := P.powerset.filter (fun A => A ∩ B = B0)
    set F0 := P.powerset.filter (fun A => A ∩ B = B0 ∧ (A ∩ Z).card = 0)
    set F1 := P.powerset.filter (fun A => A ∩ B = B0 ∧ (A ∩ Z).card = 1)
    set F2 := P.powerset.filter (fun A => A ∩ B = B0 ∧ 2 ≤ (A ∩ Z).card)
    have hF_eq : F = (F0 ∪ F1) ∪ F2 := by
      ext A; simp only [F, F0, F1, F2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases h0 : (A ∩ Z).card = 0
        · exact Or.inl (Or.inl ⟨h.1, h.2, h0⟩)
        · by_cases h1 : (A ∩ Z).card = 1
          · exact Or.inl (Or.inr ⟨h.1, h.2, h1⟩)
          · exact Or.inr ⟨h.1, h.2, by omega⟩
      · rintro ((⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
    have hd01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]; intro A h0 h1
      have := (Finset.mem_filter.mp h0).2.2; have := (Finset.mem_filter.mp h1).2.2; omega
    have hd01_2 : Disjoint (F0 ∪ F1) F2 := by
      rw [Finset.disjoint_left]; intro A h01 h2
      have h2' := (Finset.mem_filter.mp h2).2.2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2.2; omega
      · have := (Finset.mem_filter.mp h1).2.2; omega
    have hF0_eq : F0 = P.powerset.filter (fun A => A ∩ (B ∪ Z) = B0) := by
      ext A; simp only [F0, Finset.mem_filter, Finset.card_eq_zero]
      constructor
      · rintro ⟨hA, hAB, hAZ⟩
        exact ⟨hA, by rw [Finset.inter_union_distrib_left, hAB, hAZ, Finset.union_empty]⟩
      · rintro ⟨hA, hABZ⟩
        refine ⟨hA, ?_, ?_⟩
        · ext x; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hxA, hxB⟩
            have : x ∈ A ∩ (B ∪ Z) := Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_left Z hxB⟩
            rwa [hABZ] at this
          · intro hx0
            exact ⟨(Finset.mem_inter.mp (hABZ.symm ▸ hx0)).1, hB0 hx0⟩
        · ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
          intro hxA hxZ
          have : x ∈ A ∩ (B ∪ Z) := Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_right B hxZ⟩
          rw [hABZ] at this
          exact Finset.disjoint_left.mp hdisj (hB0 this) hxZ
    have hF1_eq : F1 = Z.biUnion (fun z => P.powerset.filter (fun A => A ∩ (B ∪ Z) = insert z B0)) := by
      ext A; simp only [F1, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨hA, hAB, hcard1⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hzZ : z ∈ Z := (Finset.mem_inter.mp (hz.symm ▸ Finset.mem_singleton_self z)).2
        refine ⟨z, hzZ, hA, ?_⟩
        rw [Finset.inter_union_distrib_left, hAB, hz, Finset.union_comm, Finset.singleton_union]
      · rintro ⟨z, hzZ, hA, hABZ⟩
        have hz_notB : z ∉ B := Finset.disjoint_right.mp hdisj hzZ
        have hAB : A ∩ B = B0 := by
          ext x; simp only [Finset.mem_inter]
          constructor
          · rintro ⟨hxA, hxB⟩
            have : x ∈ insert z B0 := hABZ ▸ Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_left Z hxB⟩
            rcases Finset.mem_insert.mp this with rfl | hx0
            · exact absurd hxB hz_notB
            · exact hx0
          · intro hx0
            have : x ∈ A ∩ (B ∪ Z) := hABZ.symm ▸ Finset.mem_insert_of_mem hx0
            exact ⟨(Finset.mem_inter.mp this).1, hB0 hx0⟩
        have hAZ : A ∩ Z = {z} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxA, hxZ⟩
            have : x ∈ insert z B0 := hABZ ▸ Finset.mem_inter.mpr ⟨hxA, Finset.mem_union_right B hxZ⟩
            rcases Finset.mem_insert.mp this with rfl | hx0
            · rfl
            · exact absurd hxZ (Finset.disjoint_left.mp hdisj (hB0 hx0))
          · rintro rfl
            have : x ∈ A ∩ (B ∪ Z) := hABZ.symm ▸ Finset.mem_insert_self x B0
            exact ⟨(Finset.mem_inter.mp this).1, hzZ⟩
        exact ⟨hA, hAB, by rw [hAZ]; simp⟩
    have hsumF : ∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) =
        5 ^ (B.card - B0.card) * 6 ^ (P.card - B.card) :=
      sum_powerset_restrict P B B0 hBP hB0
    have hsumF0 : ∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) =
        5 ^ (B.card + Z.card - B0.card) * 6 ^ (P.card - (B.card + Z.card)) := by
      rw [hF0_eq, sum_powerset_restrict P (B ∪ Z) B0 (Finset.union_subset hBP hZP)
        (Subset.trans hB0 Finset.subset_union_left), Finset.card_union_of_disjoint hdisj]
    have hsumF1 : ∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) =
        Z.card * 5 ^ (B.card + Z.card - (B0.card + 1)) * 6 ^ (P.card - (B.card + Z.card)) := by
      rw [hF1_eq, Finset.sum_biUnion]
      · have hterm : ∀ z ∈ Z,
            ∑ A ∈ P.powerset.filter (fun A => A ∩ (B ∪ Z) = insert z B0),
              (5 : ℕ) ^ (P.card - A.card) =
            5 ^ (B.card + Z.card - (B0.card + 1)) * 6 ^ (P.card - (B.card + Z.card)) := by
          intro z hzZ
          have hz_notB0 : z ∉ B0 := fun h => Finset.disjoint_left.mp hdisj (hB0 h) hzZ
          have hsub : insert z B0 ⊆ B ∪ Z :=
            Finset.insert_subset (Finset.mem_union_right B hzZ) (Subset.trans hB0 Finset.subset_union_left)
          rw [sum_powerset_restrict P (B ∪ Z) (insert z B0) (Finset.union_subset hBP hZP) hsub,
              Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hz_notB0]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
      · intro z1 hz1 z2 hz2 hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro A h1 h2
        have e1 : A ∩ (B ∪ Z) = insert z1 B0 := (Finset.mem_filter.mp h1).2
        have e2 : A ∩ (B ∪ Z) = insert z2 B0 := (Finset.mem_filter.mp h2).2
        have : z1 ∈ insert z2 B0 := e2 ▸ e1.symm ▸ Finset.mem_insert_self z1 B0
        rcases Finset.mem_insert.mp this with rfl | hz1B0
        · exact hne rfl
        · exact Finset.disjoint_left.mp hdisj (hB0 hz1B0) hz1
    have hsum_add : (∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card)) +
        (∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card)) +
        (∑ A ∈ F2, (5 : ℕ) ^ (P.card - A.card)) = ∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) := by
      rw [hF_eq, Finset.sum_union hd01_2, Finset.sum_union hd01]
    have hBZ_le : B.card + Z.card ≤ P.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hBP hZP)
    have hB0_le : B0.card ≤ B.card := Finset.card_le_card hB0
    have hF2_rat : ((∑ A ∈ F2, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) =
        (5 : ℚ) ^ (B.card - B0.card) * (6 : ℚ) ^ (P.card - B.card) -
        (5 : ℚ) ^ (B.card + Z.card - B0.card) * (6 : ℚ) ^ (P.card - (B.card + Z.card)) -
        (Z.card : ℚ) * (5 : ℚ) ^ (B.card + Z.card - (B0.card + 1)) * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
      have hcast : ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) +
          ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) +
          ((∑ A ∈ F2, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) =
          ((∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) := by exact_mod_cast hsum_add
      rw [hsumF, hsumF0, hsumF1] at hcast
      push_cast at hcast ⊢
      linarith
    rw [hF2_rat]
    unfold pGe2Q
    simp only [hZ1, ↓reduceIte]
    have h6P : (6 : ℚ) ^ P.card = (6 : ℚ) ^ B0.card * (6 : ℚ) ^ (B.card - B0.card) *
        (6 : ℚ) ^ Z.card * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
      rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    have h6PB : (6 : ℚ) ^ (P.card - B.card) = (6 : ℚ) ^ Z.card * (6 : ℚ) ^ (P.card - (B.card + Z.card)) := by
      rw [← pow_add]; congr 1; omega
    have h5BZ : (5 : ℚ) ^ (B.card + Z.card - B0.card) = (5 : ℚ) ^ (B.card - B0.card) * (5 : ℚ) ^ Z.card := by
      rw [← pow_add]; congr 1; omega
    have h5BZ1 : (5 : ℚ) ^ (B.card + Z.card - (B0.card + 1)) =
        (5 : ℚ) ^ (B.card - B0.card) * (5 : ℚ) ^ (Z.card - 1) := by
      rw [← pow_add]; congr 1; omega
    have h6Z : (6 : ℚ) ^ Z.card = 6 * (6 : ℚ) ^ (Z.card - 1) := by
      cases hc : Z.card with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [h6PB, h5BZ, h5BZ1, h6P]
    have hp1 : (6 : ℚ) ^ B0.card ≠ 0 := by positivity
    have hp2 : (6 : ℚ) ^ (B.card - B0.card) ≠ 0 := by positivity
    have hp3 : (6 : ℚ) ^ Z.card ≠ 0 := by positivity
    have hp4 : (6 : ℚ) ^ (P.card - (B.card + Z.card)) ≠ 0 := by positivity
    have hp5 : (6 : ℚ) ^ (Z.card - 1) ≠ 0 := by positivity
    rw [div_pow, div_pow, div_pow, div_pow, h6Z]
    field_simp
    ring

end BernoulliPowerset

section HubPoolDom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def lowPool (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => 3 ≤ G.degree v ∧ G.degree v ≤ 9)

def coveredBy (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  (lowPool G).filter (fun u => u ∈ S ∨ ∃ x ∈ S, G.Adj x u)

lemma exists_greedy_hubs :
    ∃ S : Finset V,
      5 * S.card ≤ (coveredBy G S).card ∧
      ∀ x : V, x ∉ S → ((lowPool G \ coveredBy G S).filter (G.Adj x)).card ≤ 4 := by
  have hstep : ∀ k : ℕ, ∀ S : Finset V,
      5 * S.card ≤ (coveredBy G S).card →
      Fintype.card V - S.card ≤ k →
      ∃ S' : Finset V,
        5 * S'.card ≤ (coveredBy G S').card ∧
        ∀ x : V, x ∉ S' → ((lowPool G \ coveredBy G S').filter (G.Adj x)).card ≤ 4 := by
    intro k
    induction k with
    | zero =>
      intro S h5 hrem
      refine ⟨S, h5, fun x hx => ?_⟩
      have hScard : S.card = Fintype.card V := by
        have := Finset.card_le_univ S; omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S hScard
      exact absurd (hSu ▸ Finset.mem_univ x) hx
    | succ k ih =>
      intro S h5 hrem
      by_cases hex : ∃ x : V, x ∉ S ∧ 5 ≤ ((lowPool G \ coveredBy G S).filter (G.Adj x)).card
      · obtain ⟨x, hxS, hx5⟩ := hex
        set newCov := (lowPool G \ coveredBy G S).filter (G.Adj x)
        have hdisj : Disjoint (coveredBy G S) newCov := by
          rw [Finset.disjoint_left]; intro u hu1 hu2
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 hu1
        have hsub : coveredBy G S ∪ newCov ⊆ coveredBy G (insert x S) := by
          intro u hu
          rcases Finset.mem_union.mp hu with hu1 | hu2
          · rcases Finset.mem_filter.mp hu1 with ⟨huL, huS | ⟨y, hyS, hadj⟩⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inl (Finset.mem_insert_of_mem huS)⟩
            · exact Finset.mem_filter.mpr ⟨huL, Or.inr ⟨y, Finset.mem_insert_of_mem hyS, hadj⟩⟩
          · rcases Finset.mem_filter.mp hu2 with ⟨huDiff, hadj⟩
            exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huDiff).1,
              Or.inr ⟨x, Finset.mem_insert_self x S, hadj⟩⟩
        have hcard_ge : (coveredBy G S).card + newCov.card ≤ (coveredBy G (insert x S)).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hsub
        have h5' : 5 * (insert x S).card ≤ (coveredBy G (insert x S)).card := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        have hrem' : Fintype.card V - (insert x S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        exact ih (insert x S) h5' hrem'
      · push Not at hex
        refine ⟨S, h5, fun x hx => Nat.lt_succ_iff.mp (hex x hx)⟩
  exact hstep (Fintype.card V) ∅ (by simp [coveredBy]) (by simp)

lemma exists_max_indep (W : Finset V) :
    ∃ U : Finset V, U ⊆ W ∧
      (∀ u ∈ U, ∀ w ∈ U, ¬ G.Adj u w) ∧
      (∀ w ∈ W, w ∉ U → ∃ u ∈ U, G.Adj w u) := by
  have hstep : ∀ k : ℕ, ∀ U : Finset V,
      U ⊆ W → (∀ u ∈ U, ∀ w ∈ U, ¬ G.Adj u w) → W.card - U.card ≤ k →
      ∃ U' : Finset V, U' ⊆ W ∧
        (∀ u ∈ U', ∀ w ∈ U', ¬ G.Adj u w) ∧
        (∀ w ∈ W, w ∉ U' → ∃ u ∈ U', G.Adj w u) := by
    intro k
    induction k with
    | zero =>
      intro U hUW hind hrem
      have hEq : U = W := Finset.eq_of_subset_of_card_le hUW (by omega)
      refine ⟨U, hUW, hind, fun w hw hwU => absurd (hEq ▸ hw) hwU⟩
    | succ k ih =>
      intro U hUW hind hrem
      by_cases hex : ∃ w ∈ W, w ∉ U ∧ ∀ u ∈ U, ¬ G.Adj w u
      · obtain ⟨w, hwW, hwU, hno⟩ := hex
        have hsub' : insert w U ⊆ W := Finset.insert_subset hwW hUW
        have hind' : ∀ a ∈ insert w U, ∀ b ∈ insert w U, ¬ G.Adj a b := by
          intro a ha b hb
          rcases Finset.mem_insert.mp ha with rfl | haU <;>
          rcases Finset.mem_insert.mp hb with rfl | hbU
          · exact G.loopless.irrefl _
          · exact hno b hbU
          · exact fun h => hno a haU (G.symm.symm _ _ h)
          · exact hind a haU b hbU
        have hrem' : W.card - (insert w U).card ≤ k := by
          rw [Finset.card_insert_of_notMem hwU]; omega
        exact ih (insert w U) hsub' hind' hrem'
      · push Not at hex
        exact ⟨U, hUW, hind, hex⟩
  exact hstep W.card ∅ (Finset.empty_subset W) (by simp) (by simp)

def uBad (_S U A : Finset V) : Finset V :=
  U.filter (fun u => (A.filter (G.Adj u)).card ≤ 1)

def pBad (S U A : Finset V) : Finset V :=
  (((Finset.univ \ S) \ U) \ A).filter (fun v =>
    (S.filter (G.Adj v)).card + (A.filter (G.Adj v)).card +
      ((uBad G S U A).filter (G.Adj v)).card ≤ 1)

def hubDomSet (S U A : Finset V) : Finset V :=
  S ∪ A ∪ uBad G S U A ∪ pBad G S U A

lemma hubDomSet_isTwoDom (S U A : Finset V) (hAP : A ⊆ (Finset.univ \ S) \ U)
    (hdisjSU : Disjoint S U) :
    IsTwoDom G (hubDomSet G S U A) := by
  intro v hv
  have hvS : v ∉ S := fun h => hv (by simp [hubDomSet, h])
  have hvA : v ∉ A := fun h => hv (by simp [hubDomSet, h])
  have hvUb : v ∉ uBad G S U A := fun h => hv (by simp [hubDomSet, h])
  have hvPb : v ∉ pBad G S U A := fun h => hv (by simp [hubDomSet, h])
  by_cases hvU : v ∈ U
  · have h2 : 2 ≤ (A.filter (G.Adj v)).card := by
      have := mt (fun h => Finset.mem_filter.mpr ⟨hvU, h⟩) hvUb
      omega
    exact le_trans h2 (Finset.card_le_card (Finset.filter_subset_filter _
      (fun x hx => by simp only [hubDomSet, Finset.mem_union] at hx ⊢; tauto)))
  · have hvP : v ∈ ((Finset.univ \ S) \ U) \ A := by
      simp [hvS, hvU, hvA]
    have h2 : 2 ≤ (S.filter (G.Adj v)).card + (A.filter (G.Adj v)).card +
        ((uBad G S U A).filter (G.Adj v)).card := by
      have := mt (fun h => Finset.mem_filter.mpr ⟨hvP, h⟩) hvPb
      omega
    have hdSA : Disjoint S A := by
      rw [Finset.disjoint_left]; intro x hxS hxA
      exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hAP hxA)).1).2 hxS
    have hdSUb : Disjoint S (uBad G S U A) :=
      Disjoint.mono_right (Finset.filter_subset _ U) hdisjSU
    have hdAUb : Disjoint A (uBad G S U A) := by
      rw [Finset.disjoint_left]; intro x hxA hxUb
      exact (Finset.mem_sdiff.mp (hAP hxA)).2 (Finset.mem_filter.mp hxUb).1
    have hcard_union : ((S ∪ A ∪ uBad G S U A).filter (G.Adj v)).card =
        (S.filter (G.Adj v)).card + (A.filter (G.Adj v)).card +
        ((uBad G S U A).filter (G.Adj v)).card := by
      rw [Finset.filter_union, Finset.filter_union, Finset.card_union_of_disjoint,
          Finset.card_union_of_disjoint]
      · exact Finset.disjoint_filter_filter hdSA
      · exact Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_filter_filter hdSUb, Finset.disjoint_filter_filter hdAUb⟩
    rw [← hcard_union] at h2
    exact le_trans h2 (Finset.card_le_card (Finset.filter_subset_filter _
      (fun x hx => by simp only [hubDomSet, Finset.mem_union] at hx ⊢; tauto)))

/-- Exact probability that `u ∈ U` is in `uBad`, when `G.neighborFinset u ⊆ P`. -/
lemma prob_uBad_eq (S U : Finset V) (u : V) (huU : u ∈ U)
    (hNuP : G.neighborFinset u ⊆ (Finset.univ \ S) \ U) :
    let P := (Finset.univ \ S) \ U
    ((∑ A ∈ P.powerset.filter (fun A => u ∈ uBad G S U A),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card = gOutQ (G.degree u) := by
  intro P
  set Nu := G.neighborFinset u
  have hNu_card : Nu.card = G.degree u := rfl
  have hfilter_eq : P.powerset.filter (fun A => u ∈ uBad G S U A) =
      P.powerset.filter (fun A => A ∩ Nu = ∅) ∪
      Nu.biUnion (fun w => P.powerset.filter (fun A => A ∩ Nu = {w})) := by
    ext A; simp only [uBad, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
    have hANu : A.filter (G.Adj u) = A ∩ Nu := by
      ext x; simp [Nu, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hAP, _, hle1⟩
      rw [hANu] at hle1
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inl ⟨hAP, Finset.card_eq_zero.mp h0⟩
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hwNu : w ∈ Nu := (Finset.mem_inter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
        exact Or.inr ⟨w, hwNu, hAP, hw⟩
    · rintro (⟨hAP, h0⟩ | ⟨w, _, hAP, h1⟩)
      · exact ⟨hAP, huU, by rw [hANu, h0]; simp⟩
      · exact ⟨hAP, huU, by rw [hANu, h1]; simp⟩
  have hdisj : Disjoint (P.powerset.filter (fun A => A ∩ Nu = ∅))
      (Nu.biUnion (fun w => P.powerset.filter (fun A => A ∩ Nu = {w}))) := by
    rw [Finset.disjoint_left]; intro A h0 h1
    rcases Finset.mem_biUnion.mp h1 with ⟨w, _, hw⟩
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp hw).2
    have : w ∈ (∅ : Finset V) := e0 ▸ e1.symm ▸ Finset.mem_singleton_self w
    exact Finset.notMem_empty w this
  have hsum0 : ∑ A ∈ P.powerset.filter (fun A => A ∩ Nu = ∅), (5 : ℕ) ^ (P.card - A.card) =
      5 ^ Nu.card * 6 ^ (P.card - Nu.card) := by
    simpa using sum_powerset_restrict P Nu ∅ hNuP (Finset.empty_subset Nu)
  have hsum1 : ∑ A ∈ Nu.biUnion (fun w => P.powerset.filter (fun A => A ∩ Nu = {w})),
      (5 : ℕ) ^ (P.card - A.card) = Nu.card * 5 ^ (Nu.card - 1) * 6 ^ (P.card - Nu.card) := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ w ∈ Nu, ∑ A ∈ P.powerset.filter (fun A => A ∩ Nu = {w}),
          (5 : ℕ) ^ (P.card - A.card) = 5 ^ (Nu.card - 1) * 6 ^ (P.card - Nu.card) := by
        intro w hw
        simpa using sum_powerset_restrict P Nu {w} hNuP (Finset.singleton_subset_iff.mpr hw)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro A h1 h2
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact hne (Finset.singleton_injective (e1.symm.trans e2))
  rw [hfilter_eq, Finset.sum_union hdisj, hsum0, hsum1, hNu_card]
  unfold gOutQ
  have hle : G.degree u ≤ P.card := Finset.card_le_card hNuP
  have h6P : (6 : ℚ) ^ P.card = (6 : ℚ) ^ G.degree u * (6 : ℚ) ^ (P.card - G.degree u) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  push_cast
  by_cases hd0 : G.degree u = 0
  · simp [hd0]
  · have h6d : (6 : ℚ) ^ G.degree u = 6 * (6 : ℚ) ^ (G.degree u - 1) := by
      cases hc : G.degree u with | zero => omega | succ k => simp [pow_succ']
    have hp1 : (6 : ℚ) ^ (G.degree u - 1) ≠ 0 := by positivity
    have hp2 : (6 : ℚ) ^ (P.card - G.degree u) ≠ 0 := by positivity
    rw [h6P, div_pow, div_pow, h6d]
    field_simp

omit [Fintype V] in
/-- Exact probability that `v ∈ P` is in `A`: `1/6`. -/
lemma prob_mem_A_eq (P : Finset V) (v : V) (hvP : v ∈ P) :
    ((∑ A ∈ P.powerset.filter (fun A => v ∈ A), (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) /
      (6 : ℚ) ^ P.card = 1 / 6 := by
  have hf : P.powerset.filter (fun A => v ∈ A) = P.powerset.filter (fun A => A ∩ {v} = {v}) := by
    ext A; simp only [Finset.mem_filter, Finset.ext_iff, Finset.mem_inter, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun x => ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨hx ▸ h2, hx⟩⟩⟩,
           fun ⟨h1, h2⟩ => ⟨h1, ((h2 v).mpr rfl).1⟩⟩
  rw [hf, sum_powerset_restrict P {v} {v} (Finset.singleton_subset_iff.mpr hvP) Subset.rfl]
  simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_mul]
  have h1 : 1 ≤ P.card := Finset.one_le_card.mpr ⟨v, hvP⟩
  have h6P : (6 : ℚ) ^ P.card = 6 * (6 : ℚ) ^ (P.card - 1) := by
    cases hc : P.card with | zero => omega | succ k => simp [pow_succ']
  push_cast
  rw [h6P]
  have hp : (6 : ℚ) ^ (P.card - 1) ≠ 0 := by positivity
  field_simp

end HubPoolDom

section PBadBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- Exact probability of `{A ⊆ P : A ∩ insert v Np = ∅}` is `(5/6) * (5/6)^Np.card`. -/
lemma prob_empty_insert (P Np : Finset V) (v : V) (hvP : v ∈ P) (hNpP : Np ⊆ P) (hvNp : v ∉ Np) :
    ((∑ A ∈ P.powerset.filter (fun A => A ∩ insert v Np = ∅),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
      (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card := by
  rw [sum_powerset_restrict P (insert v Np) ∅ (Finset.insert_subset hvP hNpP) (Finset.empty_subset _),
      Finset.card_insert_of_notMem hvNp, Finset.card_empty, Nat.sub_zero]
  have hle : Np.card + 1 ≤ P.card := by
    rw [← Finset.card_insert_of_notMem hvNp]
    exact Finset.card_le_card (Finset.insert_subset hvP hNpP)
  have h6P : (6 : ℚ) ^ P.card = 6 * (6 : ℚ) ^ Np.card * (6 : ℚ) ^ (P.card - (Np.card + 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  push_cast
  rw [pow_succ', h6P, div_pow]
  have hp1 : (6 : ℚ) ^ Np.card ≠ 0 := by positivity
  have hp2 : (6 : ℚ) ^ (P.card - (Np.card + 1)) ≠ 0 := by positivity
  field_simp

omit [Fintype V] in
/-- Exact probability of `{A ⊆ P : v ∉ A ∧ |A ∩ Np| ≤ 1}` is `(5/6) * gOutQ Np.card`. -/
lemma prob_le_one_insert (P Np : Finset V) (v : V) (hvP : v ∈ P) (hNpP : Np ⊆ P) (hvNp : v ∉ Np) :
    ((∑ A ∈ P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
      (5 / 6 : ℚ) * gOutQ Np.card := by
  set B := insert v Np
  have hBP : B ⊆ P := Finset.insert_subset hvP hNpP
  have hBcard : B.card = Np.card + 1 := Finset.card_insert_of_notMem hvNp
  have hf : P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1) =
      P.powerset.filter (fun A => A ∩ B = ∅) ∪
      Np.biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w})) := by
    ext A; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, B]
    constructor
    · rintro ⟨hAP, hvA, hle1⟩
      have hAB : A ∩ insert v Np = A ∩ Np := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hxA, rfl | hxNp⟩
          · exact absurd hxA hvA
          · exact ⟨hxA, hxNp⟩
        · rintro ⟨hxA, hxNp⟩; exact ⟨hxA, Or.inr hxNp⟩
      rw [hAB]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inl ⟨hAP, Finset.card_eq_zero.mp h0⟩
      · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
        have hwNp : w ∈ Np := (Finset.mem_inter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
        exact Or.inr ⟨w, hwNp, hAP, hw⟩
    · rintro (⟨hAP, h0⟩ | ⟨w, hwNp, hAP, h1⟩)
      · have hvA : v ∉ A := fun hvA =>
          Finset.notMem_empty v (h0 ▸ Finset.mem_inter.mpr ⟨hvA, Finset.mem_insert_self v Np⟩)
        have hANp : A ∩ Np = ∅ := Finset.subset_empty.mp
          (h0 ▸ Finset.inter_subset_inter_left (Finset.subset_insert v Np))
        exact ⟨hAP, hvA, by rw [hANp]; simp⟩
      · have hvA : v ∉ A := fun hvA => by
          have : v ∈ ({w} : Finset V) := h1 ▸ Finset.mem_inter.mpr ⟨hvA, Finset.mem_insert_self v Np⟩
          exact hvNp (Finset.mem_singleton.mp this ▸ hwNp)
        have hsub : A ∩ Np ⊆ {w} :=
          h1 ▸ Finset.inter_subset_inter_left (Finset.subset_insert v Np)
        exact ⟨hAP, hvA, le_trans (Finset.card_le_card hsub) (by simp)⟩
  have hdisj : Disjoint (P.powerset.filter (fun A => A ∩ B = ∅))
      (Np.biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w}))) := by
    rw [Finset.disjoint_left]; intro A h0 h1
    rcases Finset.mem_biUnion.mp h1 with ⟨w, _, hw⟩
    have : w ∈ (∅ : Finset V) :=
      (Finset.mem_filter.mp h0).2 ▸ (Finset.mem_filter.mp hw).2.symm ▸ Finset.mem_singleton_self w
    exact Finset.notMem_empty w this
  have hsum0 := sum_powerset_restrict P B ∅ hBP (Finset.empty_subset B)
  have hsum1 : ∑ A ∈ Np.biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w})),
      (5 : ℕ) ^ (P.card - A.card) = Np.card * 5 ^ Np.card * 6 ^ (P.card - (Np.card + 1)) := by
    rw [Finset.sum_biUnion]
    · have hterm : ∀ w ∈ Np, ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w}),
          (5 : ℕ) ^ (P.card - A.card) = 5 ^ Np.card * 6 ^ (P.card - (Np.card + 1)) := by
        intro w hw
        have hsub : {w} ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hw)
        simpa [hBcard] using sum_powerset_restrict P B {w} hBP hsub
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_assoc]
    · intro w1 _ w2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro A h1 h2
      exact hne (Finset.singleton_injective
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  rw [hf, Finset.sum_union hdisj, hsum0, hsum1, hBcard]
  simp only [Finset.card_empty, Nat.sub_zero]
  unfold gOutQ
  have hle : Np.card + 1 ≤ P.card := by
    rw [← hBcard]; exact Finset.card_le_card hBP
  have h6P : (6 : ℚ) ^ P.card = 6 * (6 : ℚ) ^ Np.card * (6 : ℚ) ^ (P.card - (Np.card + 1)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  push_cast
  by_cases h0 : Np.card = 0
  · simp [h0] at h6P ⊢
    have hp : (6 : ℚ) ^ (P.card - 1) ≠ 0 := by positivity
    rw [h6P]; field_simp
  · have h5n : (5 : ℚ) ^ Np.card = 5 * (5 : ℚ) ^ (Np.card - 1) := by
      cases hc : Np.card with | zero => omega | succ k => simp [pow_succ']
    have h6n : (6 : ℚ) ^ Np.card = 6 * (6 : ℚ) ^ (Np.card - 1) := by
      cases hc : Np.card with | zero => omega | succ k => simp [pow_succ']
    have hp1 : (6 : ℚ) ^ (Np.card - 1) ≠ 0 := by positivity
    have hp2 : (6 : ℚ) ^ (P.card - (Np.card + 1)) ≠ 0 := by positivity
    rw [pow_succ', h6P, div_pow, div_pow, h6n]
    field_simp
    rw [h5n]
    ring

/-- Upper bound on `Pr[v ∈ pBad]` when `s = 1` and `1 ≤ e`, using one neighbor `u0 ∈ N(v) ∩ U`. -/
lemma prob_pBad_s1_ge1 (S U : Finset V) (v : V)
    (hvP : v ∈ (Finset.univ \ S) \ U)
    (hs1 : (S.filter (G.Adj v)).card = 1)
    (hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ (Finset.univ \ S) \ U)
    (hUdeg : ∀ u ∈ U, G.degree u ≤ 9)
    (u0 : V) (hu0U : u0 ∈ U) (hu0adj : G.Adj v u0) :
    let P := (Finset.univ \ S) \ U
    let Np := P.filter (G.Adj v)
    ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8 := by
  intro P Np
  set B := insert v Np
  set Z := G.neighborFinset u0 \ B
  have hNpP : Np ⊆ P := Finset.filter_subset _ P
  have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hBP : B ⊆ P := Finset.insert_subset hvP hNpP
  have hZP : Z ⊆ P := Subset.trans Finset.sdiff_subset (hNuP u0 hu0U)
  have hdisj : Disjoint B Z := Finset.disjoint_sdiff
  have hZcard : Z.card ≤ 8 := by
    have hvNu0 : v ∈ G.neighborFinset u0 :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ hu0adj)
    have hsub : Z ⊆ (G.neighborFinset u0).erase v := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxB⟩
      exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvNu0] at hcard
    have := hUdeg u0 hu0U
    change (G.neighborFinset u0).card ≤ 9 at this
    omega
  have hsub_ev : P.powerset.filter (fun A => v ∈ pBad G S U A) ⊆
      P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ Z).card) := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
    rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hle1⟩
    have hvA : v ∉ A := (Finset.mem_sdiff.mp hvPA).2
    have hA_adj0 : (A.filter (G.Adj v)).card = 0 := by omega
    have hUb_adj0 : ((uBad G S U A).filter (G.Adj v)).card = 0 := by omega
    have hAB : A ∩ B = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and, B]
      rintro hxA (rfl | hxNp)
      · exact hvA hxA
      · have : x ∈ A.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxA, (Finset.mem_filter.mp hxNp).2⟩
        rw [Finset.card_eq_zero.mp hA_adj0] at this; exact Finset.notMem_empty x this
    have hu0_not_ub : u0 ∉ uBad G S U A := by
      intro hmem
      have : u0 ∈ (uBad G S U A).filter (G.Adj v) := Finset.mem_filter.mpr ⟨hmem, hu0adj⟩
      rw [Finset.card_eq_zero.mp hUb_adj0] at this; exact Finset.notMem_empty u0 this
    have h2u0 : 2 ≤ (A.filter (G.Adj u0)).card := by
      have := mt (fun h => Finset.mem_filter.mpr ⟨hu0U, h⟩) hu0_not_ub; omega
    have hsubZ : A.filter (G.Adj u0) ⊆ A ∩ Z := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
      refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
      intro hxB
      have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hAB] at this; exact Finset.notMem_empty x this
    exact Finset.mem_filter.mpr ⟨hAP, hAB, le_trans h2u0 (Finset.card_le_card hsubZ)⟩
  have hle_sum : ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ Z).card),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Finset.sum_le_sum_of_subset hsub_ev
  rw [sum_powerset_restrict_ge2 P B ∅ Z hBP hZP hdisj (Finset.empty_subset B)] at hle_sum
  simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero,
    Finset.card_insert_of_notMem hvNp, pow_succ', B] at hle_sum
  have hmono : pGe2Q Z.card ≤ pGe2Q 8 := pGe2Q_mono hZcard
  have hnn : (0 : ℚ) ≤ (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card := by positivity
  exact le_trans hle_sum (mul_le_mul_of_nonneg_left hmono hnn)

/-- Upper bound on `Pr[v ∈ pBad]` when `s = 0` and `1 ≤ e ≤ 4`. -/
lemma prob_pBad_s0_ge1 (S U : Finset V) (v : V)
    (hvP : v ∈ (Finset.univ \ S) \ U)
    (hs0 : (S.filter (G.Adj v)).card = 0)
    (hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ (Finset.univ \ S) \ U)
    (hUdeg : ∀ u ∈ U, G.degree u ≤ 9)
    (he1 : 1 ≤ (U.filter (G.Adj v)).card) (he4 : (U.filter (G.Adj v)).card ≤ 4) :
    let P := (Finset.univ \ S) \ U
    let e := (U.filter (G.Adj v)).card
    ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
        (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      ubS0 (G.degree v) e := by
  intro P e
  set Np := P.filter (G.Adj v)
  set Nu := U.filter (G.Adj v)
  set B := insert v Np
  have hNpP : Np ⊆ P := Finset.filter_subset _ P
  have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hBP : B ⊆ P := Finset.insert_subset hvP hNpP
  -- Degree partition: Np.card + e = G.degree v (since hs0 = 0)
  have hdeg_eq : Np.card + e = G.degree v := by
    have hpart : G.neighborFinset v = Np ∪ Nu := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Np, Nu, P]
      constructor
      · intro hadj
        by_cases hxS : x ∈ S
        · have : x ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxS, hadj⟩
          rw [Finset.card_eq_zero.mp hs0] at this; exact absurd this (Finset.notMem_empty x)
        · by_cases hxU : x ∈ U
          · exact Or.inr ⟨hxU, hadj⟩
          · exact Or.inl ⟨⟨hxS, hxU⟩, hadj⟩
      · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
    have hdisj : Disjoint Np Nu := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
    change Np.card + Nu.card = (G.neighborFinset v).card
    rw [hpart, Finset.card_union_of_disjoint hdisj]
  have hr_eq : Np.card = G.degree v - e := by omega
  -- Split `pBad` into `F0` (`|A ∩ Np| = 0`) and `F1` (`|A ∩ Np| = 1`)
  set F := P.powerset.filter (fun A => v ∈ pBad G S U A)
  set F0 := F.filter (fun A => (A ∩ Np).card = 0)
  set F1 := F.filter (fun A => (A ∩ Np).card = 1)
  have hF_sub : F ⊆ F0 ∪ F1 := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAP, hvPb⟩
    have hle1 := (Finset.mem_filter.mp hvPb).2
    have hANp_eq : A.filter (G.Adj v) = A ∩ Np := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, Np]
      exact ⟨fun ⟨hxA, hadj⟩ => ⟨hxA, Finset.mem_powerset.mp hAP hxA, hadj⟩,
             fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩⟩
    have hcard_le1 : (A ∩ Np).card ≤ 1 := by rw [← hANp_eq]; omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le1 with h0 | h1
    · exact Finset.mem_union_left F1 (Finset.mem_filter.mpr ⟨hA, h0⟩)
    · exact Finset.mem_union_right F0 (Finset.mem_filter.mpr ⟨hA, h1⟩)
  have hF_split : ((∑ A ∈ F, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card +
      ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hdisj01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]; intro A h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hnat := Finset.sum_le_sum_of_subset (f := fun A : Finset V => (5 : ℕ) ^ (P.card - A.card)) hF_sub
    rw [Finset.sum_union hdisj01] at hnat
    exact_mod_cast hnat
  -- Bound Part 1 (`F0`): `≤ (5/6) * (5/6)^Np.card * c1Coef e`
  have hF0_bound : ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * c1Coef e := by
    by_cases heq1 : e = 1
    · unfold c1Coef; simp only [heq1, ↓reduceIte, mul_one]
      have hsub0 : F0 ⊆ P.powerset.filter (fun A => A ∩ B = ∅) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, h0⟩
        rcases Finset.mem_filter.mp hAF with ⟨hAP, hvPb⟩
        have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).2
        refine Finset.mem_filter.mpr ⟨hAP, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and, B]
        rintro hxA (rfl | hxNp)
        · exact hvA hxA
        · have : x ∈ A ∩ Np := Finset.mem_inter.mpr ⟨hxA, hxNp⟩
          rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
      calc ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
          ≤ ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅), (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) /
              (6 : ℚ) ^ P.card := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast Finset.sum_le_sum_of_subset hsub0
        _ = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card := prob_empty_insert P Np v hvP hNpP hvNp
    · -- `2 ≤ e`: Markov over `u ∈ Nu`
      unfold c1Coef; simp only [heq1, ↓reduceIte]
      have he2 : 2 ≤ e := by change 1 ≤ e at he1; omega
      have hmarkov_nat : (e - 1) * ∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) ≤
          ∑ u ∈ Nu, ∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
            (5 : ℕ) ^ (P.card - A.card) := by
        rw [Finset.mul_sum]
        calc ∑ A ∈ F0, (e - 1) * (5 : ℕ) ^ (P.card - A.card)
            ≤ ∑ A ∈ F0, ∑ u ∈ Nu,
                if A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card
                then (5 : ℕ) ^ (P.card - A.card) else 0 := by
              refine Finset.sum_le_sum (fun A hA => ?_)
              rcases Finset.mem_filter.mp hA with ⟨hAF, h0⟩
              rcases Finset.mem_filter.mp hAF with ⟨hAP, hvPb⟩
              have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).2
              have hle1 := (Finset.mem_filter.mp hvPb).2
              have hAB : A ∩ B = ∅ := by
                ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.notMem_empty, iff_false, not_and, B]
                rintro hxA (rfl | hxNp)
                · exact hvA hxA
                · have : x ∈ A ∩ Np := Finset.mem_inter.mpr ⟨hxA, hxNp⟩
                  rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
              have hgood_ge : e - 1 ≤ (Nu.filter (fun u => u ∉ uBad G S U A)).card := by
                have hpart_Nu : (Nu.filter (fun u => u ∈ uBad G S U A)).card +
                    (Nu.filter (fun u => u ∉ uBad G S U A)).card = Nu.card :=
                  Finset.card_filter_add_card_filter_not _
                have hbad_le1 : (Nu.filter (fun u => u ∈ uBad G S U A)).card ≤ 1 := by
                  have hsub_ub : Nu.filter (fun u => u ∈ uBad G S U A) ⊆ (uBad G S U A).filter (G.Adj v) := by
                    intro u hu
                    rcases Finset.mem_filter.mp hu with ⟨huNu, huUb⟩
                    exact Finset.mem_filter.mpr ⟨huUb, (Finset.mem_filter.mp huNu).2⟩
                  have := Finset.card_le_card hsub_ub; omega
                change e - 1 ≤ _; change _ = e at hpart_Nu; omega
              have hsub_good : Nu.filter (fun u => u ∉ uBad G S U A) ⊆
                  Nu.filter (fun u => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card) := by
                intro u hu
                rcases Finset.mem_filter.mp hu with ⟨huNu, huNotUb⟩
                have huU : u ∈ U := (Finset.mem_filter.mp huNu).1
                have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
                  have := mt (fun h => Finset.mem_filter.mpr ⟨huU, h⟩) huNotUb; omega
                have hsubZ : A.filter (G.Adj u) ⊆ A ∩ (G.neighborFinset u \ B) := by
                  intro x hx
                  rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
                  refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
                  intro hxB
                  have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                  rw [hAB] at this; exact Finset.notMem_empty x this
                exact Finset.mem_filter.mpr ⟨huNu, hAB, le_trans h2u (Finset.card_le_card hsubZ)⟩
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
              exact Nat.mul_le_mul_right _ (le_trans hgood_ge (Finset.card_le_card hsub_good))
          _ = ∑ u ∈ Nu, ∑ A ∈ F0,
                if A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card
                then (5 : ℕ) ^ (P.card - A.card) else 0 := Finset.sum_comm
          _ ≤ ∑ u ∈ Nu, ∑ A ∈ P.powerset.filter
                (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
                (5 : ℕ) ^ (P.card - A.card) := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset (fun A hA => ?_)
              rcases Finset.mem_filter.mp hA with ⟨hAF0, hcond⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hAF0).1).1, hcond⟩
      have hmarkov_rat : ((e : ℚ) - 1) *
          (((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card) ≤
          (e : ℚ) * ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8) := by
        have hcast : ((e - 1 : ℕ) : ℚ) = (e : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [← hcast, ← mul_div_assoc]
        have hdiv : (((e - 1) * ∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
            ∑ u ∈ Nu, ((∑ A ∈ P.powerset.filter
              (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
              (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
          rw [← Finset.sum_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast hmarkov_nat
        have hterm_le : ∀ u ∈ Nu,
            ((∑ A ∈ P.powerset.filter
              (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
              (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
            (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8 := by
          intro u huNu
          have huU : u ∈ U := (Finset.mem_filter.mp huNu).1
          have huAdj : G.Adj v u := (Finset.mem_filter.mp huNu).2
          set Zu := G.neighborFinset u \ B
          rw [sum_powerset_restrict_ge2 P B ∅ Zu hBP (Subset.trans Finset.sdiff_subset (hNuP u huU))
              Finset.disjoint_sdiff (Finset.empty_subset B)]
          simp only [Finset.card_empty, pow_zero, one_mul, Nat.sub_zero,
            Finset.card_insert_of_notMem hvNp, pow_succ', B]
          have hZucard : Zu.card ≤ 8 := by
            have hvNu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ huAdj)
            have hsub : Zu ⊆ (G.neighborFinset u).erase v := by
              intro x hx
              rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxB⟩
              exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hvNu] at hcard
            have := hUdeg u huU; change (G.neighborFinset u).card ≤ 9 at this; omega
          exact mul_le_mul_of_nonneg_left (pGe2Q_mono hZucard) (by positivity)
        have hsum_le : ∑ u ∈ Nu, ((∑ A ∈ P.powerset.filter
              (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
              (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
            (e : ℚ) * ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8) := by
          calc _ ≤ ∑ _u ∈ Nu, ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8) :=
                Finset.sum_le_sum hterm_le
            _ = (Nu.card : ℚ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = _ := rfl
        have hpush : ((e - 1 : ℕ) : ℚ) * ((∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) =
            (((e - 1) * ∑ A ∈ F0, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) := by push_cast; rfl
        rw [hpush]; exact le_trans hdiv hsum_le
      have he_sub_pos : (0 : ℚ) < (e : ℚ) - 1 := by
        have h2e : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he2
        linarith
      have hrhs_eq : (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * ((e : ℚ) / ((e : ℚ) - 1) * pGe2Q 8) =
          ((e : ℚ) * ((5 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q 8)) / ((e : ℚ) - 1) := by ring
      rw [hrhs_eq, le_div_iff₀ he_sub_pos]
      linarith
  -- Bound Part 2 (`F1`): pick one `u0 ∈ Nu`
  have hF1_bound : ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
      (if 1 ≤ Np.card then (5 / 6 : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ (Np.card - 1) *
        ((Np.card : ℚ) * pGe2Q 8 + 2 / 3) else 0) := by
    by_cases hNp0 : Np.card = 0
    · have hF1_emp : F1 = ∅ := by
        ext A; simp only [F1, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ h1
        have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := Np)); omega
      have hnot1 : ¬ 1 ≤ Np.card := by omega
      simp [hF1_emp, hnot1]
    · have hNp1 : 1 ≤ Np.card := by omega
      simp only [hNp1, ↓reduceIte]
      obtain ⟨u0, hu0Nu⟩ := Finset.card_pos.mp (show 0 < Nu.card by omega)
      have hu0U : u0 ∈ U := (Finset.mem_filter.mp hu0Nu).1
      have hu0Adj : G.Adj v u0 := (Finset.mem_filter.mp hu0Nu).2
      set T := Np ∩ G.neighborFinset u0
      set Z := G.neighborFinset u0 \ B
      have hZP : Z ⊆ P := Subset.trans Finset.sdiff_subset (hNuP u0 hu0U)
      have hdisj : Disjoint B Z := Finset.disjoint_sdiff
      have hZT_card : Z.card + T.card ≤ 8 := by
        have hvNu0 : v ∈ G.neighborFinset u0 := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ hu0Adj)
        have hvNotT : v ∉ T := fun h => hvNp (Finset.mem_inter.mp h).1
        have hdisjZT : Disjoint Z T := by
          rw [Finset.disjoint_left]; intro x hxZ hxT
          exact (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxT).1)
        have hsub : Z ∪ T ⊆ (G.neighborFinset u0).erase v := by
          intro x hx
          rcases Finset.mem_union.mp hx with hxZ | hxT
          · rcases Finset.mem_sdiff.mp hxZ with ⟨hxN, hxB⟩
            exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
          · exact Finset.mem_erase.mpr ⟨fun h => hvNotT (h ▸ hxT), (Finset.mem_inter.mp hxT).2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjZT, Finset.card_erase_of_mem hvNu0] at hcard
        have := hUdeg u0 hu0U; change (G.neighborFinset u0).card ≤ 9 at this; omega
      have hTle8 : T.card ≤ 8 := by omega
      have hZle : Z.card ≤ 8 - T.card := by omega
      -- Split `F1` by the unique `w ∈ A ∩ Np`
      have hF1_sub : F1 ⊆
          T.biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card)) ∪
          (Np \ T).biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card)) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, hcard1⟩
        rcases Finset.mem_filter.mp hAF with ⟨hAP, hvPb⟩
        have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).2
        have hle1 := (Finset.mem_filter.mp hvPb).2
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hwNp : w ∈ Np := (Finset.mem_inter.mp (hw.symm ▸ Finset.mem_singleton_self w)).2
        have hAB : A ∩ B = {w} := by
          ext x; simp only [Finset.mem_inter, Finset.mem_insert, B]
          constructor
          · rintro ⟨hxA, rfl | hxNp⟩
            · exact absurd hxA hvA
            · exact hw ▸ Finset.mem_inter.mpr ⟨hxA, hxNp⟩
          · intro hxw
            have := hw.symm ▸ hxw
            exact ⟨(Finset.mem_inter.mp this).1, Or.inr (Finset.mem_inter.mp this).2⟩
        have hANp_eq : A.filter (G.Adj v) = A ∩ Np := by
          ext x; simp only [Finset.mem_filter, Finset.mem_inter, Np]
          exact ⟨fun ⟨hxA, hadj⟩ => ⟨hxA, Finset.mem_powerset.mp hAP hxA, hadj⟩,
                 fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩⟩
        have hUb0 : ((uBad G S U A).filter (G.Adj v)).card = 0 := by rw [hANp_eq, hcard1] at hle1; omega
        have hu0_not_ub : u0 ∉ uBad G S U A := by
          intro hmem
          have : u0 ∈ (uBad G S U A).filter (G.Adj v) := Finset.mem_filter.mpr ⟨hmem, hu0Adj⟩
          rw [Finset.card_eq_zero.mp hUb0] at this; exact Finset.notMem_empty u0 this
        have h2u0 : 2 ≤ (A.filter (G.Adj u0)).card := by
          have := mt (fun h => Finset.mem_filter.mpr ⟨hu0U, h⟩) hu0_not_ub; omega
        by_cases hwT : w ∈ T
        · apply Finset.mem_union_left
          refine Finset.mem_biUnion.mpr ⟨w, hwT, Finset.mem_filter.mpr ⟨hAP, hAB, ?_⟩⟩
          have hsub : (A.filter (G.Adj u0)).erase w ⊆ A ∩ Z := by
            intro x hx
            rcases Finset.mem_erase.mp hx with ⟨hxne, hxF⟩
            rcases Finset.mem_filter.mp hxF with ⟨hxA, hadj⟩
            refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
            intro hxB
            have : x ∈ ({w} : Finset V) := hAB ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩
            exact hxne (Finset.mem_singleton.mp this)
          have hcard := Finset.card_le_card hsub
          have herase : (A.filter (G.Adj u0)).card - 1 ≤ ((A.filter (G.Adj u0)).erase w).card :=
            Finset.pred_card_le_card_erase
          omega
        · apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwNp, hwT⟩, Finset.mem_filter.mpr ⟨hAP, hAB, ?_⟩⟩
          have hsub : A.filter (G.Adj u0) ⊆ A ∩ Z := by
            intro x hx
            rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
            refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
            intro hxB
            have : x ∈ ({w} : Finset V) := hAB ▸ Finset.mem_inter.mpr ⟨hxA, hxB⟩
            have hxw : x = w := Finset.mem_singleton.mp this
            exact hwT (Finset.mem_inter.mpr ⟨hwNp, (SimpleGraph.mem_neighborFinset G _ _).mpr (hxw ▸ hadj)⟩)
          exact le_trans h2u0 (Finset.card_le_card hsub)
      have hwt_union : ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
          (∑ w ∈ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card) +
          (∑ w ∈ Np \ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card) := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hnat1 := Finset.sum_le_sum_of_subset (f := fun A : Finset V => (5 : ℕ) ^ (P.card - A.card)) hF1_sub
        have hnat2 : ∑ A ∈ T.biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card)) ∪
            (Np \ T).biUnion (fun w => P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card)),
            (5 : ℕ) ^ (P.card - A.card) =
            (∑ w ∈ T, ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card),
              (5 : ℕ) ^ (P.card - A.card)) +
            (∑ w ∈ Np \ T, ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card),
              (5 : ℕ) ^ (P.card - A.card)) := by
          rw [Finset.sum_union, Finset.sum_biUnion, Finset.sum_biUnion]
          · intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro A h1 h2
            exact hne (Finset.singleton_injective ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
          · intro w1 _ w2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
            intro A h1 h2
            exact hne (Finset.singleton_injective ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))
          · rw [Finset.disjoint_left]; intro A h1 h2
            rcases Finset.mem_biUnion.mp h1 with ⟨w1, hw1, hA1⟩
            rcases Finset.mem_biUnion.mp h2 with ⟨w2, hw2, hA2⟩
            have hw12 : w1 = w2 := Finset.singleton_injective
              ((Finset.mem_filter.mp hA1).2.1.symm.trans (Finset.mem_filter.mp hA2).2.1)
            exact (Finset.mem_sdiff.mp hw2).2 (hw12 ▸ hw1)
        have hnat2_le := le_of_eq hnat2
        exact_mod_cast le_trans hnat1 hnat2_le
      have hT_sum : ∑ w ∈ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
          (T.card : ℚ) * ((1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe1Q Z.card) := by
        have hterm : ∀ w ∈ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
            (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe1Q Z.card := by
          intro w hwT
          have hwB : {w} ⊆ B := Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_inter.mp hwT).1)
          rw [sum_powerset_restrict_ge1 P B {w} Z hBP hZP hdisj hwB]
          simp [Finset.card_insert_of_notMem hvNp, B]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hNT_sum : ∑ w ∈ Np \ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
          ((Np \ T).card : ℚ) * ((1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q Z.card) := by
        have hterm : ∀ w ∈ Np \ T, ((∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card),
            (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card =
            (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * pGe2Q Z.card := by
          intro w hw
          have hwB : {w} ⊆ B := Finset.singleton_subset_iff.mpr
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hw).1)
          rw [sum_powerset_restrict_ge2 P B {w} Z hBP hZP hdisj hwB]
          simp [Finset.card_insert_of_notMem hvNp, B]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hT_sum, hNT_sum] at hwt_union
      have hNT_card : (Np \ T).card = Np.card - T.card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      have hT_le_Np : T.card ≤ Np.card := Finset.card_le_card Finset.inter_subset_left
      have hNT_cast : ((Np \ T).card : ℚ) = (Np.card : ℚ) - (T.card : ℚ) := by
        rw [hNT_card, Nat.cast_sub hT_le_Np]
      rw [hNT_cast] at hwt_union
      have h5pow : (5 / 6 : ℚ) ^ Np.card = (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (Np.card - 1) := by
        cases hc : Np.card with | zero => omega | succ k => simp [pow_succ']
      have hp1_le : pGe1Q Z.card ≤ pGe1Q (8 - T.card) := pGe1Q_mono hZle
      have hp2_le : pGe2Q Z.card ≤ pGe2Q 8 := pGe2Q_mono (by omega)
      have htri := tri_bound T.card hTle8
      have hcomb : (T.card : ℚ) * pGe1Q Z.card + ((Np.card : ℚ) - (T.card : ℚ)) * pGe2Q Z.card ≤
          (Np.card : ℚ) * pGe2Q 8 + 2 / 3 := by
        have h1 : (T.card : ℚ) * pGe1Q Z.card ≤ (T.card : ℚ) * pGe1Q (8 - T.card) :=
          mul_le_mul_of_nonneg_left hp1_le (Nat.cast_nonneg _)
        have h2 : ((Np.card : ℚ) - (T.card : ℚ)) * pGe2Q Z.card ≤
            ((Np.card : ℚ) - (T.card : ℚ)) * pGe2Q 8 := by
          apply mul_le_mul_of_nonneg_left hp2_le
          have : (T.card : ℚ) ≤ (Np.card : ℚ) := by exact_mod_cast hT_le_Np
          linarith
        linarith
      have hfac : (0 : ℚ) ≤ (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card := by positivity
      calc ((∑ A ∈ F1, (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
          ≤ (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card *
              ((T.card : ℚ) * pGe1Q Z.card + ((Np.card : ℚ) - (T.card : ℚ)) * pGe2Q Z.card) := by
            linarith
        _ ≤ (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ Np.card * ((Np.card : ℚ) * pGe2Q 8 + 2 / 3) :=
            mul_le_mul_of_nonneg_left hcomb hfac
        _ = (5 / 6 : ℚ) * (1 / 6 : ℚ) * (5 / 6 : ℚ) ^ (Np.card - 1) *
              ((Np.card : ℚ) * pGe2Q 8 + 2 / 3) := by rw [h5pow]; ring
  unfold ubS0
  rw [← hr_eq]
  linarith

end PBadBounds

section MainTheorem

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Closure of ALL `q = 18, m ≥ 2, a = 0` graphs! -/
theorem theorem_q18_a0_inf_unconditional (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (hq : quartileDeg G = 18) (ha : lowDegCount G = 0) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  set n := Fintype.card V
  set m := maxDegMult G
  have hm : 2 ≤ m := two_le_maxDegMult G hconn hn
  have hdeg3 : ∀ v : V, 3 ≤ G.degree v := by
    intro v; by_contra hlt; push Not at hlt
    have hv : v ∈ Finset.univ.filter (fun w : V => G.degree w ≤ 2) := by simp; omega
    have hpos : 0 < lowDegCount G := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  have hn_le : n ≤ 64 * m := by
    have h := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
    rw [hq, ha] at h; omega
  -- Step 1: Greedy hubs `S` (`K = 5`, `D = 9`) and maximal independent set `U ⊆ U₀ \ R`
  obtain ⟨S, h5S, hSmax⟩ := exists_greedy_hubs G
  set U0 := lowPool G
  set R := coveredBy G S
  obtain ⟨U, hUsub, hUind, hUmax⟩ := exists_max_indep G (U0 \ R)
  set P := (Finset.univ \ S) \ U
  have hdisjSU : Disjoint S U := by
    rw [Finset.disjoint_left]; intro x hxS hxU
    have hxDiff := hUsub hxU
    have hxU0 := (Finset.mem_sdiff.mp hxDiff).1
    have hxNotR := (Finset.mem_sdiff.mp hxDiff).2
    exact hxNotR (Finset.mem_filter.mpr ⟨hxU0, Or.inl hxS⟩)
  have hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ P := by
    intro u huU x hxN
    have hadj : G.Adj u x := (SimpleGraph.mem_neighborFinset G _ _).mp hxN
    have hxNotU : x ∉ U := fun hxU => hUind u huU x hxU hadj
    have hxNotS : x ∉ S := by
      intro hxS
      have huDiff := hUsub huU
      exact (Finset.mem_sdiff.mp huDiff).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp huDiff).1, Or.inr ⟨x, hxS, G.symm.symm _ _ hadj⟩⟩)
    simp [P, hxNotS, hxNotU]
  have hUdeg : ∀ u ∈ U, G.degree u ≤ 9 := by
    intro u huU
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hUsub huU)).1).2.2
  have hUdeg3 : ∀ u ∈ U, 3 ≤ G.degree u := fun u _ => hdeg3 u
  have he_le4 : ∀ v ∈ P, (U.filter (G.Adj v)).card ≤ 4 := by
    intro v hvP
    have hvNotS : v ∉ S := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).2
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hUsub)) (hSmax v hvNotS)
  -- Step 2: Weighted average over `A ∈ P.powerset`
  have havg_nat : 6 ^ P.card * gamma2 G ≤
      ∑ v : V, ∑ A ∈ P.powerset,
        if v ∈ hubDomSet G S U A then (5 : ℕ) ^ (P.card - A.card) else 0 := by
    calc 6 ^ P.card * gamma2 G
        = (∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card)) * gamma2 G := by
          rw [sum_powerset_weight]
      _ = ∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card) * gamma2 G := Finset.sum_mul _ _ _
      _ ≤ ∑ A ∈ P.powerset, (5 : ℕ) ^ (P.card - A.card) * (hubDomSet G S U A).card := by
          refine Finset.sum_le_sum (fun A hA => Nat.mul_le_mul_left _ ?_)
          exact gamma2_le_card G (hubDomSet_isTwoDom G S U A (Finset.mem_powerset.mp hA) hdisjSU)
      _ = ∑ A ∈ P.powerset, ∑ v : V,
            if v ∈ hubDomSet G S U A then (5 : ℕ) ^ (P.card - A.card) else 0 := by
          refine Finset.sum_congr rfl (fun A _ => ?_)
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
          congr 2; ext v; simp
      _ = ∑ v : V, ∑ A ∈ P.powerset,
            if v ∈ hubDomSet G S U A then (5 : ℕ) ^ (P.card - A.card) else 0 := Finset.sum_comm
  have h6P_pos : (0 : ℚ) < (6 : ℚ) ^ P.card := by positivity
  let probD : V → ℚ := fun v =>
    ((∑ A ∈ P.powerset.filter (fun A => v ∈ hubDomSet G S U A),
      (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
  have havg_rat : (gamma2 G : ℚ) ≤ ∑ v : V, probD v := by
    have hsum_eq : ∑ v : V, probD v =
        ((∑ v : V, ∑ A ∈ P.powerset,
          if v ∈ hubDomSet G S U A then (5 : ℕ) ^ (P.card - A.card) else 0 : ℕ) : ℚ) /
        (6 : ℚ) ^ P.card := by
      rw [← Finset.sum_div]
      congr 1; push_cast
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.sum_filter]
    rw [hsum_eq, le_div_iff₀ h6P_pos, mul_comm]
    exact_mod_cast havg_nat
  -- Step 3: Define charge `chg : V → ℚ` to transfer `1/6` from `R \ S` to `S`
  --   `chg v = -5/6` if `v ∈ S \ U0`
  --   `chg v = -4/6` if `v ∈ S ∩ U0`
  --   `chg v = +1/6` if `v ∈ R \ S`
  --   `chg v = 0` otherwise
  let chg : V → ℚ := fun v =>
    if v ∈ S then (if v ∈ U0 then -(4 / 6 : ℚ) else -(5 / 6 : ℚ))
    else if v ∈ R then (1 / 6 : ℚ) else 0
  have hchg_nonneg : 0 ≤ ∑ v : V, chg v := by
    have hR_split : (R ∩ S).card + (R \ S).card = R.card := by
      have := Finset.card_sdiff_add_card_inter R S; omega
    have hR_inter_S : R ∩ S = S ∩ U0 := by
      ext x; simp only [Finset.mem_inter, R, coveredBy, Finset.mem_filter]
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
  -- Step 4: Pointwise bound `probD v + chg v ≤ 1/6 + hValQ (G.degree v)` for every `v : V`
  have hpointwise : ∀ v : V, probD v + chg v ≤ 1 / 6 + hValQ (G.degree v) := by
    intro v
    have hdv3 : 3 ≤ G.degree v := hdeg3 v
    by_cases hvS : v ∈ S
    · -- Case 1: `v ∈ S`, so `probD v = 1`
      have hprob1 : probD v = 1 := by
        have hf : P.powerset.filter (fun A => v ∈ hubDomSet G S U A) = P.powerset := by
          ext A; simp [hubDomSet, hvS]
        dsimp only [probD]; rw [hf, sum_powerset_weight]; push_cast
        exact div_self (ne_of_gt h6P_pos)
      rw [hprob1]
      by_cases hvU0 : v ∈ U0
      · have hdv9 : G.degree v ≤ 9 := (Finset.mem_filter.mp hvU0).2.2
        simp only [chg, hvS, hvU0, ↓reduceIte, hValQ, hdv9]
        have := sixth_le_hValQ_lo (G.degree v) hdv3 hdv9
        linarith
      · simp only [chg, hvS, hvU0, ↓reduceIte]
        have := hValQ_nonneg (G.degree v) hdv3
        linarith
    · by_cases hvU : v ∈ U
      · -- Case 2: `v ∈ U`, so `v ∉ S`, `v ∉ R`, `chg v = 0`, `probD v = gOutQ (deg v)`
        have hvNotR : v ∉ R := (Finset.mem_sdiff.mp (hUsub hvU)).2
        have hvNotP : v ∉ P := fun h => (Finset.mem_sdiff.mp h).2 hvU
        have hprobU : probD v = gOutQ (G.degree v) := by
          have hf : P.powerset.filter (fun A => v ∈ hubDomSet G S U A) =
              P.powerset.filter (fun A => v ∈ uBad G S U A) := by
            ext A; simp only [Finset.mem_filter, hubDomSet, Finset.mem_union]
            constructor
            · rintro ⟨hAP, ((hvS' | hvA) | hvUb) | hvPb⟩
              · exact absurd hvS' hvS
              · exact absurd (Finset.mem_powerset.mp hAP hvA) hvNotP
              · exact ⟨hAP, hvUb⟩
              · exact absurd (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).1 hvNotP
            · rintro ⟨hAP, hvUb⟩; exact ⟨hAP, Or.inl (Or.inr hvUb)⟩
          dsimp only [probD]; rw [hf]
          exact prob_uBad_eq G S U v hvU (hNuP v hvU)
        have hdv9 : G.degree v ≤ 9 := hUdeg v hvU
        rw [hprobU]
        simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValQ, hdv9]
        linarith
      · -- Case 3: `v ∈ P`
        have hvP : v ∈ P := by simp [P, hvS, hvU]
        have hprobP : probD v = 1 / 6 +
            ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
              (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
          have hf : P.powerset.filter (fun A => v ∈ hubDomSet G S U A) =
              P.powerset.filter (fun A => v ∈ A) ∪ P.powerset.filter (fun A => v ∈ pBad G S U A) := by
            ext A; simp only [Finset.mem_filter, Finset.mem_union, hubDomSet]
            constructor
            · rintro ⟨hAP, ((hvS' | hvA) | hvUb) | hvPb⟩
              · exact absurd hvS' hvS
              · exact Or.inl ⟨hAP, hvA⟩
              · exact absurd (Finset.mem_filter.mp hvUb).1 hvU
              · exact Or.inr ⟨hAP, hvPb⟩
            · rintro (⟨hAP, hvA⟩ | ⟨hAP, hvPb⟩)
              · exact ⟨hAP, Or.inl (Or.inl (Or.inr hvA))⟩
              · exact ⟨hAP, Or.inr hvPb⟩
          have hdisjAP : Disjoint (P.powerset.filter (fun A => v ∈ A))
              (P.powerset.filter (fun A => v ∈ pBad G S U A)) := by
            rw [Finset.disjoint_left]; intro A h1 h2
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).1).2
              (Finset.mem_filter.mp h1).2
          dsimp only [probD]
          rw [hf, Finset.sum_union hdisjAP, Nat.cast_add, add_div, prob_mem_A_eq P v hvP]
        rw [hprobP]
        set sv := (S.filter (G.Adj v)).card
        set ev := (U.filter (G.Adj v)).card
        set Np := P.filter (G.Adj v)
        have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
        have hev4 : ev ≤ 4 := he_le4 v hvP
        have hdeg_part : sv + ev + Np.card = G.degree v := by
          have hpart : G.neighborFinset v = (S.filter (G.Adj v)) ∪ (U.filter (G.Adj v)) ∪ Np := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
              Finset.mem_sdiff, Finset.mem_univ, true_and, Np, P]
            constructor
            · intro hadj
              by_cases hxS : x ∈ S
              · exact Or.inl (Or.inl ⟨hxS, hadj⟩)
              · by_cases hxU : x ∈ U
                · exact Or.inl (Or.inr ⟨hxU, hadj⟩)
                · exact Or.inr ⟨⟨hxS, hxU⟩, hadj⟩
            · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
          have hd1 : Disjoint (S.filter (G.Adj v)) (U.filter (G.Adj v)) :=
            Finset.disjoint_filter_filter hdisjSU
          have hd2 : Disjoint ((S.filter (G.Adj v)) ∪ (U.filter (G.Adj v))) Np := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            have hxP := (Finset.mem_filter.mp hx2).1
            rcases Finset.mem_union.mp hx1 with hxS | hxU
            · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxP).1).2 (Finset.mem_filter.mp hxS).1
            · exact (Finset.mem_sdiff.mp hxP).2 (Finset.mem_filter.mp hxU).1
          change sv + ev + Np.card = (G.neighborFinset v).card
          rw [hpart, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
        -- Case split on `sv`: `sv ≥ 2`, `sv = 1`, `sv = 0`
        by_cases hsv2 : 2 ≤ sv
        · have hemp : P.powerset.filter (fun A => v ∈ pBad G S U A) = ∅ := by
            ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hvPb
            have := (Finset.mem_filter.mp hvPb).2; change sv + _ + _ ≤ 1 at this; omega
          rw [hemp]; simp only [Finset.sum_empty, Nat.cast_zero, zero_div, add_zero]
          by_cases hvR : v ∈ R
          · have hdv9 : G.degree v ≤ 9 := (Finset.mem_filter.mp (Finset.mem_filter.mp hvR).1).2.2
            simp only [chg, hvS, hvR, ↓reduceIte, hValQ, hdv9]
            have := sixth_le_hValQ_lo (G.degree v) hdv3 hdv9; linarith
          · simp only [chg, hvS, hvR, ↓reduceIte, add_zero]
            have := hValQ_nonneg (G.degree v) hdv3; linarith
        · by_cases hsv1 : sv = 1
          · -- `sv = 1`
            have hpbad_le : ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
                (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card ≤
                (if ev = 0 then (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (G.degree v - 1)
                 else (5 / 6 : ℚ) * (5 / 6 : ℚ) ^ (G.degree v - 1 - ev) * pGe2Q 8) := by
              by_cases he0 : ev = 0
              · simp only [he0, ↓reduceIte]
                have hNp_eq : Np.card = G.degree v - 1 := by omega
                have hsub : P.powerset.filter (fun A => v ∈ pBad G S U A) ⊆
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
                have h := prob_pBad_s1_ge1 G S U v hvP hsv1 hNuP hUdeg u0
                  (Finset.mem_filter.mp hu0).1 (Finset.mem_filter.mp hu0).2
                dsimp only at h
                rwa [hNp_eq] at h
            by_cases hdv9 : G.degree v ≤ 9
            · have hvR : v ∈ R := by
                obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (S.filter (G.Adj v)).card by omega)
                exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdv3, hdv9⟩,
                  Or.inr ⟨x, (Finset.mem_filter.mp hx).1, G.symm.symm _ _ (Finset.mem_filter.mp hx).2⟩⟩
              simp only [chg, hvS, hvR, ↓reduceIte, hValQ, hdv9]
              have hlo := ubS1_le_lo (G.degree v) ev hdv3 hdv9 hev4 (by omega)
              linarith
            · have hvNotR : v ∉ R := fun h => hdv9 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.2
              simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hValQ, hdv9]
              have hhi := ubS1_le_hi (G.degree v) ev (by omega) hev4
              linarith
          · -- `sv = 0`: `v ∉ R`
            have hsv0 : sv = 0 := by omega
            have hvNotR : v ∉ R := by
              intro hvR
              rcases (Finset.mem_filter.mp hvR).2 with hvS' | ⟨x, hxS, hadj⟩
              · exact hvS hvS'
              · have : x ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hxS, G.symm.symm _ _ hadj⟩
                rw [Finset.card_eq_zero.mp hsv0] at this; exact Finset.notMem_empty x this
            simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero]
            by_cases hev0 : ev = 0
            · -- `sv = 0, ev = 0`: must have `G.degree v ≥ 10` (else `v ∈ (U0 \ R) \ U` has a neighbor in `U`)
              have hdv10 : 10 ≤ G.degree v := by
                by_contra hlt; push Not at hlt
                have hvU0 : v ∈ U0 := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hdv3, by omega⟩
                obtain ⟨u, huU, hadj⟩ := hUmax v (Finset.mem_sdiff.mpr ⟨hvU0, hvNotR⟩) hvU
                have : u ∈ U.filter (G.Adj v) := Finset.mem_filter.mpr ⟨huU, hadj⟩
                rw [Finset.card_eq_zero.mp hev0] at this; exact Finset.notMem_empty u this
              have hnot9 : ¬ G.degree v ≤ 9 := by omega
              simp only [hValQ, hnot9, ↓reduceIte]
              have hNp_eq : Np.card = G.degree v := by omega
              have hsub : P.powerset.filter (fun A => v ∈ pBad G S U A) ⊆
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
                ((∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A),
                    (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card
                  ≤ ((∑ A ∈ P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1),
                      (5 : ℕ) ^ (P.card - A.card) : ℕ) : ℚ) / (6 : ℚ) ^ P.card := by
                      apply div_le_div_of_nonneg_right _ (by positivity)
                      exact_mod_cast Finset.sum_le_sum_of_subset hsub
                _ = (5 / 6 : ℚ) * gOutQ Np.card :=
                      prob_le_one_insert P Np v hvP (Finset.filter_subset _ P) hvNp
                _ = (5 / 6 : ℚ) * gOutQ (G.degree v) := by rw [hNp_eq]
              linarith
            · -- `sv = 0, 1 ≤ ev ≤ 4`
              have hev1 : 1 ≤ ev := by omega
              have hpb := prob_pBad_s0_ge1 G S U v hvP hsv0 hNuP hUdeg hev1 hev4
              by_cases hdv9 : G.degree v ≤ 9
              · simp only [hValQ, hdv9, ↓reduceIte]
                have hlo := ubS0_le_lo (G.degree v) ev hdv3 hdv9 hev1 hev4 (by omega)
                linarith
              · simp only [hValQ, hdv9, ↓reduceIte]
                have hhi := ubS0_le_hi (G.degree v) ev (by omega) hev1 hev4
                linarith
  -- Step 5: Sum over all `v : V`, group by degree, and conclude `gamma2 G < 18 * m`
  have hsum_all : (gamma2 G : ℚ) ≤ (n : ℚ) / 6 + ∑ v : V, hValQ (G.degree v) := by
    calc (gamma2 G : ℚ)
        ≤ ∑ v : V, probD v := havg_rat
      _ ≤ (∑ v : V, probD v) + (∑ v : V, chg v) := le_add_of_nonneg_right hchg_nonneg
      _ = ∑ v : V, (probD v + chg v) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ v : V, (1 / 6 + hValQ (G.degree v)) := Finset.sum_le_sum (fun v _ => hpointwise v)
      _ = (∑ _v : V, (1 / 6 : ℚ)) + ∑ v : V, hValQ (G.degree v) := Finset.sum_add_distrib
      _ = (n : ℚ) / 6 + ∑ v : V, hValQ (G.degree v) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  set N := max 10 n
  have hdeg_group : ∑ v : V, hValQ (G.degree v) ≤
      (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
    have hmaps : ∀ v ∈ (Finset.univ : Finset V), G.degree v ∈ Finset.Ico 3 N := by
      intro v _
      exact Finset.mem_Ico.mpr ⟨hdeg3 v, lt_of_lt_of_le (G.degree_lt_card_verts v) (le_max_right 10 n)⟩
    have hfiber : ∑ v : V, hValQ (G.degree v) =
        ∑ d ∈ Finset.Ico 3 N,
          ((Finset.univ.filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
          Finset.sum_const, nsmul_eq_mul]
    rw [hfiber]
    have hle_m : ∑ d ∈ Finset.Ico 3 N,
        ((Finset.univ.filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d ≤
        (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hValQ d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd3 : 3 ≤ d := (Finset.mem_Ico.mp hd).1
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_filter_deg_eq_le G d)
        (hValQ_nonneg d hd3)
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
          ((Finset.univ.filter (fun v : V => G.degree v = d)).card : ℚ) * hValQ d
        ≤ (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hValQ d := hle_m
      _ ≤ (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
          rw [hsplit]; exact mul_le_mul_of_nonneg_left (by linarith) hm_nn
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hn_rat : (n : ℚ) ≤ 64 * (m : ℚ) := by exact_mod_cast hn_le
  have hlt_rat : (gamma2 G : ℚ) < 18 * (m : ℚ) := by
    calc (gamma2 G : ℚ)
        ≤ (n : ℚ) / 6 + ∑ v : V, hValQ (G.degree v) := hsum_all
      _ ≤ 64 * (m : ℚ) / 6 + (m : ℚ) * ((∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by
          linarith [hdeg_group]
      _ = (m : ℚ) * ((64 / 6 : ℚ) + (∑ d ∈ Finset.Icc 3 9, hValQ d) + tailT 10) := by ring
      _ < (m : ℚ) * 18 := mul_lt_mul_of_pos_left total_const_lt_18 hm_pos
      _ = 18 * (m : ℚ) := by ring
  have hlt_nat : gamma2 G < 18 * m := by exact_mod_cast hlt_rat
  rw [hq, ha, add_zero]
  omega

end MainTheorem

end WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf
