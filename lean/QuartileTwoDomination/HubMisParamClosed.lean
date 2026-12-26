module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Q18A0InfClosed

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HubMisParam

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf

section ParamDefs

def gOutP (p : ℚ) (d : ℕ) : ℚ :=
  (1 - p) ^ d + (d : ℚ) * p * (1 - p) ^ (d - 1)

def pGe1P (p : ℚ) (z : ℕ) : ℚ :=
  1 - (1 - p) ^ z

def pGe2P (p : ℚ) (z : ℕ) : ℚ :=
  if z = 0 then 0 else 1 - (1 - p) ^ z - (z : ℚ) * p * (1 - p) ^ (z - 1)

def hValP (p : ℚ) (D d : ℕ) : ℚ :=
  if d ≤ D then gOutP p d - p else (1 - p) * gOutP p d

def tailTP (p : ℚ) (k : ℕ) : ℚ :=
  ((k : ℚ) + 2 * (1 - p) / p) * (1 - p) ^ k

def c1CoefP (p : ℚ) (D e : ℕ) : ℚ :=
  if e = 1 then 1 else ((e : ℚ) / ((e : ℚ) - 1)) * pGe2P p (D - 1)

def ubS0P (p : ℚ) (D : ℕ) (M : ℚ) (d e : ℕ) : ℚ :=
  let r := d - e
  (1 - p) * (1 - p) ^ r * c1CoefP p D e +
    (if 1 ≤ r then (1 - p) * p * (1 - p) ^ (r - 1) *
      ((r : ℚ) * pGe2P p (D - 1) + M) else 0)

def ubS1P (p : ℚ) (D d e : ℕ) : ℚ :=
  if e = 0 then (1 - p) * (1 - p) ^ (d - 1)
  else (1 - p) * (1 - p) ^ (d - 1 - e) * pGe2P p (D - 1)

lemma gOutP_nonneg (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (d : ℕ) : 0 ≤ gOutP p d := by
  unfold gOutP
  have hq : 0 ≤ 1 - p := by linarith
  positivity

lemma pGe1P_mono (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℕ} (h : a ≤ b) :
    pGe1P p a ≤ pGe1P p b := by
  unfold pGe1P
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  have hpow : (1 - p) ^ b ≤ (1 - p) ^ a := pow_le_pow_of_le_one hq0 hq1 h
  linarith

lemma pGe2P_succ_ge (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (z : ℕ) :
    pGe2P p z ≤ pGe2P p (z + 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  cases z with
  | zero =>
    unfold pGe2P; simp
  | succ k =>
    unfold pGe2P
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hpow : (1 - p) ^ (k + 1 + 1) = (1 - p) * (1 - p) ^ (k + 1) := pow_succ' _ _
    have hpow2 : (1 - p) ^ (k + 1) = (1 - p) * (1 - p) ^ k := pow_succ' _ _
    have hdiff : (1 - (1 - p) ^ (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℚ) * p * (1 - p) ^ (k + 1)) -
        (1 - (1 - p) ^ (k + 1) - ((k + 1 : ℕ) : ℚ) * p * (1 - p) ^ k) =
        ((k + 1 : ℕ) : ℚ) * p * p * (1 - p) ^ k := by
      rw [hpow, hpow2]; push_cast; ring
    have hnn : 0 ≤ ((k + 1 : ℕ) : ℚ) * p * p * (1 - p) ^ k := by positivity
    linarith

lemma pGe2P_mono (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b : ℕ} (h : a ≤ b) :
    pGe2P p a ≤ pGe2P p b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (pGe2P_succ_ge p hp0 hp1 _)

lemma tailTP_sub_succ (p : ℚ) (hp0 : 0 < p) (k : ℕ) (hk : 1 ≤ k) :
    tailTP p k - tailTP p (k + 1) = (1 - p) * gOutP p k := by
  unfold tailTP gOutP
  have hk1 : (1 - p) ^ k = (1 - p) * (1 - p) ^ (k - 1) := by
    cases k with | zero => omega | succ m => simp [pow_succ']
  rw [pow_succ', hk1]
  have hpne : p ≠ 0 := ne_of_gt hp0
  push_cast
  field_simp [hpne]
  ring

lemma sum_hValP_Ico_le (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1) (D N : ℕ) (hD : 1 ≤ D) (hN : D + 1 ≤ N) :
    ∑ d ∈ Finset.Ico (D + 1) N, hValP p D d ≤ tailTP p (D + 1) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hsum : ∀ n : ℕ, D + 1 ≤ n →
      ∑ d ∈ Finset.Ico (D + 1) n, (1 - p) * gOutP p d = tailTP p (D + 1) - tailTP p n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih, ← tailTP_sub_succ p hp0 k (by omega)]
      ring
  have hcongr : ∑ d ∈ Finset.Ico (D + 1) N, hValP p D d =
      ∑ d ∈ Finset.Ico (D + 1) N, (1 - p) * gOutP p d := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hgt : ¬ d ≤ D := by have := (Finset.mem_Ico.mp hd).1; omega
    simp [hValP, hgt]
  rw [hcongr, hsum N hN]
  have htnn : 0 ≤ tailTP p N := by unfold tailTP; positivity
  linarith

end ParamDefs

section BernParam

variable {α : Type*} [DecidableEq α]

def bernW (U A : Finset α) (p : ℚ) : ℚ :=
  p ^ A.card * (1 - p) ^ (U.card - A.card)

omit [DecidableEq α] in
lemma bernW_nonneg (U A : Finset α) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernW U A p := by
  unfold bernW; have hq : 0 ≤ 1 - p := by linarith
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq _)

lemma sum_powerset_bern (U : Finset α) (p : ℚ) :
    ∑ A ∈ U.powerset, bernW U A p = 1 := by
  induction U using Finset.induction_on with
  | empty => simp [bernW]
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ A ∈ s.powerset, bernW (insert x s) A p =
          (1 - p) * ∑ A ∈ s.powerset, bernW s A p := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun A hA => ?_)
        have hle : A.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
        unfold bernW; rw [Finset.card_insert_of_notMem hx, Nat.succ_sub hle, pow_succ]; ring
      have h2 : ∑ A ∈ s.powerset.image (insert x), bernW (insert x s) A p =
          p * ∑ A ∈ s.powerset, bernW s A p := by
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl (fun A hA => ?_)
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          unfold bernW
          rw [Finset.card_insert_of_notMem hxA, Finset.card_insert_of_notMem hx,
              Nat.succ_sub_succ, pow_succ]; ring
        · intro A hA B hB hEq
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun t => t.erase x) hEq
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
      rw [h1, h2, ih]; ring
    · rw [Finset.disjoint_left]; intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

lemma sum_powerset_bern_split (U T : Finset α) (hTU : T ⊆ U) (p : ℚ) (f : Finset α → ℚ) :
    ∑ A ∈ U.powerset, f (A ∩ T) * bernW U A p =
      ∑ B ∈ T.powerset, f B * bernW T B p := by
  set R := U \ T
  have hdisj : Disjoint T R := Finset.disjoint_sdiff
  have hunion : T ∪ R = U := Finset.union_sdiff_of_subset hTU
  have hcard : U.card = T.card + R.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hbij : ∑ A ∈ U.powerset, f (A ∩ T) * bernW U A p =
      ∑ B ∈ T.powerset, ∑ C ∈ R.powerset, f B * bernW T B p * bernW R C p := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun A _ => (A ∩ T, A \ T)) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨Finset.inter_subset_right, fun x hx => ?_⟩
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
      · rw [Finset.mem_powerset]; intro x hx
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
      have hsubR : A \ T ⊆ R := fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hA (Finset.mem_sdiff.mp hx).1,
          (Finset.mem_sdiff.mp hx).2⟩
      have hle2 : (A \ T).card ≤ R.card := Finset.card_le_card hsubR
      have hsubc : U.card - A.card = (T.card - (A ∩ T).card) + (R.card - (A \ T).card) := by omega
      unfold bernW; rw [hsubc, hAc, pow_add, pow_add]; ring
  rw [hbij]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [← Finset.mul_sum, sum_powerset_bern, mul_one]

lemma bern_sum_card_le_one (Z : Finset α) (p : ℚ) :
    ∑ C ∈ Z.powerset.filter (fun C => C.card ≤ 1), bernW Z C p = gOutP p Z.card := by
  have hsplit : Z.powerset.filter (fun C => C.card ≤ 1) =
      {∅} ∪ Z.image (fun z => {z}) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨hCZ, hle1⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Or.inl (Finset.card_eq_zero.mp h0)
      · obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp h1
        exact Or.inr ⟨z, hCZ (Finset.mem_singleton_self z), rfl⟩
    · rintro (rfl | ⟨z, hzZ, rfl⟩)
      · exact ⟨Finset.empty_subset Z, by simp⟩
      · exact ⟨Finset.singleton_subset_iff.mpr hzZ, by simp⟩
  have hdisj : Disjoint ({∅} : Finset (Finset α)) (Z.image (fun z => {z})) := by
    rw [Finset.disjoint_left]; intro C h1 h2
    rw [Finset.mem_singleton] at h1; subst h1
    rcases Finset.mem_image.mp h2 with ⟨z, _, hz⟩
    exact Finset.singleton_ne_empty z hz
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton,
      Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  have h0 : bernW Z ∅ p = (1 - p) ^ Z.card := by simp [bernW]
  have h1 : ∑ z ∈ Z, bernW Z {z} p = (Z.card : ℚ) * p * (1 - p) ^ (Z.card - 1) := by
    have : ∀ z ∈ Z, bernW Z {z} p = p * (1 - p) ^ (Z.card - 1) := by
      intro z _; unfold bernW; simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]; ring
  rw [h0, h1]; rfl

lemma bern_sum_card_ge1 (Z : Finset α) (p : ℚ) :
    ∑ C ∈ Z.powerset.filter (fun C => 1 ≤ C.card), bernW Z C p = pGe1P p Z.card := by
  have hcomp := Finset.sum_filter_add_sum_filter_not Z.powerset (fun C => 1 ≤ C.card)
    (fun C => bernW Z C p)
  rw [sum_powerset_bern] at hcomp
  have h0 : Z.powerset.filter (fun C => ¬ 1 ≤ C.card) = {∅} := by
    ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, not_le]
    exact ⟨fun ⟨_, h⟩ => Finset.card_eq_zero.mp (by omega),
           fun h => h ▸ ⟨Finset.empty_subset Z, by simp⟩⟩
  rw [h0, Finset.sum_singleton] at hcomp
  have hbe : bernW Z ∅ p = (1 - p) ^ Z.card := by simp [bernW]
  unfold pGe1P; linarith

lemma bern_sum_card_ge2 (Z : Finset α) (p : ℚ) :
    ∑ C ∈ Z.powerset.filter (fun C => 2 ≤ C.card), bernW Z C p = pGe2P p Z.card := by
  by_cases hZ0 : Z.card = 0
  · have hZ : Z = ∅ := Finset.card_eq_zero.mp hZ0
    subst hZ; unfold pGe2P
    have hemp : (∅ : Finset α).powerset.filter (fun C => 2 ≤ C.card) = ∅ := by
      ext C; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty,
        Finset.notMem_empty, iff_false, not_and]; rintro rfl; simp
    rw [hemp]; simp
  · have hcomp := Finset.sum_filter_add_sum_filter_not Z.powerset (fun C => 2 ≤ C.card)
      (fun C => bernW Z C p)
    rw [sum_powerset_bern] at hcomp
    have hle1 : Z.powerset.filter (fun C => ¬ 2 ≤ C.card) =
        Z.powerset.filter (fun C => C.card ≤ 1) := by
      ext C; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hle1, bern_sum_card_le_one] at hcomp
    unfold pGe2P gOutP at *; simp only [hZ0, ↓reduceIte]; linarith

lemma bern_restrict (P B B0 : Finset α) (hBP : B ⊆ P) (hB0 : B0 ⊆ B) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0), bernW P A p = bernW B B0 p := by
  have h := sum_powerset_bern_split P B hBP p (fun X => if X = B0 then (1 : ℚ) else 0)
  have hlhs : ∑ A ∈ P.powerset, (if A ∩ B = B0 then (1 : ℚ) else 0) * bernW P A p =
      ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0), bernW P A p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun A _ => ?_)
    split_ifs <;> ring
  have hrhs : ∑ X ∈ B.powerset, (if X = B0 then (1 : ℚ) else 0) * bernW B X p = bernW B B0 p := by
    have h1 : ∑ X ∈ B.powerset, (if X = B0 then (1 : ℚ) else 0) * bernW B X p =
        ∑ X ∈ B.powerset, if X = B0 then bernW B X p else 0 :=
      Finset.sum_congr rfl (fun X _ => by split_ifs <;> ring)
    rw [h1, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_powerset.mpr hB0) h)]
  rw [← hlhs, h, hrhs]

lemma bern_restrict_indep (P B B0 Z : Finset α) (hBP : B ⊆ P) (hZP : Z ⊆ P)
    (hdisj : Disjoint B Z) (hB0 : B0 ⊆ B) (p : ℚ) (qPred : Finset α → Prop) [DecidablePred qPred] :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ qPred (A ∩ Z)), bernW P A p =
      bernW B B0 p * ∑ C ∈ Z.powerset.filter qPred, bernW Z C p := by
  have hBZ : B ∪ Z ⊆ P := Finset.union_subset hBP hZP
  have h := sum_powerset_bern_split P (B ∪ Z) hBZ p
    (fun X => if X ∩ B = B0 ∧ qPred (X ∩ Z) then (1 : ℚ) else 0)
  have hlhs : ∑ A ∈ P.powerset,
      (if (A ∩ (B ∪ Z)) ∩ B = B0 ∧ qPred ((A ∩ (B ∪ Z)) ∩ Z) then (1 : ℚ) else 0) * bernW P A p =
      ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ qPred (A ∩ Z)), bernW P A p := by
    have hsimp : ∀ A : Finset α, (A ∩ (B ∪ Z)) ∩ B = A ∩ B ∧ (A ∩ (B ∪ Z)) ∩ Z = A ∩ Z := by
      intro A; constructor <;> (ext x; simp only [Finset.mem_inter, Finset.mem_union]; tauto)
    have hEq : ∑ A ∈ P.powerset,
        (if (A ∩ (B ∪ Z)) ∩ B = B0 ∧ qPred ((A ∩ (B ∪ Z)) ∩ Z) then (1 : ℚ) else 0) * bernW P A p =
        ∑ A ∈ P.powerset, (if A ∩ B = B0 ∧ qPred (A ∩ Z) then bernW P A p else 0) := by
      refine Finset.sum_congr rfl (fun A _ => ?_)
      rw [(hsimp A).1, (hsimp A).2]; split_ifs <;> ring
    rw [hEq, Finset.sum_filter]
  rw [← hlhs, h]
  have hcard : (B ∪ Z).card = B.card + Z.card := Finset.card_union_of_disjoint hdisj
  have hbij : ∑ X ∈ (B ∪ Z).powerset,
      (if X ∩ B = B0 ∧ qPred (X ∩ Z) then (1 : ℚ) else 0) * bernW (B ∪ Z) X p =
      ∑ C ∈ Z.powerset.filter qPred, bernW B B0 p * bernW Z C p := by
    have hf : ∑ X ∈ (B ∪ Z).powerset,
        (if X ∩ B = B0 ∧ qPred (X ∩ Z) then (1 : ℚ) else 0) * bernW (B ∪ Z) X p =
        ∑ X ∈ (B ∪ Z).powerset.filter (fun X => X ∩ B = B0 ∧ qPred (X ∩ Z)), bernW (B ∪ Z) X p := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun X _ => ?_); split_ifs <;> ring
    rw [hf]
    refine Finset.sum_bij (fun X _ => X ∩ Z) ?_ ?_ ?_ ?_
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨_, _, hq⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hq⟩
    · intro X1 hX1 X2 hX2 hEq
      rcases Finset.mem_filter.mp hX1 with ⟨hX1s, hX1B, _⟩
      rcases Finset.mem_filter.mp hX2 with ⟨hX2s, hX2B, _⟩
      ext x
      have hx1 : x ∈ X1 ↔ x ∈ X1 ∩ B ∨ x ∈ X1 ∩ Z := by
        simp only [Finset.mem_inter]
        constructor
        · intro hx; rcases Finset.mem_union.mp (Finset.mem_powerset.mp hX1s hx) with hB | hZ
          · exact Or.inl ⟨hx, hB⟩
          · exact Or.inr ⟨hx, hZ⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hx2 : x ∈ X2 ↔ x ∈ X2 ∩ B ∨ x ∈ X2 ∩ Z := by
        simp only [Finset.mem_inter]
        constructor
        · intro hx; rcases Finset.mem_union.mp (Finset.mem_powerset.mp hX2s hx) with hB | hZ
          · exact Or.inl ⟨hx, hB⟩
          · exact Or.inr ⟨hx, hZ⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      rw [hx1, hx2, hX1B, hX2B, hEq]
    · intro C hC
      rcases Finset.mem_filter.mp hC with ⟨hCZ, hqC⟩
      have hCZ' : C ⊆ Z := Finset.mem_powerset.mp hCZ
      have hdBC : Disjoint B0 C := Disjoint.mono hB0 hCZ' hdisj
      have h1 : (B0 ∪ C) ∩ B = B0 := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hB0x | hCx, hBx⟩
          · exact hB0x
          · exact absurd hBx (Finset.disjoint_right.mp hdisj (hCZ' hCx))
        · intro hB0x; exact ⟨Or.inl hB0x, hB0 hB0x⟩
      have h2 : (B0 ∪ C) ∩ Z = C := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hB0x | hCx, hZx⟩
          · exact absurd hZx (Finset.disjoint_left.mp hdisj (hB0 hB0x))
          · exact hCx
        · intro hCx; exact ⟨Or.inr hCx, hCZ' hCx⟩
      refine ⟨B0 ∪ C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset_union hB0 hCZ'), h1, by rw [h2]; exact hqC⟩, h2⟩
    · intro X hX
      rcases Finset.mem_filter.mp hX with ⟨hXs, hXB, _⟩
      have hXsub : X ⊆ B ∪ Z := Finset.mem_powerset.mp hXs
      have hXeq : X = B0 ∪ (X ∩ Z) := by
        rw [← hXB]; ext x; simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · intro hx; rcases Finset.mem_union.mp (hXsub hx) with hB | hZ
          · exact Or.inl ⟨hx, hB⟩
          · exact Or.inr ⟨hx, hZ⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hd : Disjoint B0 (X ∩ Z) := Disjoint.mono hB0 Finset.inter_subset_right hdisj
      have hXc : X.card = B0.card + (X ∩ Z).card := by
        conv_lhs => rw [hXeq]; exact Finset.card_union_of_disjoint hd
      have hle1 : B0.card ≤ B.card := Finset.card_le_card hB0
      have hle2 : (X ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
      have hsubc : (B ∪ Z).card - X.card = (B.card - B0.card) + (Z.card - (X ∩ Z).card) := by omega
      unfold bernW; rw [hsubc, hXc, pow_add, pow_add]; ring
  rw [hbij, ← Finset.mul_sum]

lemma bern_restrict_ge1 (P B B0 Z : Finset α) (hBP : B ⊆ P) (hZP : Z ⊆ P)
    (hdisj : Disjoint B Z) (hB0 : B0 ⊆ B) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ 1 ≤ (A ∩ Z).card), bernW P A p =
      bernW B B0 p * pGe1P p Z.card := by
  rw [bern_restrict_indep P B B0 Z hBP hZP hdisj hB0 p (fun C => 1 ≤ C.card), bern_sum_card_ge1]

lemma bern_restrict_ge2 (P B B0 Z : Finset α) (hBP : B ⊆ P) (hZP : Z ⊆ P)
    (hdisj : Disjoint B Z) (hB0 : B0 ⊆ B) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ B = B0 ∧ 2 ≤ (A ∩ Z).card), bernW P A p =
      bernW B B0 p * pGe2P p Z.card := by
  rw [bern_restrict_indep P B B0 Z hBP hZP hdisj hB0 p (fun C => 2 ≤ C.card), bern_sum_card_ge2]

lemma bern_mem_A_eq (P : Finset α) (v : α) (hvP : v ∈ P) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => v ∈ A), bernW P A p = p := by
  have hf : P.powerset.filter (fun A => v ∈ A) = P.powerset.filter (fun A => A ∩ {v} = {v}) := by
    ext A; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hAP, hvA⟩; refine ⟨hAP, ?_⟩; ext x; simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ => h, fun h => by subst h; exact ⟨hvA, rfl⟩⟩
    · rintro ⟨hAP, heq⟩; refine ⟨hAP, ?_⟩
      have : v ∈ A ∩ {v} := by rw [heq]; exact Finset.mem_singleton_self v
      exact (Finset.mem_inter.mp this).1
  rw [hf, bern_restrict P {v} {v} (Finset.singleton_subset_iff.mpr hvP) (Subset.refl _) p]
  unfold bernW; simp

lemma bern_empty_insert (P Np : Finset α) (v : α) (hvP : v ∈ P) (hNpP : Np ⊆ P)
    (hvNp : v ∉ Np) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => A ∩ insert v Np = ∅), bernW P A p =
      (1 - p) * (1 - p) ^ Np.card := by
  rw [bern_restrict P (insert v Np) ∅ (Finset.insert_subset hvP hNpP) (Finset.empty_subset _) p]
  unfold bernW; simp [Finset.card_insert_of_notMem hvNp, pow_succ']

lemma bern_le_one_insert (P Np : Finset α) (v : α) (hvP : v ∈ P) (hNpP : Np ⊆ P)
    (hvNp : v ∉ Np) (p : ℚ) :
    ∑ A ∈ P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1), bernW P A p =
      (1 - p) * gOutP p Np.card := by
  have hdisj : Disjoint ({v} : Finset α) Np := Finset.disjoint_singleton_left.mpr hvNp
  have hf : P.powerset.filter (fun A => v ∉ A ∧ (A ∩ Np).card ≤ 1) =
      P.powerset.filter (fun A => A ∩ {v} = ∅ ∧ (A ∩ Np).card ≤ 1) := by
    ext A; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hAP, hvA, hle⟩; refine ⟨hAP, ?_, hle⟩
      ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨hxA, rfl⟩; exact hvA hxA
    · rintro ⟨hAP, hemp, hle⟩; refine ⟨hAP, ?_, hle⟩
      intro hvA; have : v ∈ A ∩ {v} := Finset.mem_inter.mpr ⟨hvA, Finset.mem_singleton_self v⟩
      rw [hemp] at this; exact Finset.notMem_empty v this
  rw [hf, bern_restrict_indep P {v} ∅ Np (Finset.singleton_subset_iff.mpr hvP) hNpP hdisj
      (Finset.empty_subset _) p (fun C => C.card ≤ 1), bern_sum_card_le_one]
  unfold bernW; simp

end BernParam

section ParamProb

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def lowDegSetP (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter (fun v : V => G.degree v ≤ 2)

def lowPoolD (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Finset V :=
  Finset.univ.filter (fun v : V => 3 ≤ G.degree v ∧ G.degree v ≤ D)

def cleanLowPoolD (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : Finset V :=
  (lowPoolD G D).filter (fun u => ∀ w ∈ lowDegSetP G, ¬ G.Adj w u)

def coveredByCleanD (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (S : Finset V) : Finset V :=
  (cleanLowPoolD G D).filter (fun u => u ∈ S ∨ ∃ x ∈ S, G.Adj x u)

lemma exists_greedy_hubs_avoiding_D (D : ℕ) :
    ∃ S : Finset V,
      Disjoint S (lowDegSetP G) ∧
      5 * S.card ≤ (coveredByCleanD G D S).card ∧
      ∀ x : V, x ∉ lowDegSetP G → x ∉ S →
        ((cleanLowPoolD G D \ coveredByCleanD G D S).filter (G.Adj x)).card ≤ 4 := by
  have hstep : ∀ k : ℕ, ∀ S : Finset V,
      Disjoint S (lowDegSetP G) →
      5 * S.card ≤ (coveredByCleanD G D S).card →
      Fintype.card V - S.card ≤ k →
      ∃ S' : Finset V,
        Disjoint S' (lowDegSetP G) ∧
        5 * S'.card ≤ (coveredByCleanD G D S').card ∧
        ∀ x : V, x ∉ lowDegSetP G → x ∉ S' →
          ((cleanLowPoolD G D \ coveredByCleanD G D S').filter (G.Adj x)).card ≤ 4 := by
    intro k
    induction k with
    | zero =>
      intro S hdisjS h5 hrem
      refine ⟨S, hdisjS, h5, fun x _ hx => ?_⟩
      have hScard : S.card = Fintype.card V := by have := Finset.card_le_univ S; omega
      have hSu : S = Finset.univ := Finset.eq_univ_of_card S hScard
      exact absurd (hSu ▸ Finset.mem_univ x) hx
    | succ k ih =>
      intro S hdisjS h5 hrem
      by_cases hex : ∃ x : V, x ∉ lowDegSetP G ∧ x ∉ S ∧
          5 ≤ ((cleanLowPoolD G D \ coveredByCleanD G D S).filter (G.Adj x)).card
      · obtain ⟨x, hxL, hxS, hx5⟩ := hex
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
        have h5' : 5 * (insert x S).card ≤ (coveredByCleanD G D (insert x S)).card := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        have hrem' : Fintype.card V - (insert x S).card ≤ k := by
          rw [Finset.card_insert_of_notMem hxS]; omega
        exact ih (insert x S) hdisjS' h5' hrem'
      · push Not at hex
        refine ⟨S, hdisjS, h5, fun x hxL hxS => Nat.lt_succ_iff.mp (hex x hxL hxS)⟩
  exact hstep (Fintype.card V) ∅ (Finset.disjoint_empty_left _) (by simp [coveredByCleanD]) (by simp)

lemma bern_uBad_eq (S U : Finset V) (u : V) (huU : u ∈ U)
    (hNuP : G.neighborFinset u ⊆ (Finset.univ \ S) \ U) (p : ℚ) :
    let P := (Finset.univ \ S) \ U
    ∑ A ∈ P.powerset.filter (fun A => u ∈ uBad G S U A), bernW P A p = gOutP p (G.degree u) := by
  intro P
  set Nu := G.neighborFinset u
  have hEq : P.powerset.filter (fun A => u ∈ uBad G S U A) =
      P.powerset.filter (fun A => (A ∩ Nu).card ≤ 1) := by
    ext A; simp only [Finset.mem_filter, uBad, huU, true_and]
    have hAN : A.filter (G.Adj u) = A ∩ Nu := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Nu]
    rw [hAN]
  rw [hEq]
  have h := sum_powerset_bern_split P Nu hNuP p (fun X => if X.card ≤ 1 then (1 : ℚ) else 0)
  have hlhs : ∑ A ∈ P.powerset, (if (A ∩ Nu).card ≤ 1 then (1 : ℚ) else 0) * bernW P A p =
      ∑ A ∈ P.powerset.filter (fun A => (A ∩ Nu).card ≤ 1), bernW P A p := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun A _ => ?_); split_ifs <;> ring
  have hrhs : ∑ X ∈ Nu.powerset, (if X.card ≤ 1 then (1 : ℚ) else 0) * bernW Nu X p =
      gOutP p Nu.card := by
    have : ∑ X ∈ Nu.powerset, (if X.card ≤ 1 then (1 : ℚ) else 0) * bernW Nu X p =
        ∑ X ∈ Nu.powerset.filter (fun X => X.card ≤ 1), bernW Nu X p := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl (fun X _ => ?_); split_ifs <;> ring
    rw [this, bern_sum_card_le_one]
  rw [← hlhs, h, hrhs]; rfl

lemma prob_pBad_s1_ge1_P (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : ℕ)
    (S U : Finset V) (v : V)
    (hvP : v ∈ (Finset.univ \ S) \ U)
    (hs1 : (S.filter (G.Adj v)).card = 1)
    (hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ (Finset.univ \ S) \ U)
    (hUdeg : ∀ u ∈ U, G.degree u ≤ D)
    (u0 : V) (hu0U : u0 ∈ U) (hu0adj : G.Adj v u0) :
    let P := (Finset.univ \ S) \ U
    let Np := P.filter (G.Adj v)
    ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A), bernW P A p ≤
      (1 - p) * (1 - p) ^ Np.card * pGe2P p (D - 1) := by
  intro P Np
  set B := insert v Np
  set Z := G.neighborFinset u0 \ B
  have hNpP : Np ⊆ P := Finset.filter_subset _ P
  have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hBP : B ⊆ P := Finset.insert_subset hvP hNpP
  have hZP : Z ⊆ P := Subset.trans Finset.sdiff_subset (hNuP u0 hu0U)
  have hdisj : Disjoint B Z := Finset.disjoint_sdiff
  have hZcard : Z.card ≤ D - 1 := by
    have hvNu0 : v ∈ G.neighborFinset u0 :=
      (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ hu0adj)
    have hsub : Z ⊆ (G.neighborFinset u0).erase v := by
      intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxB⟩
      exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvNu0] at hcard
    have := hUdeg u0 hu0U; change (G.neighborFinset u0).card ≤ D at this; omega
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
      intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
      refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
      intro hxB; have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
      rw [hAB] at this; exact Finset.notMem_empty x this
    exact Finset.mem_filter.mpr ⟨hAP, hAB, le_trans h2u0 (Finset.card_le_card hsubZ)⟩
  have hle_sum : ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A), bernW P A p ≤
      ∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ Z).card), bernW P A p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_ev (fun A _ _ => bernW_nonneg P A p hp0 hp1)
  rw [bern_restrict_ge2 P B ∅ Z hBP hZP hdisj (Finset.empty_subset B) p] at hle_sum
  have hb0 : bernW B ∅ p = (1 - p) * (1 - p) ^ Np.card := by
    unfold bernW; simp [Finset.card_insert_of_notMem hvNp, pow_succ', B]
  rw [hb0] at hle_sum
  have hq0 : 0 ≤ 1 - p := by linarith
  exact le_trans hle_sum (mul_le_mul_of_nonneg_left (pGe2P_mono p hp0 hp1 hZcard) (by positivity))

lemma prob_pBad_s0_ge1_P (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : ℕ) (M : ℚ)
    (htri : ∀ t : ℕ, t ≤ D - 1 → (t : ℚ) * (pGe1P p (D - 1 - t) - pGe2P p (D - 1)) ≤ M)
    (S U : Finset V) (v : V)
    (hvP : v ∈ (Finset.univ \ S) \ U)
    (hs0 : (S.filter (G.Adj v)).card = 0)
    (hNuP : ∀ u ∈ U, G.neighborFinset u ⊆ (Finset.univ \ S) \ U)
    (hUdeg : ∀ u ∈ U, G.degree u ≤ D)
    (he1 : 1 ≤ (U.filter (G.Adj v)).card) :
    let P := (Finset.univ \ S) \ U
    let e := (U.filter (G.Adj v)).card
    ∑ A ∈ P.powerset.filter (fun A => v ∈ pBad G S U A), bernW P A p ≤
      ubS0P p D M (G.degree v) e := by
  intro P e
  have hq0 : 0 ≤ 1 - p := by linarith
  set Np := P.filter (G.Adj v)
  set Nu := U.filter (G.Adj v)
  set B := insert v Np
  have hNpP : Np ⊆ P := Finset.filter_subset _ P
  have hvNp : v ∉ Np := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
  have hBP : B ⊆ P := Finset.insert_subset hvP hNpP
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
  have hF_split : ∑ A ∈ F, bernW P A p ≤ (∑ A ∈ F0, bernW P A p) + ∑ A ∈ F1, bernW P A p := by
    have hdisj01 : Disjoint F0 F1 := by
      rw [Finset.disjoint_left]; intro A h0 h1
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    calc ∑ A ∈ F, bernW P A p
        ≤ ∑ A ∈ F0 ∪ F1, bernW P A p :=
          Finset.sum_le_sum_of_subset_of_nonneg hF_sub (fun A _ _ => bernW_nonneg P A p hp0 hp1)
      _ = (∑ A ∈ F0, bernW P A p) + ∑ A ∈ F1, bernW P A p := Finset.sum_union hdisj01
  -- Bound Part 1 (`F0`)
  have hF0_bound : ∑ A ∈ F0, bernW P A p ≤ (1 - p) * (1 - p) ^ Np.card * c1CoefP p D e := by
    by_cases heq1 : e = 1
    · unfold c1CoefP; simp only [heq1, ↓reduceIte, mul_one]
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
      calc ∑ A ∈ F0, bernW P A p
          ≤ ∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅), bernW P A p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub0 (fun A _ _ => bernW_nonneg P A p hp0 hp1)
        _ = (1 - p) * (1 - p) ^ Np.card := bern_empty_insert P Np v hvP hNpP hvNp p
    · unfold c1CoefP; simp only [heq1, ↓reduceIte]
      have he2 : 2 ≤ e := by change 1 ≤ e at he1; omega
      have hmarkov : ((e : ℚ) - 1) * ∑ A ∈ F0, bernW P A p ≤
          ∑ u ∈ Nu, ∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
            bernW P A p := by
        rw [Finset.mul_sum]
        calc ∑ A ∈ F0, ((e : ℚ) - 1) * bernW P A p
            ≤ ∑ A ∈ F0, ∑ u ∈ Nu,
                if A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card then bernW P A p else 0 := by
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
                have hpart_Nu := Finset.card_filter_add_card_filter_not (s := Nu) (p := fun u => u ∈ uBad G S U A)
                have hbad_le1 : (Nu.filter (fun u => u ∈ uBad G S U A)).card ≤ 1 := by
                  have hsub_ub : Nu.filter (fun u => u ∈ uBad G S U A) ⊆ (uBad G S U A).filter (G.Adj v) := by
                    intro u hu; rcases Finset.mem_filter.mp hu with ⟨huNu, huUb⟩
                    exact Finset.mem_filter.mpr ⟨huUb, (Finset.mem_filter.mp huNu).2⟩
                  have := Finset.card_le_card hsub_ub; omega
                change e - 1 ≤ _; change _ = e at hpart_Nu; omega
              have hsub_good : Nu.filter (fun u => u ∉ uBad G S U A) ⊆
                  Nu.filter (fun u => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card) := by
                intro u hu; rcases Finset.mem_filter.mp hu with ⟨huNu, huNotUb⟩
                have huU : u ∈ U := (Finset.mem_filter.mp huNu).1
                have h2u : 2 ≤ (A.filter (G.Adj u)).card := by
                  have := mt (fun h => Finset.mem_filter.mpr ⟨huU, h⟩) huNotUb; omega
                have hsubZ : A.filter (G.Adj u) ⊆ A ∩ (G.neighborFinset u \ B) := by
                  intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
                  refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
                  intro hxB; have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                  rw [hAB] at this; exact Finset.notMem_empty x this
                exact Finset.mem_filter.mpr ⟨huNu, hAB, le_trans h2u (Finset.card_le_card hsubZ)⟩
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
              have hcast_le : ((e : ℚ) - 1) ≤
                  ((Nu.filter (fun u => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card)).card : ℚ) := by
                have h1 : (e - 1 : ℕ) ≤ (Nu.filter (fun u => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card)).card :=
                  le_trans hgood_ge (Finset.card_le_card hsub_good)
                have h2 : ((e - 1 : ℕ) : ℚ) = (e : ℚ) - 1 := Nat.cast_sub (by omega)
                rw [← h2]; exact_mod_cast h1
              exact mul_le_mul_of_nonneg_right hcast_le (bernW_nonneg P A p hp0 hp1)
          _ = ∑ u ∈ Nu, ∑ A ∈ F0,
                if A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card then bernW P A p else 0 := Finset.sum_comm
          _ ≤ ∑ u ∈ Nu, ∑ A ∈ P.powerset.filter
                (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card), bernW P A p := by
              refine Finset.sum_le_sum (fun u _ => ?_)
              rw [← Finset.sum_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
                (fun A _ _ => bernW_nonneg P A p hp0 hp1)
              rcases Finset.mem_filter.mp hA with ⟨hAF0, hcond⟩
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hAF0).1).1, hcond⟩
      have hterm_le : ∀ u ∈ Nu,
          ∑ A ∈ P.powerset.filter (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card),
            bernW P A p ≤ (1 - p) * (1 - p) ^ Np.card * pGe2P p (D - 1) := by
        intro u huNu
        have huU : u ∈ U := (Finset.mem_filter.mp huNu).1
        have huAdj : G.Adj v u := (Finset.mem_filter.mp huNu).2
        set Zu := G.neighborFinset u \ B
        rw [bern_restrict_ge2 P B ∅ Zu hBP (Subset.trans Finset.sdiff_subset (hNuP u huU))
            Finset.disjoint_sdiff (Finset.empty_subset B) p]
        have hb0 : bernW B ∅ p = (1 - p) * (1 - p) ^ Np.card := by
          unfold bernW; simp [Finset.card_insert_of_notMem hvNp, pow_succ', B]
        rw [hb0]
        have hZucard : Zu.card ≤ D - 1 := by
          have hvNu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ huAdj)
          have hsub : Zu ⊆ (G.neighborFinset u).erase v := by
            intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxB⟩
            exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hvNu] at hcard
          have := hUdeg u huU; change (G.neighborFinset u).card ≤ D at this; omega
        exact mul_le_mul_of_nonneg_left (pGe2P_mono p hp0 hp1 hZucard) (by positivity)
      have hsum_le : ∑ u ∈ Nu, ∑ A ∈ P.powerset.filter
            (fun A => A ∩ B = ∅ ∧ 2 ≤ (A ∩ (G.neighborFinset u \ B)).card), bernW P A p ≤
          (e : ℚ) * ((1 - p) * (1 - p) ^ Np.card * pGe2P p (D - 1)) := by
        calc _ ≤ ∑ _u ∈ Nu, ((1 - p) * (1 - p) ^ Np.card * pGe2P p (D - 1)) := Finset.sum_le_sum hterm_le
          _ = (Nu.card : ℚ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = _ := rfl
      have he_sub_pos : (0 : ℚ) < (e : ℚ) - 1 := by
        have h2e : (2 : ℚ) ≤ (e : ℚ) := by exact_mod_cast he2
        linarith
      have hrhs_eq : (1 - p) * (1 - p) ^ Np.card * ((e : ℚ) / ((e : ℚ) - 1) * pGe2P p (D - 1)) =
          ((e : ℚ) * ((1 - p) * (1 - p) ^ Np.card * pGe2P p (D - 1))) / ((e : ℚ) - 1) := by ring
      rw [hrhs_eq, le_div_iff₀ he_sub_pos]
      linarith
  -- Bound Part 2 (`F1`)
  have hF1_bound : ∑ A ∈ F1, bernW P A p ≤
      (if 1 ≤ Np.card then (1 - p) * p * (1 - p) ^ (Np.card - 1) *
        ((Np.card : ℚ) * pGe2P p (D - 1) + M) else 0) := by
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
      have hZT_card : Z.card + T.card ≤ D - 1 := by
        have hvNu0 : v ∈ G.neighborFinset u0 := (SimpleGraph.mem_neighborFinset G _ _).mpr (G.symm.symm _ _ hu0Adj)
        have hvNotT : v ∉ T := fun h => hvNp (Finset.mem_inter.mp h).1
        have hdisjZT : Disjoint Z T := by
          rw [Finset.disjoint_left]; intro x hxZ hxT
          exact (Finset.mem_sdiff.mp hxZ).2 (Finset.mem_insert_of_mem (Finset.mem_inter.mp hxT).1)
        have hsub : Z ∪ T ⊆ (G.neighborFinset u0).erase v := by
          intro x hx; rcases Finset.mem_union.mp hx with hxZ | hxT
          · rcases Finset.mem_sdiff.mp hxZ with ⟨hxN, hxB⟩
            exact Finset.mem_erase.mpr ⟨fun h => hxB (h ▸ Finset.mem_insert_self v Np), hxN⟩
          · exact Finset.mem_erase.mpr ⟨fun h => hvNotT (h ▸ hxT), (Finset.mem_inter.mp hxT).2⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisjZT, Finset.card_erase_of_mem hvNu0] at hcard
        have := hUdeg u0 hu0U; change (G.neighborFinset u0).card ≤ D at this; omega
      have hTle : T.card ≤ D - 1 := by omega
      have hZle : Z.card ≤ D - 1 - T.card := by omega
      have hF1_le_w : ∑ A ∈ F1, bernW P A p ≤
          ∑ w ∈ Np, if w ∈ T then
            ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card), bernW P A p
          else
            ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card), bernW P A p := by
        have hstep1 : ∑ A ∈ F1, bernW P A p ≤
            ∑ A ∈ F1, ∑ w ∈ Np,
              if A ∩ B = {w} ∧ (if w ∈ T then 1 ≤ (A ∩ Z).card else 2 ≤ (A ∩ Z).card)
              then bernW P A p else 0 := by
          refine Finset.sum_le_sum (fun A hA => ?_)
          rcases Finset.mem_filter.mp hA with ⟨hAF, h1⟩
          rcases Finset.mem_filter.mp hAF with ⟨hAP, hvPb⟩
          have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvPb).1).2
          have hle1 := (Finset.mem_filter.mp hvPb).2
          obtain ⟨w, hwEq⟩ := Finset.card_eq_one.mp h1
          have hwIn : w ∈ A ∩ Np := by rw [hwEq]; exact Finset.mem_singleton_self w
          have hwNp : w ∈ Np := (Finset.mem_inter.mp hwIn).2
          have hABw : A ∩ B = {w} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, B]
            constructor
            · rintro ⟨hxA, rfl | hxNp⟩
              · exact absurd hxA hvA
              · have : x ∈ A ∩ Np := Finset.mem_inter.mpr ⟨hxA, hxNp⟩
                rw [hwEq, Finset.mem_singleton] at this; exact this
            · rintro rfl; exact ⟨(Finset.mem_inter.mp hwIn).1, Or.inr hwNp⟩
          have hANp_eq : A.filter (G.Adj v) = A ∩ Np := by
            ext x; simp only [Finset.mem_filter, Finset.mem_inter, Np]
            exact ⟨fun ⟨hxA, hadj⟩ => ⟨hxA, Finset.mem_powerset.mp hAP hxA, hadj⟩,
                   fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩⟩
          have hUb0 : ((uBad G S U A).filter (G.Adj v)).card = 0 := by rw [hANp_eq, h1] at hle1; omega
          have hu0_not_ub : u0 ∉ uBad G S U A := by
            intro hmem
            have : u0 ∈ (uBad G S U A).filter (G.Adj v) := Finset.mem_filter.mpr ⟨hmem, hu0Adj⟩
            rw [Finset.card_eq_zero.mp hUb0] at this; exact Finset.notMem_empty u0 this
          have h2u0 : 2 ≤ (A.filter (G.Adj u0)).card := by
            have := mt (fun h => Finset.mem_filter.mpr ⟨hu0U, h⟩) hu0_not_ub; omega
          have hcond : if w ∈ T then 1 ≤ (A ∩ Z).card else 2 ≤ (A ∩ Z).card := by
            by_cases hwT : w ∈ T
            · simp only [hwT, ↓reduceIte]
              have hsub : A.filter (G.Adj u0) ⊆ insert w (A ∩ Z) := by
                intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
                by_cases hxw : x = w
                · subst hxw; exact Finset.mem_insert_self x _
                · refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                    ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩)
                  intro hxB; have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                  rw [hABw, Finset.mem_singleton] at this; exact hxw this
              have := Finset.card_le_card hsub
              have := Finset.card_insert_le w (A ∩ Z); omega
            · simp only [hwT, ↓reduceIte]
              have hsub : A.filter (G.Adj u0) ⊆ A ∩ Z := by
                intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxA, hadj⟩
                refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset G _ _).mpr hadj, ?_⟩⟩
                intro hxB; have : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                rw [hABw, Finset.mem_singleton] at this; subst this
                exact hwT (Finset.mem_inter.mpr ⟨hwNp, (SimpleGraph.mem_neighborFinset G _ _).mpr hadj⟩)
              exact le_trans h2u0 (Finset.card_le_card hsub)
          have hsingle : bernW P A p ≤
              if A ∩ B = {w} ∧ (if w ∈ T then 1 ≤ (A ∩ Z).card else 2 ≤ (A ∩ Z).card)
              then bernW P A p else 0 := by
            rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hABw, hcond⟩ h)]
          exact le_trans hsingle (Finset.single_le_sum
            (f := fun w => if A ∩ B = {w} ∧ (if w ∈ T then 1 ≤ (A ∩ Z).card else 2 ≤ (A ∩ Z).card)
              then bernW P A p else 0)
            (fun w _ => by split_ifs <;> first | exact bernW_nonneg P A p hp0 hp1 | exact le_refl 0) hwNp)
        calc ∑ A ∈ F1, bernW P A p
            ≤ _ := hstep1
          _ = ∑ w ∈ Np, ∑ A ∈ F1,
                if A ∩ B = {w} ∧ (if w ∈ T then 1 ≤ (A ∩ Z).card else 2 ≤ (A ∩ Z).card)
                then bernW P A p else 0 := Finset.sum_comm
          _ ≤ _ := by
              refine Finset.sum_le_sum (fun w _ => ?_)
              rw [← Finset.sum_filter]
              by_cases hwT : w ∈ T
              · simp only [hwT, ↓reduceIte]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
                  (fun A _ _ => bernW_nonneg P A p hp0 hp1)
                rcases Finset.mem_filter.mp hA with ⟨hAF1, hcond⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hAF1).1).1, hcond⟩
              · simp only [hwT, ↓reduceIte]
                refine Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_)
                  (fun A _ _ => bernW_nonneg P A p hp0 hp1)
                rcases Finset.mem_filter.mp hA with ⟨hAF1, hcond⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hAF1).1).1, hcond⟩
      have hbw : ∀ w ∈ Np, bernW B {w} p = (1 - p) * p * (1 - p) ^ (Np.card - 1) := by
        intro w _
        unfold bernW
        have hBc : B.card = Np.card + 1 := Finset.card_insert_of_notMem hvNp
        have hsub : B.card - 1 = (Np.card - 1) + 1 := by omega
        simp only [Finset.card_singleton, hsub, pow_succ']
        ring
      have hterm_w : ∀ w ∈ Np,
          (if w ∈ T then
            ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 1 ≤ (A ∩ Z).card), bernW P A p
          else
            ∑ A ∈ P.powerset.filter (fun A => A ∩ B = {w} ∧ 2 ≤ (A ∩ Z).card), bernW P A p) ≤
          (1 - p) * p * (1 - p) ^ (Np.card - 1) *
            (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) := by
        intro w hwNp
        have hwB : ({w} : Finset V) ⊆ B := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hwNp)
        by_cases hwT : w ∈ T
        · simp only [hwT, ↓reduceIte]
          rw [bern_restrict_ge1 P B {w} Z hBP hZP hdisj hwB p, hbw w hwNp]
          exact mul_le_mul_of_nonneg_left (pGe1P_mono p hp0 hp1 hZle) (by positivity)
        · simp only [hwT, ↓reduceIte]
          rw [bern_restrict_ge2 P B {w} Z hBP hZP hdisj hwB p, hbw w hwNp]
          exact mul_le_mul_of_nonneg_left (pGe2P_mono p hp0 hp1 (by omega)) (by positivity)
      have hsum_w : ∑ w ∈ Np,
          (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) ≤
          (Np.card : ℚ) * pGe2P p (D - 1) + M := by
        have hTsub : T ⊆ Np := Finset.inter_subset_left
        have hsplit_Np : ∑ w ∈ Np, (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) =
            (T.card : ℚ) * pGe1P p (D - 1 - T.card) +
              ((Np \ T).card : ℚ) * pGe2P p (D - 1) := by
          have hU : Np = T ∪ (Np \ T) := (Finset.union_sdiff_of_subset hTsub).symm
          conv_lhs => rw [hU]
          rw [Finset.sum_union Finset.disjoint_sdiff]
          congr 1
          · have : ∑ w ∈ T, (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) =
                ∑ _w ∈ T, pGe1P p (D - 1 - T.card) :=
              Finset.sum_congr rfl (fun w hw => by simp [hw])
            rw [this, Finset.sum_const, nsmul_eq_mul]
          · have : ∑ w ∈ Np \ T, (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) =
                ∑ _w ∈ Np \ T, pGe2P p (D - 1) :=
              Finset.sum_congr rfl (fun w hw => by simp [(Finset.mem_sdiff.mp hw).2])
            rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [hsplit_Np]
        have hcard_sdiff : ((Np \ T).card : ℚ) = (Np.card : ℚ) - (T.card : ℚ) := by
          have := Finset.card_sdiff_add_card_eq_card hTsub
          have hcast : ((Np \ T).card : ℚ) + (T.card : ℚ) = (Np.card : ℚ) := by exact_mod_cast this
          linarith
        rw [hcard_sdiff]
        have htriT := htri T.card hTle
        linarith
      calc ∑ A ∈ F1, bernW P A p
          ≤ _ := hF1_le_w
        _ ≤ ∑ w ∈ Np, (1 - p) * p * (1 - p) ^ (Np.card - 1) *
              (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) :=
            Finset.sum_le_sum hterm_w
        _ = (1 - p) * p * (1 - p) ^ (Np.card - 1) *
              ∑ w ∈ Np, (if w ∈ T then pGe1P p (D - 1 - T.card) else pGe2P p (D - 1)) := by
            rw [← Finset.mul_sum]
        _ ≤ (1 - p) * p * (1 - p) ^ (Np.card - 1) * ((Np.card : ℚ) * pGe2P p (D - 1) + M) :=
            mul_le_mul_of_nonneg_left hsum_w (by positivity)
  unfold ubS0P
  rw [← hr_eq]
  linarith

end ParamProb

section UniversalParamBound

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Parametric Hub+MIS+Bernoulli(p, D, K=5) universal bound with optional single-degree slack `s ≥ 0` at `d = D`. -/
theorem hub_mis_param_universal_bound_slack (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : ℕ) (hD3 : 3 ≤ D) (M s : ℚ) (hs : 0 ≤ s)
    (htri : ∀ t : ℕ, t ≤ D - 1 → (t : ℚ) * (pGe1P p (D - 1 - t) - pGe2P p (D - 1)) ≤ M)
    (hhc : ∀ d : ℕ, 3 ≤ d → d ≤ D → (1 - p) / 5 ≤ gOutP p d - p)
    (hubS0_lo : ∀ d e : ℕ, 3 ≤ d → d ≤ D → 1 ≤ e → e ≤ 4 → e ≤ d →
      ubS0P p D M d e ≤ gOutP p d - p + (if d = D then s else 0))
    (hubS1_lo : ∀ d e : ℕ, 3 ≤ d → d ≤ D → e ≤ 4 → 1 + e ≤ d →
      ubS1P p D d e + (1 - p) / 5 ≤ gOutP p d - p + (if d = D then s else 0))
    (hubS0_hi : ∀ d e : ℕ, D + 1 ≤ d → 1 ≤ e → e ≤ 4 →
      ubS0P p D M d e ≤ (1 - p) * gOutP p d)
    (hubS1_hi : ∀ d e : ℕ, D + 1 ≤ d → e ≤ 4 →
      ubS1P p D d e ≤ (1 - p) * gOutP p d) :
    (gamma2 G : ℚ) ≤ p * (Fintype.card V : ℚ) + (1 - p) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * ((∑ d ∈ Finset.Icc 3 D, (gOutP p d - p)) + s + tailTP p (D + 1)) := by
  let hS : ℕ → ℚ := fun d => hValP p D d + if d = D then s else 0
  have hhS_ge : ∀ d : ℕ, hValP p D d ≤ hS d := fun d => by
    dsimp only [hS]; split_ifs <;> linarith
  have hp0' : 0 ≤ p := le_of_lt hp0
  have hp1' : p ≤ 1 := le_of_lt hp1
  have hq0 : 0 ≤ 1 - p := by linarith
  have hhVal_nn : ∀ d : ℕ, 3 ≤ d → 0 ≤ hS d := by
    intro d hd3
    have h0 : 0 ≤ hValP p D d := by
      unfold hValP
      by_cases hdD : d ≤ D
      · simp only [hdD, ↓reduceIte]
        have := hhc d hd3 hdD; linarith
      · simp only [hdD, ↓reduceIte]
        have := gOutP_nonneg p hp0' hp1' d; positivity
    exact le_trans h0 (hhS_ge d)
  set n := Fintype.card V
  set m := maxDegMult G
  set L := lowDegSetP G
  set U0 := cleanLowPoolD G D
  obtain ⟨S, hdisjSL, h5S, hSmax⟩ := exists_greedy_hubs_avoiding_D G D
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
  have he_le4 : ∀ v ∈ P, (U.filter (G.Adj v)).card ≤ 4 := by
    intro v hvP
    have hvNotSf : v ∉ Sfull := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hvP).1).2
    have hvNotL : v ∉ L := fun h => hvNotSf (Finset.mem_union_left S h)
    have hvNotS : v ∉ S := fun h => hvNotSf (Finset.mem_union_right L h)
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hUsub)) (hSmax v hvNotL hvNotS)
  -- Probabilistic average over `A ∈ P.powerset`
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
          refine Finset.sum_congr rfl (fun v _ => ?_)
          rw [← Finset.sum_filter]
  -- Discharging `chg : V → ℚ` transferring `(1 - p)/5` from `R \ S` to `S`
  let chg : V → ℚ := fun v =>
    if v ∈ S then (if v ∈ U0 then -(4 * (1 - p) / 5) else -(1 - p))
    else if v ∈ R then (1 - p) / 5 else 0
  have hchg_nonneg : 0 ≤ ∑ v : V, chg v := by
    have hR_split : (R ∩ S).card + (R \ S).card = R.card := by
      have := Finset.card_sdiff_add_card_inter R S; omega
    have hR_inter_S : R ∩ S = S ∩ U0 := by
      ext x; simp only [Finset.mem_inter, R, coveredByCleanD, Finset.mem_filter]
      exact ⟨fun ⟨⟨hxU0, _⟩, hxS⟩ => ⟨hxS, hxU0⟩, fun ⟨hxS, hxU0⟩ => ⟨⟨hxU0, Or.inl hxS⟩, hxS⟩⟩
    have hS_split : (S ∩ U0).card + (S \ U0).card = S.card := by
      have := Finset.card_sdiff_add_card_inter S U0; omega
    have hcharge_ineq : 5 * (S \ U0).card + 4 * (S ∩ U0).card ≤ (R \ S).card := by
      rw [hR_inter_S] at hR_split; omega
    have hsum_chg : ∑ v : V, chg v =
        ((R \ S).card : ℚ) * ((1 - p) / 5) -
        ((S \ U0).card : ℚ) * (1 - p) -
        ((S ∩ U0).card : ℚ) * (4 * (1 - p) / 5) := by
      have h1 : ∑ v : V, chg v =
          (∑ v ∈ S ∩ U0, -(4 * (1 - p) / 5)) + (∑ v ∈ S \ U0, -(1 - p)) +
          (∑ v ∈ R \ S, (1 - p) / 5) := by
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
    have hcast : (5 : ℚ) * ((S \ U0).card : ℚ) + (4 : ℚ) * ((S ∩ U0).card : ℚ) ≤
        ((R \ S).card : ℚ) := by exact_mod_cast hcharge_ineq
    nlinarith
  -- Pointwise bound
  let rhs : V → ℚ := fun v =>
    if G.degree v ≤ 2 then 1 else p + hS (G.degree v)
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
        · have hdvD : G.degree v ≤ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hvU0).1).2.2
          simp only [chg, hvS, hvU0, ↓reduceIte, hS, hValP, hdvD]
          have := hhc (G.degree v) hdv3 hdvD; split_ifs <;> linarith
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
          rw [hprobU]; simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hS, hValP, hdvD]
          split_ifs <;> linarith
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
              intro _ hvPb; have := (Finset.mem_filter.mp hvPb).2; change sv + _ + _ ≤ 1 at this; omega
            rw [hemp]; simp only [Finset.sum_empty, add_zero]
            by_cases hvR : v ∈ R
            · have hdvD : G.degree v ≤ D :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hvR).1).1).2.2
              simp only [chg, hvS, hvR, ↓reduceIte, hS, hValP, hdvD]
              have := hhc (G.degree v) hdv3 hdvD; split_ifs <;> linarith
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
              by_cases hdvD : G.degree v ≤ D
              · have hchg_le : chg v ≤ (1 - p) / 5 := by
                  simp only [chg, hvS, ↓reduceIte]; split_ifs <;> linarith
                simp only [hS, hValP, hdvD, ↓reduceIte]
                have hlo := hubS1_lo (G.degree v) ev hdv3 hdvD hev4 (by omega)
                linarith
              · have hvNotR : v ∉ R := fun h => hdvD
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).2.2
                have hneD : G.degree v ≠ D := by omega
                simp only [chg, hvS, hvNotR, ↓reduceIte, add_zero, hS, hValP, hdvD, hneD]
                have hhi := hubS1_hi (G.degree v) ev (by omega) hev4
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
              · have hdvD1 : D + 1 ≤ G.degree v := by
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
                have hnotD : ¬ G.degree v ≤ D := by omega
                have hneD : G.degree v ≠ D := by omega
                simp only [hS, hValP, hnotD, hneD, ↓reduceIte, add_zero]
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
                by_cases hdvD : G.degree v ≤ D
                · simp only [hS, hValP, hdvD, ↓reduceIte]
                  have hlo := hubS0_lo (G.degree v) ev hdv3 hdvD hev1 hev4 (by omega)
                  linarith
                · have hneD : G.degree v ≠ D := by omega
                  simp only [hS, hValP, hdvD, hneD, ↓reduceIte, add_zero]
                  have hhi := hubS0_hi (G.degree v) ev (by omega) hev1 hev4
                  linarith
  -- Sum over all `v : V`
  have hsum_all : (gamma2 G : ℚ) ≤
      p * (n : ℚ) + (1 - p) * (L.card : ℚ) + ∑ v ∈ Finset.univ \ L, hS (G.degree v) := by
    have hsplit : ∑ v : V, rhs v =
        (∑ v ∈ L, (1 : ℚ)) + ∑ v ∈ Finset.univ \ L, (p + hS (G.degree v)) := by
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
            ∑ v ∈ Finset.univ \ L, hS (G.degree v)) := by
          rw [hsplit, Finset.sum_const, nsmul_eq_mul, mul_one,
              Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = p * (n : ℚ) + (1 - p) * (L.card : ℚ) +
            ∑ v ∈ Finset.univ \ L, hS (G.degree v) := by rw [hcard_rat]; ring
  -- Group `∑ v ∈ univ \ L, hS (deg v)` by degree fibers
  have hfiber : ∑ v ∈ Finset.univ \ L, hS (G.degree v) ≤
      (m : ℚ) * ((∑ d ∈ Finset.Icc 3 D, (gOutP p d - p)) + s + tailTP p (D + 1)) := by
    set N := max (D + 1) n
    have hmaps : ∀ v ∈ Finset.univ \ L, G.degree v ∈ Finset.Ico 3 N := by
      intro v hv
      have hdv3 : 3 ≤ G.degree v := by
        by_contra hlt; push Not at hlt
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
      have hdvlt : G.degree v < n := G.degree_lt_card_verts v
      exact Finset.mem_Ico.mpr ⟨hdv3, lt_of_lt_of_le hdvlt (le_max_right _ _)⟩
    have hgroup : ∑ v ∈ Finset.univ \ L, hS (G.degree v) =
        ∑ d ∈ Finset.Ico 3 N, ((Finset.univ \ L).filter (fun v => G.degree v = d)).card * hS d := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl (fun d _ => ?_)
      have hcongr : ∑ v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), hS (G.degree v) =
          ∑ _v ∈ (Finset.univ \ L).filter (fun v => G.degree v = d), hS d :=
        Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2])
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hgroup]
    have hle_m : ∑ d ∈ Finset.Ico 3 N,
        (((Finset.univ \ L).filter (fun v => G.degree v = d)).card : ℚ) * hS d ≤
        (m : ℚ) * ∑ d ∈ Finset.Ico 3 N, hS d := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun d hd => ?_)
      have hd3 : 3 ≤ d := (Finset.mem_Ico.mp hd).1
      have hcard_le : ((Finset.univ \ L).filter (fun v => G.degree v = d)).card ≤ m :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)))
          (card_filter_deg_eq_le G d)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hhVal_nn d hd3)
    have hsplit_Ico : Finset.Ico 3 N = Finset.Icc 3 D ∪ Finset.Ico (D + 1) N := by
      ext d; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
      have hDN : D + 1 ≤ N := le_max_left _ _
      omega
    have hdisj_Ico : Disjoint (Finset.Icc 3 D) (Finset.Ico (D + 1) N) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ico.mp h2).1; omega
    have hlo_eq : ∑ d ∈ Finset.Icc 3 D, hS d = (∑ d ∈ Finset.Icc 3 D, (gOutP p d - p)) + s := by
      have h1 : ∑ d ∈ Finset.Icc 3 D, hS d =
          (∑ d ∈ Finset.Icc 3 D, hValP p D d) + ∑ d ∈ Finset.Icc 3 D, (if d = D then s else 0) :=
        Finset.sum_add_distrib
      have h2 : ∑ d ∈ Finset.Icc 3 D, hValP p D d = ∑ d ∈ Finset.Icc 3 D, (gOutP p d - p) :=
        Finset.sum_congr rfl (fun d hd => by simp [hValP, (Finset.mem_Icc.mp hd).2])
      have h3 : ∑ d ∈ Finset.Icc 3 D, (if d = D then s else 0) = s := by
        rw [Finset.sum_ite_eq' (Finset.Icc 3 D) D (fun _ => s)]
        have hDmem : D ∈ Finset.Icc 3 D := Finset.mem_Icc.mpr ⟨hD3, le_refl D⟩
        simp [hDmem]
      rw [h1, h2, h3]
    have hhi_eq : ∑ d ∈ Finset.Ico (D + 1) N, hS d = ∑ d ∈ Finset.Ico (D + 1) N, hValP p D d := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      have hne : d ≠ D := by have := (Finset.mem_Ico.mp hd).1; omega
      simp [hS, hne]
    have hsum_Ico_le : ∑ d ∈ Finset.Ico 3 N, hS d ≤
        (∑ d ∈ Finset.Icc 3 D, (gOutP p d - p)) + s + tailTP p (D + 1) := by
      rw [hsplit_Ico, Finset.sum_union hdisj_Ico, hlo_eq, hhi_eq]
      have := sum_hValP_Ico_le p hp0 hp1 D N (by omega) (le_max_left _ _)
      linarith
    exact le_trans hle_m (mul_le_mul_of_nonneg_left hsum_Ico_le (Nat.cast_nonneg m))
  have hLcard : L.card = lowDegCount G := rfl
  rw [hLcard] at hsum_all
  linarith

/-- Parametric Hub+MIS+Bernoulli(p, D, K=5) universal bound on `gamma2 G` for ANY finite simple graph `G`. -/
theorem hub_mis_param_universal_bound (p : ℚ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : ℕ) (hD3 : 3 ≤ D) (M : ℚ)
    (htri : ∀ t : ℕ, t ≤ D - 1 → (t : ℚ) * (pGe1P p (D - 1 - t) - pGe2P p (D - 1)) ≤ M)
    (hhc : ∀ d : ℕ, 3 ≤ d → d ≤ D → (1 - p) / 5 ≤ gOutP p d - p)
    (hubS0_lo : ∀ d e : ℕ, 3 ≤ d → d ≤ D → 1 ≤ e → e ≤ 4 → e ≤ d →
      ubS0P p D M d e ≤ gOutP p d - p)
    (hubS1_lo : ∀ d e : ℕ, 3 ≤ d → d ≤ D → e ≤ 4 → 1 + e ≤ d →
      ubS1P p D d e + (1 - p) / 5 ≤ gOutP p d - p)
    (hubS0_hi : ∀ d e : ℕ, D + 1 ≤ d → 1 ≤ e → e ≤ 4 →
      ubS0P p D M d e ≤ (1 - p) * gOutP p d)
    (hubS1_hi : ∀ d e : ℕ, D + 1 ≤ d → e ≤ 4 →
      ubS1P p D d e ≤ (1 - p) * gOutP p d) :
    (gamma2 G : ℚ) ≤ p * (Fintype.card V : ℚ) + (1 - p) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * ((∑ d ∈ Finset.Icc 3 D, (gOutP p d - p)) + tailTP p (D + 1)) := by
  have h := hub_mis_param_universal_bound_slack G p hp0 hp1 D hD3 M 0 (le_refl 0) htri hhc
    (fun d e hd3 hdD he1 he4 hed => by simpa using hubS0_lo d e hd3 hdD he1 he4 hed)
    (fun d e hd3 hdD he4 hed => by simpa using hubS1_lo d e hd3 hdD he4 hed)
    hubS0_hi hubS1_hi
  simpa using h

end UniversalParamBound

section ConcreteClosures

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Config 1: `(p = 1/5, D = 7, M = 1/2)`. Constant `≤ 536892 / 100000`. -/
theorem hub_mis_p20_D7_bound :
    (gamma2 G : ℚ) ≤ (1 / 5 : ℚ) * (Fintype.card V : ℚ) + (4 / 5 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (536892 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (1 / 5) (by norm_num) (by norm_num) 7 (by omega) (1 / 2)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd7 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd7 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd7 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd8 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (1 / 5 : ℚ)) ^ d = (4 / 5 : ℚ) * (4 / 5 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (1 / 5 : ℚ)) ^ (d - e) = (4 / 5 : ℚ) * (4 / 5 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (1 / 5 : ℚ)) = 4 / 5 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (4 / 5 : ℚ) ^ (d - 1) = (4 / 5 : ℚ) ^ e * (4 / 5 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (1 / 5 : ℚ)) = 4 / 5 by norm_num, hpow_rel, hsub_cast]
      have hlin : (4 / 5 : ℚ) * (4 / 5 : ℚ) * c1CoefP (1 / 5) 7 e +
          (4 / 5 : ℚ) * (1 / 5 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (1 / 5) 6 + 1 / 2) ≤
          (4 / 5 : ℚ) * ((4 / 5 : ℚ) * (4 / 5 : ℚ) ^ e + (d : ℚ) * (1 / 5 : ℚ) * (4 / 5 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd8 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (1 / 5 : ℚ)) ^ d = (4 / 5 : ℚ) * (4 / 5 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (1 / 5 : ℚ)) = 4 / 5 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (4 / 5 : ℚ) ^ (d - 1) = (4 / 5 : ℚ) ^ e * (4 / 5 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        have he1 : 1 ≤ e := by omega
        have hlin : (4 / 5 : ℚ) * pGe2P (1 / 5) 6 ≤
            (4 / 5 : ℚ) * ((4 / 5 : ℚ) * (4 / 5 : ℚ) ^ e + (d : ℚ) * (1 / 5 : ℚ) * (4 / 5 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 7, (gOutP (1 / 5) d - 1 / 5)) + tailTP (1 / 5) 8 ≤
      (536892 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 7 = {3, 4, 5, 6, 7} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Config 2: `(p = 19/100, D = 7, M = 1/2)`. Constant `≤ 589409 / 100000`. -/
theorem hub_mis_p19_D7_bound :
    (gamma2 G : ℚ) ≤ (19 / 100 : ℚ) * (Fintype.card V : ℚ) + (81 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (589409 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (19 / 100) (by norm_num) (by norm_num) 7 (by omega) (1 / 2)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd7 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd7 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd7 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd8 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (19 / 100 : ℚ)) ^ d = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (19 / 100 : ℚ)) ^ (d - e) = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (81 / 100 : ℚ) ^ (d - 1) = (81 / 100 : ℚ) ^ e * (81 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num, hpow_rel, hsub_cast]
      have hlin : (81 / 100 : ℚ) * (81 / 100 : ℚ) * c1CoefP (19 / 100) 7 e +
          (81 / 100 : ℚ) * (19 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (19 / 100) 6 + 1 / 2) ≤
          (81 / 100 : ℚ) * ((81 / 100 : ℚ) * (81 / 100 : ℚ) ^ e + (d : ℚ) * (19 / 100 : ℚ) * (81 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd8 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (19 / 100 : ℚ)) ^ d = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (81 / 100 : ℚ) ^ (d - 1) = (81 / 100 : ℚ) ^ e * (81 / 100 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        have he1 : 1 ≤ e := by omega
        have hlin : (81 / 100 : ℚ) * pGe2P (19 / 100) 6 ≤
            (81 / 100 : ℚ) * ((81 / 100 : ℚ) * (81 / 100 : ℚ) ^ e + (d : ℚ) * (19 / 100 : ℚ) * (81 / 100 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 7, (gOutP (19 / 100) d - 19 / 100)) + tailTP (19 / 100) 8 ≤
      (589409 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 7 = {3, 4, 5, 6, 7} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Config 3: `(p = 9/50, D = 8, M = 11/20)`. Constant `≤ 639713 / 100000`. -/
theorem hub_mis_p18_D8_bound :
    (gamma2 G : ℚ) ≤ (9 / 50 : ℚ) * (Fintype.card V : ℚ) + (41 / 50 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (639713 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (9 / 50) (by norm_num) (by norm_num) 8 (by omega) (11 / 20)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd8 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd8 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd8 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd9 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (9 / 50 : ℚ)) ^ d = (41 / 50 : ℚ) * (41 / 50 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (9 / 50 : ℚ)) ^ (d - e) = (41 / 50 : ℚ) * (41 / 50 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (9 / 50 : ℚ)) = 41 / 50 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (41 / 50 : ℚ) ^ (d - 1) = (41 / 50 : ℚ) ^ e * (41 / 50 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (41 / 50 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (9 / 50 : ℚ)) = 41 / 50 by norm_num, hpow_rel, hsub_cast]
      have hlin : (41 / 50 : ℚ) * (41 / 50 : ℚ) * c1CoefP (9 / 50) 8 e +
          (41 / 50 : ℚ) * (9 / 50 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (9 / 50) 7 + 11 / 20) ≤
          (41 / 50 : ℚ) * ((41 / 50 : ℚ) * (41 / 50 : ℚ) ^ e + (d : ℚ) * (9 / 50 : ℚ) * (41 / 50 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd9 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (9 / 50 : ℚ)) ^ d = (41 / 50 : ℚ) * (41 / 50 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (9 / 50 : ℚ)) = 41 / 50 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (41 / 50 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (41 / 50 : ℚ) ^ (d - 1) = (41 / 50 : ℚ) ^ e * (41 / 50 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (41 / 50 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
        have he1 : 1 ≤ e := by omega
        have hlin : (41 / 50 : ℚ) * pGe2P (9 / 50) 7 ≤
            (41 / 50 : ℚ) * ((41 / 50 : ℚ) * (41 / 50 : ℚ) ^ e + (d : ℚ) * (9 / 50 : ℚ) * (41 / 50 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 8, (gOutP (9 / 50) d - 9 / 50)) + tailTP (9 / 50) 9 ≤
      (639713 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 8 = {3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- New infinite families closed by `QuartileHubMisParamClosed` (without `4 ∣ n`). -/
def inHubMisParamInf (q m a : ℕ) : Prop :=
  (14 ≤ q ∧ 52 ≤ m ∧ 1 ≤ a) ∨
  (15 ≤ q ∧ 7 ≤ m ∧ 1 ≤ a) ∨
  (16 ≤ q ∧ 3 ≤ m ∧ 1 ≤ a) ∨
  (17 ≤ q ∧ 2 ≤ m ∧ 1 ≤ a)

theorem hub_mis_param_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inHubMisParamInf q m a) :
    gamma2 G < m * (q + a) := by
  have hnQ : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q : ℚ) - 2) + (a : ℚ)) := by
    have hq2 : 2 ≤ q := by
      unfold inHubMisParamInf at hinf; rcases hinf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsub : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub hq2
    have hcast : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
      exact_mod_cast hn
    rwa [hsub] at hcast
  suffices hlt : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) by exact_mod_cast hlt
  unfold inHubMisParamInf at hinf
  rcases hinf with ⟨hq, hm52, ha1⟩ | ⟨hq, hm7, ha1⟩ | ⟨hq, hm3, ha1⟩ | ⟨hq, hm2, ha1⟩
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hqQ : (14 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hmQ : (52 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm52
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    nlinarith
  · have h := hub_mis_p19_D7_bound G; rw [hm, ha] at h
    have hqQ : (15 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hmQ : (7 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm7
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    nlinarith
  · have h := hub_mis_p18_D8_bound G; rw [hm, ha] at h
    have hqQ : (16 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    nlinarith
  · have h := hub_mis_p18_D8_bound G; rw [hm, ha] at h
    have hqQ : (17 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    nlinarith

end ConcreteClosures

end WrittenOnTheWall.QuartileTwoDomination.HubMisParam
