module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.PoolExclude

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.PoolDom

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom
open WrittenOnTheWall.QuartileTwoDomination.PoolExclude

set_option maxRecDepth 4096

/-- Upper bound on `|{A ∈ P.powersetCard k : v ∉ A, A ∩ T = ∅, |A ∩ S| ≥ 2}|`
    where `|T| = tv` and `|S| ≤ su`. -/
def bad0UGood (nP k tv su : ℕ) : ℕ :=
  Nat.choose (nP - 1 - tv) k - gOut (nP - 1 - tv) k su

/-- Upper bound on `|{A ∈ P.powersetCard k : v ∉ A, |A ∩ T| = 1, |A ∩ S| ≥ 2}|`
    where `|T| = tv` and `|S| ≤ su`. -/
def bad1UGood (nP k tv su : ℕ) : ℕ :=
  (Finset.range (min su tv + 1)).sup fun c =>
    c * (Nat.choose (nP - 1 - tv) (k - 1) - Nat.choose (nP - 1 - tv - (su - c)) (k - 1)) +
    (tv - c) * (Nat.choose (nP - 1 - tv) (k - 1) - gOut (nP - 1 - tv) (k - 1) (su - c))

lemma gOut_succ_le {q k r : ℕ} (hk : 2 ≤ k) : gOut q k (r + 1) ≤ gOut q k r := by
  unfold gOut
  by_cases hlt : r < q
  · have hsub : q - r = (q - (r + 1)) + 1 := by omega
    rw [hsub]
    have h1 : Nat.choose ((q - (r + 1)) + 1) k =
        Nat.choose (q - (r + 1)) k + Nat.choose (q - (r + 1)) (k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        change Nat.choose ((q - (r + 1)) + 1) (k' + 1) =
          Nat.choose (q - (r + 1)) (k' + 1) + Nat.choose (q - (r + 1)) k'
        rw [Nat.choose_succ_succ]; exact Nat.add_comm _ _
    have h2 : Nat.choose (q - (r + 1)) (k - 1) ≤ Nat.choose ((q - (r + 1)) + 1) (k - 1) :=
      Nat.choose_le_choose (k - 1) (Nat.le_succ _)
    rw [h1]
    have h3 : r * Nat.choose (q - (r + 1)) (k - 1) ≤ r * Nat.choose ((q - (r + 1)) + 1) (k - 1) :=
      Nat.mul_le_mul_left r h2
    nlinarith
  · have h0 : q - (r + 1) = 0 := by omega
    rw [h0]
    have hc1 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : Nat.choose 0 (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hc1, hc2]; simp

lemma gOut_anti {q k r₁ r₂ : ℕ} (hk : 2 ≤ k) (hle : r₁ ≤ r₂) : gOut q k r₂ ≤ gOut q k r₁ := by
  induction hle with
  | refl => exact le_refl _
  | step _ ih => exact le_trans (gOut_succ_le hk) ih

/-- Exact lower bound on subsets of `Q` of size `k` hitting `R ⊆ Q` in at most 1 element. -/
lemma gOut_le_card_inter_le_one {V : Type} [DecidableEq V]
    (Q R : Finset V) (k : ℕ) (hk : 1 ≤ k) (hRQ : R ⊆ Q) :
    gOut Q.card k R.card ≤ ((Q.powersetCard k).filter (fun A => (A ∩ R).card ≤ 1)).card := by
  set M : Finset V := Q \ R
  have hM_card : M.card = Q.card - R.card := by
    have h := Finset.card_sdiff_add_card_eq_card hRQ
    change M.card + R.card = Q.card at h; omega
  set S0 : Finset (Finset V) := M.powersetCard k
  set S1 : Finset (Finset V) :=
    R.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))
  have hS0_sub : S0 ⊆ (Q.powersetCard k).filter (fun A => (A ∩ R).card ≤ 1) := by
    intro A hA
    have hAM : A ⊆ M := (Finset.mem_powersetCard.mp hA).1
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.trans hAM Finset.sdiff_subset, hAc⟩, ?_⟩
    have hempty : A ∩ R = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxA hxR; exact (Finset.mem_sdiff.mp (hAM hxA)).2 hxR
    rw [hempty]; simp
  have hS1_sub : S1 ⊆ (Q.powersetCard k).filter (fun A => (A ∩ R).card ≤ 1) := by
    intro A hA
    rcases Finset.mem_biUnion.mp hA with ⟨y, hyR, hyA⟩
    rcases Finset.mem_image.mp hyA with ⟨B, hBM, rfl⟩
    have hBsub : B ⊆ M := (Finset.mem_powersetCard.mp hBM).1
    have hBc : B.card = k - 1 := (Finset.mem_powersetCard.mp hBM).2
    have hyB : y ∉ B := fun hy => (Finset.mem_sdiff.mp (hBsub hy)).2 hyR
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hRQ hyR
      · exact (Finset.mem_sdiff.mp (hBsub hxB)).1
    · rw [Finset.card_insert_of_notMem hyB, hBc]; omega
    · have hinter : insert y B ∩ R = {y} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hxB, hxR⟩
          · rfl
          · exact False.elim ((Finset.mem_sdiff.mp (hBsub hxB)).2 hxR)
        · rintro rfl; exact ⟨Or.inl rfl, hyR⟩
      rw [hinter]; simp
  have hdisj01 : Disjoint S0 S1 := by
    refine Finset.disjoint_left.mpr fun A hA0 hA1 => ?_
    have hAM : A ⊆ M := (Finset.mem_powersetCard.mp hA0).1
    rcases Finset.mem_biUnion.mp hA1 with ⟨y, hyR, hyA⟩
    rcases Finset.mem_image.mp hyA with ⟨B, _, rfl⟩
    exact (Finset.mem_sdiff.mp (hAM (Finset.mem_insert_self y B))).2 hyR
  have hS1_card : S1.card = R.card * Nat.choose M.card (k - 1) := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => Nat.choose M.card (k - 1))]
      · rw [Finset.sum_const, smul_eq_mul]
      · intro y hyR
        rw [Finset.card_image_of_injOn, Finset.card_powersetCard]
        intro B₁ hB₁ B₂ hB₂ heq
        have hy1 : y ∉ B₁ := fun h => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₁).1 h)).2 hyR
        have hy2 : y ∉ B₂ := fun h => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₂).1 h)).2 hyR
        have h1 := congrArg (fun S => S.erase y) heq
        simpa [Finset.erase_insert hy1, Finset.erase_insert hy2] using h1
    · intro y₁ hy₁ y₂ hy₂ hne
      refine Finset.disjoint_left.mpr fun A hA₁ hA₂ => ?_
      rcases Finset.mem_image.mp hA₁ with ⟨B₁, hB₁, rfl⟩
      rcases Finset.mem_image.mp hA₂ with ⟨B₂, hB₂, heq⟩
      have hy1in : y₁ ∈ insert y₂ B₂ := heq ▸ Finset.mem_insert_self y₁ B₁
      rcases Finset.mem_insert.mp hy1in with h12 | hy1B2
      · exact hne h12
      · exact (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hB₂).1 hy1B2)).2 hy₁
  have hU_sub : S0 ∪ S1 ⊆ (Q.powersetCard k).filter (fun A => (A ∩ R).card ≤ 1) :=
    Finset.union_subset hS0_sub hS1_sub
  have hle := Finset.card_le_card hU_sub
  rw [Finset.card_union_of_disjoint hdisj01, Finset.card_powersetCard, hS1_card, hM_card] at hle
  exact hle

lemma card_powersetCard_inter_ge2 {V : Type} [DecidableEq V]
    (Q R : Finset V) (k : ℕ) (hk : 1 ≤ k) (hRQ : R ⊆ Q) :
    ((Q.powersetCard k).filter (fun A => 2 ≤ (A ∩ R).card)).card ≤
      Nat.choose Q.card k - gOut Q.card k R.card := by
  have hsplit : ((Q.powersetCard k).filter (fun A => 2 ≤ (A ∩ R).card)).card +
      ((Q.powersetCard k).filter (fun A => ¬ 2 ≤ (A ∩ R).card)).card =
      (Q.powersetCard k).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [Finset.card_powersetCard] at hsplit
  have hneg : ((Q.powersetCard k).filter (fun A => ¬ 2 ≤ (A ∩ R).card)).card =
      ((Q.powersetCard k).filter (fun A => (A ∩ R).card ≤ 1)).card := by
    congr 1; ext A; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
  rw [hneg] at hsplit
  have hlo := gOut_le_card_inter_le_one Q R k hk hRQ
  omega

lemma card_powersetCard_inter_ge1 {V : Type} [DecidableEq V]
    (Q R : Finset V) (k : ℕ) (hRQ : R ⊆ Q) :
    ((Q.powersetCard k).filter (fun A => 1 ≤ (A ∩ R).card)).card ≤
      Nat.choose Q.card k - Nat.choose (Q.card - R.card) k := by
  have hsplit : ((Q.powersetCard k).filter (fun A => 1 ≤ (A ∩ R).card)).card +
      ((Q.powersetCard k).filter (fun A => ¬ 1 ≤ (A ∩ R).card)).card =
      (Q.powersetCard k).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext A; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [Finset.card_powersetCard] at hsplit
  have hsub : (Q \ R).powersetCard k ⊆
      (Q.powersetCard k).filter (fun A => ¬ 1 ≤ (A ∩ R).card) := by
    intro A hA
    have hAM := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Subset.trans hAM Finset.sdiff_subset, hAc⟩, ?_⟩
    have hempty : A ∩ R = ∅ := by
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxA hxR; exact (Finset.mem_sdiff.mp (hAM hxA)).2 hxR
    rw [hempty]; simp
  have hM_card : (Q \ R).card = Q.card - R.card := by
    have h := Finset.card_sdiff_add_card_eq_card hRQ; omega
  have hlo : Nat.choose (Q.card - R.card) k ≤
      ((Q.powersetCard k).filter (fun A => ¬ 1 ≤ (A ∩ R).card)).card := by
    simpa [Finset.card_powersetCard, hM_card] using Finset.card_le_card hsub
  omega

/-- Counting bound for `v ∉ A, A ∩ T = ∅, |A ∩ S| ≥ 2`. -/
lemma card_bad0_and_u_good {V : Type} [DecidableEq V]
    (P T S : Finset V) (v : V) (nP k tv su : ℕ)
    (hk : 2 ≤ k) (hP : P.card = nP) (hvP : v ∈ P)
    (hTP : T ⊆ P) (hvT : v ∉ T) (hT : T.card = tv)
    (hSP : S ⊆ P) (hvS : v ∉ S) (hS : S.card ≤ su) :
    ((P.powersetCard k).filter (fun A => v ∉ A ∧ (A ∩ T).card = 0 ∧ 2 ≤ (A ∩ S).card)).card ≤
      bad0UGood nP k tv su := by
  set Q : Finset V := P \ insert v T
  set R : Finset V := S \ T
  have hQ_card : Q.card = nP - 1 - tv := by
    have hsub : insert v T ⊆ P := Finset.insert_subset_iff.mpr ⟨hvP, hTP⟩
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hvT, hT, hP] at h
    change Q.card + (tv + 1) = nP at h; omega
  have hRQ : R ⊆ Q := by
    intro x hx
    have hxS := (Finset.mem_sdiff.mp hx).1
    have hxT := (Finset.mem_sdiff.mp hx).2
    refine Finset.mem_sdiff.mpr ⟨hSP hxS, ?_⟩
    intro hxin
    rcases Finset.mem_insert.mp hxin with rfl | hxT'
    · exact hvS hxS
    · exact hxT hxT'
  have hR_le : R.card ≤ su := le_trans (Finset.card_le_card Finset.sdiff_subset) hS
  have hsub : (P.powersetCard k).filter (fun A => v ∉ A ∧ (A ∩ T).card = 0 ∧ 2 ≤ (A ∩ S).card) ⊆
      (Q.powersetCard k).filter (fun A => 2 ≤ (A ∩ R).card) := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAP, hvA, hAT0, hAS2⟩
    have hAsubP := (Finset.mem_powersetCard.mp hAP).1
    have hAc := (Finset.mem_powersetCard.mp hAP).2
    have hAT_empty : A ∩ T = ∅ := Finset.card_eq_zero.mp hAT0
    have hAQ : A ⊆ Q := by
      intro x hxA
      refine Finset.mem_sdiff.mpr ⟨hAsubP hxA, ?_⟩
      intro hxin
      rcases Finset.mem_insert.mp hxin with rfl | hxT
      · exact hvA hxA
      · have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
        rw [hAT_empty] at this; exact Finset.notMem_empty x this
    have hAR : A ∩ S ⊆ A ∩ R := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
      refine Finset.mem_inter.mpr ⟨hxA, Finset.mem_sdiff.mpr ⟨hxS, fun hxT => ?_⟩⟩
      have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
      rw [hAT_empty] at this; exact Finset.notMem_empty x this
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hAQ, hAc⟩,
      le_trans hAS2 (Finset.card_le_card hAR)⟩
  have h1 := Finset.card_le_card hsub
  have h2 := card_powersetCard_inter_ge2 Q R k (by omega) hRQ
  rw [hQ_card] at h2
  have h3 : gOut (nP - 1 - tv) k su ≤ gOut (nP - 1 - tv) k R.card := gOut_anti hk hR_le
  unfold bad0UGood
  omega

/-- Counting bound for `v ∉ A, |A ∩ T| = 1, |A ∩ S| ≥ 2`. -/
lemma card_bad1_and_u_good {V : Type} [DecidableEq V]
    (P T S : Finset V) (v : V) (nP k tv su : ℕ)
    (hk : 3 ≤ k) (hP : P.card = nP) (hvP : v ∈ P)
    (hTP : T ⊆ P) (hvT : v ∉ T) (hT : T.card = tv)
    (hSP : S ⊆ P) (hvS : v ∉ S) (hS : S.card ≤ su) :
    ((P.powersetCard k).filter (fun A => v ∉ A ∧ (A ∩ T).card = 1 ∧ 2 ≤ (A ∩ S).card)).card ≤
      bad1UGood nP k tv su := by
  set Q : Finset V := P \ insert v T
  set R : Finset V := S \ T
  set C : Finset V := S ∩ T
  have hQ_card : Q.card = nP - 1 - tv := by
    have hsub : insert v T ⊆ P := Finset.insert_subset_iff.mpr ⟨hvP, hTP⟩
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_insert_of_notMem hvT, hT, hP] at h
    change Q.card + (tv + 1) = nP at h; omega
  have hRQ : R ⊆ Q := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨hSP (Finset.mem_sdiff.mp hx).1, fun hxin => ?_⟩
    rcases Finset.mem_insert.mp hxin with rfl | hxT
    · exact hvS (Finset.mem_sdiff.mp hx).1
    · exact (Finset.mem_sdiff.mp hx).2 hxT
  have hCR : C.card + R.card = S.card := by
    have h := Finset.card_sdiff_add_card_inter S T
    change R.card + C.card = S.card at h; omega
  have hC_le_S : C.card ≤ su := by omega
  have hC_le_T : C.card ≤ tv := by
    rw [← hT]; exact Finset.card_le_card Finset.inter_subset_right
  have hR_le : R.card ≤ su - C.card := by omega
  -- Decompose by unique w ∈ A ∩ T:
  set LHS := (P.powersetCard k).filter (fun A => v ∉ A ∧ (A ∩ T).card = 1 ∧ 2 ≤ (A ∩ S).card)
  set B1 := C.biUnion (fun w =>
    ((Q.powersetCard (k - 1)).filter (fun A' => 1 ≤ (A' ∩ R).card)).image (insert w))
  set B2 := (T \ S).biUnion (fun w =>
    ((Q.powersetCard (k - 1)).filter (fun A' => 2 ≤ (A' ∩ R).card)).image (insert w))
  have hsub : LHS ⊆ B1 ∪ B2 := by
    intro A hA
    rcases Finset.mem_filter.mp hA with ⟨hAP, hvA, hAT1, hAS2⟩
    have hAsubP := (Finset.mem_powersetCard.mp hAP).1
    have hAc := (Finset.mem_powersetCard.mp hAP).2
    rcases Finset.card_eq_one.mp hAT1 with ⟨w, hw_eq⟩
    have hw_inter : w ∈ A ∩ T := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hwA : w ∈ A := (Finset.mem_inter.mp hw_inter).1
    have hwT : w ∈ T := (Finset.mem_inter.mp hw_inter).2
    set A' : Finset V := A.erase w
    have hA'Q : A' ⊆ Q := by
      intro x hxA'
      have hxne : x ≠ w := (Finset.mem_erase.mp hxA').1
      have hxA : x ∈ A := (Finset.mem_erase.mp hxA').2
      refine Finset.mem_sdiff.mpr ⟨hAsubP hxA, fun hxin => ?_⟩
      rcases Finset.mem_insert.mp hxin with rfl | hxT
      · exact hvA hxA
      · have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
        rw [hw_eq] at this; exact hxne (Finset.mem_singleton.mp this)
    have hA'c : A'.card = k - 1 := by
      rw [Finset.card_erase_of_mem hwA, hAc]
    have hA'_pow : A' ∈ Q.powersetCard (k - 1) := Finset.mem_powersetCard.mpr ⟨hA'Q, hA'c⟩
    have hins : insert w A' = A := Finset.insert_erase hwA
    by_cases hwS : w ∈ S
    · apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_inter.mpr ⟨hwS, hwT⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'_pow, ?_⟩, hins⟩
      -- A ∩ S ⊆ insert w (A' ∩ R)
      have hinc : A ∩ S ⊆ insert w (A' ∩ R) := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
        by_cases hxw : x = w
        · subst hxw; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxw, hxA⟩, Finset.mem_sdiff.mpr ⟨hxS, fun hxT => ?_⟩⟩
          have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
          rw [hw_eq] at this; exact hxw (Finset.mem_singleton.mp this)
      have hcard := Finset.card_le_card hinc
      have hle2 := Finset.card_insert_le w (A' ∩ R)
      omega
    · apply Finset.mem_union_right
      refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_sdiff.mpr ⟨hwT, hwS⟩, ?_⟩
      refine Finset.mem_image.mpr ⟨A', Finset.mem_filter.mpr ⟨hA'_pow, ?_⟩, hins⟩
      have hinc : A ∩ S ⊆ A' ∩ R := by
        intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxA, hxS⟩
        have hxw : x ≠ w := fun h => hwS (h ▸ hxS)
        refine Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxw, hxA⟩, Finset.mem_sdiff.mpr ⟨hxS, fun hxT => ?_⟩⟩
        have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
        rw [hw_eq] at this; exact hxw (Finset.mem_singleton.mp this)
      exact le_trans hAS2 (Finset.card_le_card hinc)
  have hB1_le : B1.card ≤ C.card * (Nat.choose Q.card (k - 1) - Nat.choose (Q.card - R.card) (k - 1)) := by
    calc B1.card
        ≤ ∑ w ∈ C, (((Q.powersetCard (k - 1)).filter (fun A' => 1 ≤ (A' ∩ R).card)).image (insert w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ C, (Nat.choose Q.card (k - 1) - Nat.choose (Q.card - R.card) (k - 1)) := by
          refine Finset.sum_le_sum fun w _ =>
            le_trans Finset.card_image_le (card_powersetCard_inter_ge1 Q R (k - 1) hRQ)
      _ = C.card * (Nat.choose Q.card (k - 1) - Nat.choose (Q.card - R.card) (k - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
  have hTS_card : (T \ S).card = tv - C.card := by
    have h := Finset.card_sdiff_add_card_inter T S
    have hcomm : T ∩ S = C := Finset.inter_comm T S
    rw [hcomm, hT] at h; omega
  have hB2_le : B2.card ≤ (tv - C.card) * (Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) R.card) := by
    calc B2.card
        ≤ ∑ w ∈ T \ S, (((Q.powersetCard (k - 1)).filter (fun A' => 2 ≤ (A' ∩ R).card)).image (insert w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ T \ S, (Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) R.card) := by
          refine Finset.sum_le_sum fun w _ =>
            le_trans Finset.card_image_le (card_powersetCard_inter_ge2 Q R (k - 1) (by omega) hRQ)
      _ = (tv - C.card) * (Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) R.card) := by
          rw [Finset.sum_const, smul_eq_mul, hTS_card]
  have hch_mono : Nat.choose (Q.card - (su - C.card)) (k - 1) ≤ Nat.choose (Q.card - R.card) (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hgOut_mono : gOut Q.card (k - 1) (su - C.card) ≤ gOut Q.card (k - 1) R.card :=
    gOut_anti (by omega) hR_le
  have hLHS_le : LHS.card ≤
      C.card * (Nat.choose Q.card (k - 1) - Nat.choose (Q.card - (su - C.card)) (k - 1)) +
      (tv - C.card) * (Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) (su - C.card)) := by
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le B1 B2)
    have h2 : Nat.choose Q.card (k - 1) - Nat.choose (Q.card - R.card) (k - 1) ≤
        Nat.choose Q.card (k - 1) - Nat.choose (Q.card - (su - C.card)) (k - 1) := by omega
    have h3 : Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) R.card ≤
        Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) (su - C.card) := by omega
    calc LHS.card ≤ B1.card + B2.card := h1
      _ ≤ C.card * (Nat.choose Q.card (k - 1) - Nat.choose (Q.card - R.card) (k - 1)) +
          (tv - C.card) * (Nat.choose Q.card (k - 1) - gOut Q.card (k - 1) R.card) :=
          Nat.add_le_add hB1_le hB2_le
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)
  rw [hQ_card] at hLHS_le
  have hmem : C.card ∈ Finset.range (min su tv + 1) := by
    rw [Finset.mem_range]; omega
  exact le_trans hLHS_le (Finset.le_sup (f := fun c =>
    c * (Nat.choose (nP - 1 - tv) (k - 1) - Nat.choose (nP - 1 - tv - (su - c)) (k - 1)) +
    (tv - c) * (Nat.choose (nP - 1 - tv) (k - 1) - gOut (nP - 1 - tv) (k - 1) (su - c))) hmem)

/-- General pool-exclusion + `U_bad`-domination theorem.
    Given a per-vertex upper bound `fP v` on `|{A ∈ P.powersetCard k : v ∈ P_bad(A)}|`,
    proves `gamma2 G < B`. -/
theorem gamma2_lt_of_pool_dom
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (nP k a B : ℕ) (hk : 3 ≤ k) (hk_le : k ≤ nP)
    (ha : lowDegCount G = a)
    (hU_sub_H : U ⊆ Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)))
    (hnP : ((Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U).card = nP)
    (hU_nbrs : ∀ u ∈ U, ∀ x : V, G.Adj u x →
      x ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U)
    (fP : V → ℕ)
    (hfP_l2 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      2 ≤ ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card →
      0 ≤ fP v)
    (hfP_l1_e0 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card = 1 →
      (U.filter (G.Adj v)).card = 0 →
      Nat.choose (nP - G.degree v) k ≤ fP v)
    (hfP_l1_e1 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card = 1 →
      1 ≤ (U.filter (G.Adj v)).card →
      ∃ u₁ ∈ U.filter (G.Adj v),
        min (Nat.choose (nP - 1 - (G.degree v - 1 - (U.filter (G.Adj v)).card)) k)
            (bad0UGood nP k (G.degree v - 1 - (U.filter (G.Adj v)).card) (G.degree u₁ - 1)) ≤ fP v)
    (hfP_l0_e0 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card = 0 →
      (U.filter (G.Adj v)).card = 0 →
      gH nP k (G.degree v) ≤ fP v)
    (hfP_l0_e1 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card = 0 →
      (U.filter (G.Adj v)).card = 1 →
      ∀ u₁ ∈ U.filter (G.Adj v),
        Nat.choose (nP - G.degree v) k +
        bad1UGood nP k (G.degree v - 1) (G.degree u₁ - 1) ≤ fP v)
    (hfP_l0_e2 : ∀ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U,
      ((Finset.univ.filter (fun w : V => G.degree w ≤ 2)).filter (G.Adj v)).card = 0 →
      2 ≤ (U.filter (G.Adj v)).card →
      ∃ u₁ ∈ U.filter (G.Adj v), ∃ u₂ ∈ U.filter (G.Adj v), u₁ ≠ u₂ ∧
        min (gH nP k (G.degree v - (U.filter (G.Adj v)).card))
            (bad0UGood nP k (G.degree v - (U.filter (G.Adj v)).card) (G.degree u₁ - 1) +
             bad0UGood nP k (G.degree v - (U.filter (G.Adj v)).card) (G.degree u₂ - 1) +
             bad1UGood nP k (G.degree v - (U.filter (G.Adj v)).card) (G.degree u₁ - 1)) ≤ fP v)
    (hbound :
      (a + k) * Nat.choose nP k +
        ∑ u ∈ U, gOut nP k (G.degree u) +
        ∑ v ∈ (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))) \ U, fP v <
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
  let Ubad : Finset V → Finset V :=
    fun A => U.filter (fun u => (A.filter (G.Adj u)).card ≤ 1)
  let Pbad : Finset V → Finset V :=
    fun A => (P \ A).filter (fun v =>
      (L.filter (G.Adj v)).card + (A.filter (G.Adj v)).card + ((Ubad A).filter (G.Adj v)).card ≤ 1)
  have hpointwise : ∀ A ∈ F, gamma2 G ≤ a + k + (Ubad A).card + (Pbad A).card := by
    intro A hA
    have hAsub : A ⊆ P := (Finset.mem_powersetCard.mp hA).1
    have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hLA_disj : Disjoint L A := Finset.disjoint_left.mpr fun v hvL hvA =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hAsub hvA)).1).2 hvL
    have hdom : IsTwoDom G (L ∪ A ∪ Ubad A ∪ Pbad A) := by
      intro v hv
      have hvL : v ∉ L := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hvA : v ∉ A := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      have hvUb : v ∉ Ubad A := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hvPb : v ∉ Pbad A := fun h => hv (Finset.mem_union_right _ h)
      by_cases hvU : v ∈ U
      · have hge2 : 2 ≤ (A.filter (G.Adj v)).card := by
          by_contra hlt; push Not at hlt
          exact hvUb (Finset.mem_filter.mpr ⟨hvU, by omega⟩)
        refine le_trans hge2 (Finset.card_le_card (Finset.filter_subset_filter _ ?_))
        intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
      · have hvP : v ∈ P := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩, hvU⟩
        have hge2 : 2 ≤ (L.filter (G.Adj v)).card + (A.filter (G.Adj v)).card +
            ((Ubad A).filter (G.Adj v)).card := by
          by_contra hlt; push Not at hlt
          exact hvPb (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvP, hvA⟩, by omega⟩)
        have hdisj1 : Disjoint (L.filter (G.Adj v)) (A.filter (G.Adj v)) :=
          Finset.disjoint_filter_filter hLA_disj
        have hLUb_disj : Disjoint L (Ubad A) := Finset.disjoint_left.mpr fun x hxL hxU =>
          (Finset.mem_sdiff.mp (hU_sub_H (Finset.mem_filter.mp hxU).1)).2 hxL
        have hAUb_disj : Disjoint A (Ubad A) := Finset.disjoint_left.mpr fun x hxA hxU =>
          (Finset.mem_sdiff.mp (hAsub hxA)).2 (Finset.mem_filter.mp hxU).1
        have hdisj2 : Disjoint (L.filter (G.Adj v) ∪ A.filter (G.Adj v)) ((Ubad A).filter (G.Adj v)) :=
          Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_filter_filter hLUb_disj, Finset.disjoint_filter_filter hAUb_disj⟩
        have hsubD : (L.filter (G.Adj v) ∪ A.filter (G.Adj v)) ∪ (Ubad A).filter (G.Adj v) ⊆
            (L ∪ A ∪ Ubad A ∪ Pbad A).filter (G.Adj v) := by
          intro x hx
          rcases Finset.mem_union.mp hx with h1 | h3
          · rcases Finset.mem_union.mp h1 with hL | hA'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mp hL).1)), (Finset.mem_filter.mp hL).2⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp hA').1)), (Finset.mem_filter.mp hA').2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mp h3).1), (Finset.mem_filter.mp h3).2⟩
        have hcard := Finset.card_le_card hsubD
        rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hcard
        omega
    have h1 := gamma2_le_card G hdom
    have h2 : (L ∪ A ∪ Ubad A ∪ Pbad A).card ≤ (L ∪ A).card + (Ubad A).card + (Pbad A).card := by
      have := Finset.card_union_le (L ∪ A ∪ Ubad A) (Pbad A)
      have := Finset.card_union_le (L ∪ A) (Ubad A)
      omega
    rw [Finset.card_union_of_disjoint hLA_disj, hL_card, hAc] at h2
    omega
  have hsum_le : F.card * gamma2 G ≤
      (a + k) * F.card + ∑ A ∈ F, (Ubad A).card + ∑ A ∈ F, (Pbad A).card := by
    have h1 := Finset.sum_le_sum hpointwise
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul] at h1
    linarith
  have hdoubleU :
      ∑ A ∈ F, (Ubad A).card = ∑ u ∈ U, (F.filter (fun A => u ∈ Ubad A)).card := by
    calc ∑ A ∈ F, (Ubad A).card
        = ∑ A ∈ F, ∑ u ∈ U, if u ∈ Ubad A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]; congr 1; ext u
          simp only [Finset.mem_filter, Ubad]; tauto
      _ = ∑ u ∈ U, ∑ A ∈ F, if u ∈ Ubad A then 1 else 0 := Finset.sum_comm
      _ = ∑ u ∈ U, (F.filter (fun A => u ∈ Ubad A)).card := by
          refine Finset.sum_congr rfl fun u _ => ?_; rw [Finset.card_filter]
  have hdoubleP :
      ∑ A ∈ F, (Pbad A).card = ∑ v ∈ P, (F.filter (fun A => v ∈ Pbad A)).card := by
    calc ∑ A ∈ F, (Pbad A).card
        = ∑ A ∈ F, ∑ v ∈ P, if v ∈ Pbad A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [Finset.mem_filter, Pbad, Finset.mem_sdiff]; tauto
      _ = ∑ v ∈ P, ∑ A ∈ F, if v ∈ Pbad A then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ P, (F.filter (fun A => v ∈ Pbad A)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.card_filter]
  -- Bound for u ∈ U:
  have hU_bound : ∀ u ∈ U, (F.filter (fun A => u ∈ Ubad A)).card ≤ gOut nP k (G.degree u) := by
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
    have hsubU : F.filter (fun A => u ∈ Ubad A) ⊆
        M.powersetCard k ∪ NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y)) := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      have hAsubP := (Finset.mem_powersetCard.mp hAF).1
      have hAcard := (Finset.mem_powersetCard.mp hAF).2
      have hle1 : (A.filter (G.Adj u)).card ≤ 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hA).2).2
      by_cases h0 : (A.filter (G.Adj u)).card = 0
      · apply Finset.mem_union_left
        refine Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hAsubP hx, fun hxNP => ?_⟩, hAcard⟩
        have : x ∈ A.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hx, (Finset.mem_filter.mp hxNP).2⟩
        rw [Finset.card_eq_zero.mp h0] at this; exact Finset.notMem_empty x this
      · have h1 : (A.filter (G.Adj u)).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨y, hy_eq⟩
        have hy_mem : y ∈ A.filter (G.Adj u) := by rw [hy_eq]; exact Finset.mem_singleton_self y
        have hyA : y ∈ A := (Finset.mem_filter.mp hy_mem).1
        have hyAdj : G.Adj u y := (Finset.mem_filter.mp hy_mem).2
        apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_filter.mpr ⟨hAsubP hyA, hyAdj⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨A.erase y, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hyA⟩
        · intro x hx
          have hxne := (Finset.mem_erase.mp hx).1
          have hxA := (Finset.mem_erase.mp hx).2
          refine Finset.mem_sdiff.mpr ⟨hAsubP hxA, fun hxNP => ?_⟩
          have : x ∈ A.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hxA, (Finset.mem_filter.mp hxNP).2⟩
          rw [hy_eq] at this; exact hxne (Finset.mem_singleton.mp this)
        · rw [Finset.card_erase_of_mem hyA, hAcard]
    have hcard_le := le_trans (Finset.card_le_card hsubU) (Finset.card_union_le _ _)
    have hbiU_le : (NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card ≤
        G.degree u * Nat.choose (nP - G.degree u) (k - 1) := by
      calc (NP.biUnion (fun y => (M.powersetCard (k - 1)).image (insert y))).card
          ≤ ∑ y ∈ NP, ((M.powersetCard (k - 1)).image (insert y)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ NP, Nat.choose (nP - G.degree u) (k - 1) := by
            refine Finset.sum_le_sum fun y _ => ?_
            calc ((M.powersetCard (k - 1)).image (insert y)).card
                ≤ (M.powersetCard (k - 1)).card := Finset.card_image_le
              _ = Nat.choose (nP - G.degree u) (k - 1) := by rw [Finset.card_powersetCard, hM_card]
        _ = G.degree u * Nat.choose (nP - G.degree u) (k - 1) := by
            rw [Finset.sum_const, smul_eq_mul, hNP_card]
    rw [Finset.card_powersetCard, hM_card] at hcard_le
    unfold gOut; omega
  -- Bound for v ∈ P:
  have hP_bound : ∀ v ∈ P, (F.filter (fun A => v ∈ Pbad A)).card ≤ fP v := by
    intro v hvP
    set NL : Finset V := L.filter (G.Adj v)
    set NU : Finset V := U.filter (G.Adj v)
    set T : Finset V := P.filter (G.Adj v)
    have hvT : v ∉ T := fun h => G.loopless.irrefl v (Finset.mem_filter.mp h).2
    have hTP : T ⊆ P := Finset.filter_subset _ P
    -- Degree partition: NL.card + NU.card + T.card = G.degree v
    have hdeg_part : NL.card + NU.card + T.card = G.degree v := by
      have hdisj1 : Disjoint NL NU := Finset.disjoint_filter_filter
        (Finset.disjoint_left.mpr fun x hxL hxU => (Finset.mem_sdiff.mp (hU_sub_H hxU)).2 hxL)
      have hdisj2 : Disjoint (NL ∪ NU) T := Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hxL hxP =>
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxP).1).2 hxL),
         Finset.disjoint_filter_filter (Finset.disjoint_left.mpr fun x hxU hxP =>
          (Finset.mem_sdiff.mp hxP).2 hxU)⟩
      have hunion : (NL ∪ NU) ∪ T = G.neighborFinset v := by
        ext x
        simp only [Finset.mem_union, NL, NU, T, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
        · intro hadj
          by_cases hxL : x ∈ L
          · exact Or.inl (Or.inl ⟨hxL, hadj⟩)
          · by_cases hxU : x ∈ U
            · exact Or.inl (Or.inr ⟨hxU, hadj⟩)
            · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩, hxU⟩, hadj⟩
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
          SimpleGraph.card_neighborFinset_eq_degree] at hcard
      exact hcard
    -- Helper: for any A ∈ F, A.filter (G.Adj v) = A ∩ T
    have hAT_eq : ∀ A ∈ F, A.filter (G.Adj v) = A ∩ T := by
      intro A hA; ext x
      simp only [Finset.mem_filter, Finset.mem_inter, T]
      exact ⟨fun ⟨hxA, hadj⟩ => ⟨hxA, (Finset.mem_powersetCard.mp hA).1 hxA, hadj⟩,
             fun ⟨hxA, _, hadj⟩ => ⟨hxA, hadj⟩⟩
    -- Helper: for u ∈ NU, S(u) = (P.filter (G.Adj u)).erase v has S ⊆ P, v ∉ S, S.card = G.degree u - 1,
    -- and if v ∉ A and u ∉ Ubad A then 2 ≤ (A ∩ S).card!
    have hu_good_S : ∀ u ∈ NU,
        let S := (P.filter (G.Adj u)).erase v
        S ⊆ P ∧ v ∉ S ∧ S.card ≤ G.degree u - 1 ∧
        ∀ A ∈ F, v ∉ A → u ∉ Ubad A → 2 ≤ (A ∩ S).card := by
      intro u huNU
      have huU : u ∈ U := (Finset.mem_filter.mp huNU).1
      have huv : G.Adj v u := (Finset.mem_filter.mp huNU).2
      set S := (P.filter (G.Adj u)).erase v
      have hNP_eq : P.filter (G.Adj u) = G.neighborFinset u := by
        ext x; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => h.2, fun hx => ⟨hU_nbrs u huU x hx, hx⟩⟩
      have hv_in : v ∈ P.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvP, huv.symm⟩
      refine ⟨Subset.trans (Finset.erase_subset _ _) (Finset.filter_subset _ _),
              Finset.notMem_erase v _, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hv_in, hNP_eq, SimpleGraph.card_neighborFinset_eq_degree]
      · intro A hA hvA huNot
        have hge2 : 2 ≤ (A.filter (G.Adj u)).card := by
          by_contra hlt; push Not at hlt
          exact huNot (Finset.mem_filter.mpr ⟨huU, by omega⟩)
        have hsubAS : A.filter (G.Adj u) ⊆ A ∩ S := by
          intro x hx
          have hxA := (Finset.mem_filter.mp hx).1
          have hadj := (Finset.mem_filter.mp hx).2
          have hxv : x ≠ v := fun h => hvA (h ▸ hxA)
          exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_erase.mpr
            ⟨hxv, Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hA).1 hxA, hadj⟩⟩⟩
        exact le_trans hge2 (Finset.card_le_card hsubAS)
    -- Helper: |{A ∈ F : v ∉ A ∧ (A ∩ T).card = 0}| ≤ C(nP - 1 - T.card, k)
    have hbad0_le : ((F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0))).card ≤
        Nat.choose (nP - 1 - T.card) k := by
      set Q := P \ insert v T
      have hQ_card : Q.card = nP - 1 - T.card := by
        have hsub : insert v T ⊆ P := Finset.insert_subset_iff.mpr ⟨hvP, hTP⟩
        have h := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem hvT, hP_card] at h
        change Q.card + (T.card + 1) = nP at h; omega
      have hsub : F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0) ⊆ Q.powersetCard k := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, hvA, hAT0⟩
        have hATe : A ∩ T = ∅ := Finset.card_eq_zero.mp hAT0
        refine Finset.mem_powersetCard.mpr ⟨fun x hxA => Finset.mem_sdiff.mpr
          ⟨(Finset.mem_powersetCard.mp hAF).1 hxA, fun hxin => ?_⟩, (Finset.mem_powersetCard.mp hAF).2⟩
        rcases Finset.mem_insert.mp hxin with rfl | hxT
        · exact hvA hxA
        · have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
          rw [hATe] at this; exact Finset.notMem_empty x this
      simpa [Finset.card_powersetCard, hQ_card] using Finset.card_le_card hsub
    -- Helper: |{A ∈ F : v ∉ A ∧ (A ∩ T).card ≤ 1}| ≤ gH nP k T.card
    have hbad01_le : ((F.filter (fun A => v ∉ A ∧ (A ∩ T).card ≤ 1))).card ≤
        gH nP k T.card := by
      set Q := P \ insert v T
      have hQ_card : Q.card = nP - 1 - T.card := by
        have hsub : insert v T ⊆ P := Finset.insert_subset_iff.mpr ⟨hvP, hTP⟩
        have h := Finset.card_sdiff_add_card_eq_card hsub
        rw [Finset.card_insert_of_notMem hvT, hP_card] at h
        change Q.card + (T.card + 1) = nP at h; omega
      have hsub : F.filter (fun A => v ∉ A ∧ (A ∩ T).card ≤ 1) ⊆
          Q.powersetCard k ∪ T.biUnion (fun w => (Q.powersetCard (k - 1)).image (insert w)) := by
        intro A hA
        rcases Finset.mem_filter.mp hA with ⟨hAF, hvA, hAT1⟩
        have hAsubP := (Finset.mem_powersetCard.mp hAF).1
        have hAc := (Finset.mem_powersetCard.mp hAF).2
        by_cases h0 : (A ∩ T).card = 0
        · apply Finset.mem_union_left
          have hATe := Finset.card_eq_zero.mp h0
          refine Finset.mem_powersetCard.mpr ⟨fun x hxA => Finset.mem_sdiff.mpr
            ⟨hAsubP hxA, fun hxin => ?_⟩, hAc⟩
          rcases Finset.mem_insert.mp hxin with rfl | hxT
          · exact hvA hxA
          · have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
            rw [hATe] at this; exact Finset.notMem_empty x this
        · have h1 : (A ∩ T).card = 1 := by omega
          rcases Finset.card_eq_one.mp h1 with ⟨w, hw_eq⟩
          have hw_in : w ∈ A ∩ T := by rw [hw_eq]; exact Finset.mem_singleton_self w
          have hwA := (Finset.mem_inter.mp hw_in).1
          have hwT := (Finset.mem_inter.mp hw_in).2
          apply Finset.mem_union_right
          refine Finset.mem_biUnion.mpr ⟨w, hwT, Finset.mem_image.mpr
            ⟨A.erase w, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.insert_erase hwA⟩⟩
          · intro x hx
            have hxw := (Finset.mem_erase.mp hx).1
            have hxA := (Finset.mem_erase.mp hx).2
            refine Finset.mem_sdiff.mpr ⟨hAsubP hxA, fun hxin => ?_⟩
            rcases Finset.mem_insert.mp hxin with rfl | hxT
            · exact hvA hxA
            · have : x ∈ A ∩ T := Finset.mem_inter.mpr ⟨hxA, hxT⟩
              rw [hw_eq] at this; exact hxw (Finset.mem_singleton.mp this)
          · rw [Finset.card_erase_of_mem hwA, hAc]
      have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      have h2 : (T.biUnion (fun w => (Q.powersetCard (k - 1)).image (insert w))).card ≤
          T.card * Nat.choose (nP - 1 - T.card) (k - 1) := by
        calc _ ≤ ∑ w ∈ T, ((Q.powersetCard (k - 1)).image (insert w)).card := Finset.card_biUnion_le
          _ ≤ ∑ _w ∈ T, Nat.choose (nP - 1 - T.card) (k - 1) := by
              refine Finset.sum_le_sum fun w _ => ?_
              exact le_trans Finset.card_image_le (by rw [Finset.card_powersetCard, hQ_card])
          _ = T.card * Nat.choose (nP - 1 - T.card) (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
      rw [Finset.card_powersetCard, hQ_card] at h1
      unfold gH; omega
    -- Now dispatch on NL.card and NU.card:
    by_cases hL2 : 2 ≤ NL.card
    · have hempty : F.filter (fun A => v ∈ Pbad A) = ∅ := by
        ext A; simp only [Finset.mem_filter, Pbad, Finset.mem_sdiff, Finset.notMem_empty, iff_false]
        intro ⟨_, _, hsum⟩; change NL.card + _ + _ ≤ 1 at hsum; omega
      rw [hempty]; simp [hfP_l2 v hvP hL2]
    · by_cases hL1 : NL.card = 1
      · by_cases hU0 : NU.card = 0
        · have hT_eq : T.card = G.degree v - 1 := by omega
          have hsub : F.filter (fun A => v ∈ Pbad A) ⊆
              F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
            rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
            have hvA := (Finset.mem_sdiff.mp hvPA).2
            rw [hAT_eq A hAF] at hsum
            change NL.card + (A ∩ T).card + _ ≤ 1 at hsum
            exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega⟩
          have h1 := le_trans (Finset.card_le_card hsub) hbad0_le
          have hdeg_ge : 1 ≤ G.degree v := by omega
          have hsub_eq : nP - 1 - T.card = nP - G.degree v := by omega
          rw [hsub_eq] at h1
          exact le_trans h1 (hfP_l1_e0 v hvP hL1 hU0)
        · have hU_pos : 1 ≤ NU.card := by omega
          rcases hfP_l1_e1 v hvP hL1 hU_pos with ⟨u₁, hu₁, hle_fP⟩
          have hT_eq : T.card = G.degree v - 1 - NU.card := by omega
          have hsub1 : F.filter (fun A => v ∈ Pbad A) ⊆
              F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
            rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
            have hvA := (Finset.mem_sdiff.mp hvPA).2
            rw [hAT_eq A hAF] at hsum
            change NL.card + (A ∩ T).card + _ ≤ 1 at hsum
            exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega⟩
          have hb1 : (F.filter (fun A => v ∈ Pbad A)).card ≤
              Nat.choose (nP - 1 - (G.degree v - 1 - NU.card)) k := by
            rw [← hT_eq]; exact le_trans (Finset.card_le_card hsub1) hbad0_le
          rcases hu_good_S u₁ hu₁ with ⟨hSP, hvS, hS_le, hgood⟩
          set S := (P.filter (G.Adj u₁)).erase v
          have hsub2 : F.filter (fun A => v ∈ Pbad A) ⊆
              F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0 ∧ 2 ≤ (A ∩ S).card) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
            rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
            have hvA := (Finset.mem_sdiff.mp hvPA).2
            rw [hAT_eq A hAF] at hsum
            change NL.card + (A ∩ T).card + ((Ubad A).filter (G.Adj v)).card ≤ 1 at hsum
            have hu1_not : u₁ ∉ Ubad A := fun hu1in => by
              have hmem : u₁ ∈ (Ubad A).filter (G.Adj v) :=
                Finset.mem_filter.mpr ⟨hu1in, (Finset.mem_filter.mp hu₁).2⟩
              have hpos : 1 ≤ ((Ubad A).filter (G.Adj v)).card := Finset.card_pos.mpr ⟨u₁, hmem⟩
              omega
            exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega, hgood A hAF hvA hu1_not⟩
          have hb2 := le_trans (Finset.card_le_card hsub2)
            (card_bad0_and_u_good P T S v nP k (G.degree v - 1 - NU.card) (G.degree u₁ - 1)
              (by omega) hP_card hvP hTP hvT hT_eq hSP hvS hS_le)
          exact le_trans (le_min hb1 hb2) hle_fP
      · have hL0 : NL.card = 0 := by omega
        by_cases hU0 : NU.card = 0
        · have hT_eq : T.card = G.degree v := by omega
          have hsub : F.filter (fun A => v ∈ Pbad A) ⊆
              F.filter (fun A => v ∉ A ∧ (A ∩ T).card ≤ 1) := by
            intro A hA
            rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
            rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
            have hvA := (Finset.mem_sdiff.mp hvPA).2
            rw [hAT_eq A hAF] at hsum
            change NL.card + (A ∩ T).card + _ ≤ 1 at hsum
            exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega⟩
          have h1 := le_trans (Finset.card_le_card hsub) hbad01_le
          rw [hT_eq] at h1
          exact le_trans h1 (hfP_l0_e0 v hvP hL0 hU0)
        · by_cases hU1 : NU.card = 1
          · rcases Finset.card_eq_one.mp hU1 with ⟨u₁, hu₁_eq⟩
            have hu₁ : u₁ ∈ NU := by rw [hu₁_eq]; exact Finset.mem_singleton_self u₁
            have hT_eq : T.card = G.degree v - 1 := by omega
            rcases hu_good_S u₁ hu₁ with ⟨hSP, hvS, hS_le, hgood⟩
            set S := (P.filter (G.Adj u₁)).erase v
            have hsub : F.filter (fun A => v ∈ Pbad A) ⊆
                F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0) ∪
                F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 1 ∧ 2 ≤ (A ∩ S).card) := by
              intro A hA
              rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
              rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
              have hvA := (Finset.mem_sdiff.mp hvPA).2
              rw [hAT_eq A hAF] at hsum
              change NL.card + (A ∩ T).card + ((Ubad A).filter (G.Adj v)).card ≤ 1 at hsum
              by_cases h0 : (A ∩ T).card = 0
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hAF, hvA, h0⟩)
              · apply Finset.mem_union_right
                have hu1_not : u₁ ∉ Ubad A := fun hu1in => by
                  have hmem : u₁ ∈ (Ubad A).filter (G.Adj v) :=
                    Finset.mem_filter.mpr ⟨hu1in, (Finset.mem_filter.mp hu₁).2⟩
                  have hpos : 1 ≤ ((Ubad A).filter (G.Adj v)).card := Finset.card_pos.mpr ⟨u₁, hmem⟩
                  omega
                exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega, hgood A hAF hvA hu1_not⟩
            have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
            have hb1 : (F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0)).card ≤ Nat.choose (nP - G.degree v) k := by
              have hdeg_ge : 1 ≤ G.degree v := by omega
              have hsub_eq : nP - 1 - T.card = nP - G.degree v := by omega
              rw [← hsub_eq]; exact hbad0_le
            have hb2 := card_bad1_and_u_good P T S v nP k (G.degree v - 1) (G.degree u₁ - 1)
              hk hP_card hvP hTP hvT hT_eq hSP hvS hS_le
            exact le_trans (le_trans h1 (Nat.add_le_add hb1 hb2)) (hfP_l0_e1 v hvP hL0 hU1 u₁ hu₁)
          · have hU2 : 2 ≤ NU.card := by omega
            rcases hfP_l0_e2 v hvP hL0 hU2 with ⟨u₁, hu₁, u₂, hu₂, hne, hle_fP⟩
            have hT_eq : T.card = G.degree v - NU.card := by omega
            have hsub_all : F.filter (fun A => v ∈ Pbad A) ⊆
                F.filter (fun A => v ∉ A ∧ (A ∩ T).card ≤ 1) := by
              intro A hA
              rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
              rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
              have hvA := (Finset.mem_sdiff.mp hvPA).2
              rw [hAT_eq A hAF] at hsum
              change NL.card + (A ∩ T).card + _ ≤ 1 at hsum
              exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega⟩
            have hb_gH : (F.filter (fun A => v ∈ Pbad A)).card ≤ gH nP k (G.degree v - NU.card) := by
              rw [← hT_eq]; exact le_trans (Finset.card_le_card hsub_all) hbad01_le
            rcases hu_good_S u₁ hu₁ with ⟨hSP1, hvS1, hS1_le, hgood1⟩
            rcases hu_good_S u₂ hu₂ with ⟨hSP2, hvS2, hS2_le, hgood2⟩
            set S₁ := (P.filter (G.Adj u₁)).erase v
            set S₂ := (P.filter (G.Adj u₂)).erase v
            have hsub3 : F.filter (fun A => v ∈ Pbad A) ⊆
                (F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0 ∧ 2 ≤ (A ∩ S₁).card) ∪
                 F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 0 ∧ 2 ≤ (A ∩ S₂).card)) ∪
                F.filter (fun A => v ∉ A ∧ (A ∩ T).card = 1 ∧ 2 ≤ (A ∩ S₁).card) := by
              intro A hA
              rcases Finset.mem_filter.mp hA with ⟨hAF, hvPb⟩
              rcases Finset.mem_filter.mp hvPb with ⟨hvPA, hsum⟩
              have hvA := (Finset.mem_sdiff.mp hvPA).2
              rw [hAT_eq A hAF] at hsum
              change NL.card + (A ∩ T).card + ((Ubad A).filter (G.Adj v)).card ≤ 1 at hsum
              by_cases h0 : (A ∩ T).card = 0
              · apply Finset.mem_union_left
                by_cases hu1in : u₁ ∈ Ubad A
                · apply Finset.mem_union_right
                  have hu2_not : u₂ ∉ Ubad A := fun hu2in => by
                    have hsub2 : ({u₁, u₂} : Finset V) ⊆ (Ubad A).filter (G.Adj v) := by
                      intro x hx
                      rcases Finset.mem_insert.mp hx with rfl | hx2
                      · exact Finset.mem_filter.mpr ⟨hu1in, (Finset.mem_filter.mp hu₁).2⟩
                      · rw [Finset.mem_singleton.mp hx2]
                        exact Finset.mem_filter.mpr ⟨hu2in, (Finset.mem_filter.mp hu₂).2⟩
                    have hge2 : 2 ≤ ((Ubad A).filter (G.Adj v)).card := by
                      simpa [Finset.card_pair hne] using Finset.card_le_card hsub2
                    omega
                  exact Finset.mem_filter.mpr ⟨hAF, hvA, h0, hgood2 A hAF hvA hu2_not⟩
                · apply Finset.mem_union_left
                  exact Finset.mem_filter.mpr ⟨hAF, hvA, h0, hgood1 A hAF hvA hu1in⟩
              · apply Finset.mem_union_right
                have hu1_not : u₁ ∉ Ubad A := fun hu1in => by
                  have hpos : 1 ≤ ((Ubad A).filter (G.Adj v)).card :=
                    Finset.card_pos.mpr ⟨u₁, Finset.mem_filter.mpr ⟨hu1in, (Finset.mem_filter.mp hu₁).2⟩⟩
                  omega
                exact Finset.mem_filter.mpr ⟨hAF, hvA, by omega, hgood1 A hAF hvA hu1_not⟩
            have h1 := le_trans (Finset.card_le_card hsub3)
              (le_trans (Finset.card_union_le _ _)
                (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            have ha1 := card_bad0_and_u_good P T S₁ v nP k (G.degree v - NU.card) (G.degree u₁ - 1)
              (by omega) hP_card hvP hTP hvT hT_eq hSP1 hvS1 hS1_le
            have ha2 := card_bad0_and_u_good P T S₂ v nP k (G.degree v - NU.card) (G.degree u₂ - 1)
              (by omega) hP_card hvP hTP hvT hT_eq hSP2 hvS2 hS2_le
            have ha3 := card_bad1_and_u_good P T S₁ v nP k (G.degree v - NU.card) (G.degree u₁ - 1)
              hk hP_card hvP hTP hvT hT_eq hSP1 hvS1 hS1_le
            have hb_dom : (F.filter (fun A => v ∈ Pbad A)).card ≤
                bad0UGood nP k (G.degree v - NU.card) (G.degree u₁ - 1) +
                bad0UGood nP k (G.degree v - NU.card) (G.degree u₂ - 1) +
                bad1UGood nP k (G.degree v - NU.card) (G.degree u₁ - 1) :=
              le_trans h1 (Nat.add_le_add (Nat.add_le_add ha1 ha2) ha3)
            exact le_trans (le_min hb_gH hb_dom) hle_fP
  -- Wait: hfP_l0_e2 can be invoked with ANY u₁ ≠ u₂ ∈ NU!
  -- Wait: above we used Finset.one_lt_card, which gives SOME u₁ ≠ u₂, not necessarily the minimum-degree ones!
  -- Let's make sure the theorem lets the caller pick the BEST u₁, u₂ (see corollary below)!
  have hsumU : ∑ u ∈ U, (F.filter (fun A => u ∈ Ubad A)).card ≤
      ∑ u ∈ U, gOut nP k (G.degree u) := Finset.sum_le_sum hU_bound
  have hsumP : ∑ v ∈ P, (F.filter (fun A => v ∈ Pbad A)).card ≤
      ∑ v ∈ P, fP v := Finset.sum_le_sum hP_bound
  have hfinal : F.card * gamma2 G < F.card * B := by
    rw [hF_card] at hsum_le ⊢
    rw [hdoubleU, hdoubleP] at hsum_le
    linarith
  exact Nat.lt_of_mul_lt_mul_left hfinal

end WrittenOnTheWall.QuartileTwoDomination.PoolDom
