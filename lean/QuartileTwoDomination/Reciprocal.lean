module
public import Mathlib
public import QuartileTwoDomination.Core

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.Reciprocal

section ParametricBernoulliOneOverK

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Pure-`ℕ` binomial weight `(k - 1)^(|U| - |S|)` corresponding to `p = 1/k`. -/
def w1k (k : ℕ) (U S : Finset V) : ℕ :=
  (k - 1) ^ (U.card - S.card)

omit [Fintype V] in
/-- Exact total weight identity: `∑ S ∈ U.powerset, (k - 1)^(|U| - |S|) = k^|U|` for `k ≥ 1`. -/
lemma sum_w1k_powerset (k : ℕ) (hk : 1 ≤ k) (U : Finset V) :
    ∑ S ∈ U.powerset, w1k k U S = k ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp [w1k]
  | @insert a U ha ih =>
    rw [powerset_insert, sum_union]
    · have h1 : ∑ S ∈ U.powerset, w1k k (insert a U) S =
          (k - 1) * ∑ S ∈ U.powerset, w1k k U S := by
        rw [mul_sum]
        apply sum_congr rfl; intro S hS
        have hle : S.card ≤ U.card := card_le_card (mem_powerset.mp hS)
        simp only [w1k, card_insert_of_notMem ha]
        have hsub : U.card + 1 - S.card = (U.card - S.card) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      have h2 : ∑ S ∈ U.powerset.image (insert a), w1k k (insert a U) S =
          ∑ S ∈ U.powerset, w1k k U S := by
        rw [sum_image]
        · apply sum_congr rfl; intro S hS
          have haS : a ∉ S := fun h => ha (mem_powerset.mp hS h)
          simp only [w1k, card_insert_of_notMem ha, card_insert_of_notMem haS]
          have hsub : U.card + 1 - (S.card + 1) = U.card - S.card := by omega
          rw [hsub]
        · intro S₁ hS₁ S₂ hS₂ heq
          have ha₁ : a ∉ S₁ := fun h => ha (mem_powerset.mp hS₁ h)
          have ha₂ : a ∉ S₂ := fun h => ha (mem_powerset.mp hS₂ h)
          have := congr_arg (fun T => T.erase a) heq
          simpa [erase_insert ha₁, erase_insert ha₂] using this
      rw [h1, h2, ih, card_insert_of_notMem ha, pow_succ]
      have hk_eq : (k - 1) * k ^ U.card + k ^ U.card = k * k ^ U.card := by
        calc (k - 1) * k ^ U.card + k ^ U.card
            = ((k - 1) + 1) * k ^ U.card := by ring
          _ = k * k ^ U.card := by rw [Nat.sub_add_cancel hk]
      rw [hk_eq]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := mem_image.mp hS2
      exact ha (mem_powerset.mp hS1 (mem_insert_self a T))

/-- Factorization of `w1k k univ (S₁ ∪ S₂)` across a disjoint partition `A ∪ B = univ`. -/
lemma w1k_univ_split (k : ℕ) (A B : Finset V) (hdisj : Disjoint A B) (hunion : A ∪ B = univ)
    (S₁ S₂ : Finset V) (hS₁ : S₁ ⊆ A) (hS₂ : S₂ ⊆ B) :
    w1k k univ (S₁ ∪ S₂) = w1k k A S₁ * w1k k B S₂ := by
  have hd : Disjoint S₁ S₂ := hdisj.mono hS₁ hS₂
  have h1 : S₁.card ≤ A.card := card_le_card hS₁
  have h2 : S₂.card ≤ B.card := card_le_card hS₂
  have hcard_univ : (univ : Finset V).card = A.card + B.card := by
    rw [← hunion, card_union_of_disjoint hdisj]
  simp only [w1k, hcard_univ, card_union_of_disjoint hd]
  have hsub : A.card + B.card - (S₁.card + S₂.card) =
      (A.card - S₁.card) + (B.card - S₂.card) := by omega
  rw [hsub, pow_add]

/-- Sum of `w1k k univ S` over subsets satisfying a predicate depending only on `S ∩ A`. -/
lemma sum_w1k_restrict (k : ℕ) (hk : 1 ≤ k) (A : Finset V) (P : Finset V → Prop) [DecidablePred P] :
    ∑ S ∈ (univ : Finset V).powerset.filter (fun S => P (S ∩ A)), w1k k univ S =
      (∑ S₁ ∈ A.powerset.filter P, w1k k A S₁) * k ^ (univ \ A).card := by
  let B := univ \ A
  have hdisj : Disjoint A B := disjoint_sdiff
  have hunion : A ∪ B = univ := union_sdiff_of_subset (subset_univ A)
  rw [← sum_w1k_powerset k hk B, sum_mul]
  calc ∑ S ∈ (univ : Finset V).powerset.filter (fun S => P (S ∩ A)), w1k k univ S
      = ∑ p ∈ (A.powerset.filter P) ×ˢ B.powerset, w1k k univ (p.1 ∪ p.2) := by
        symm
        apply sum_bij (fun p _ => p.1 ∪ p.2)
        · intro p hp
          obtain ⟨hp1, hp2⟩ := mem_product.mp hp
          obtain ⟨hS₁, hP⟩ := mem_filter.mp hp1
          have hS₂ := mem_powerset.mp hp2
          refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
          have hinter : (p.1 ∪ p.2) ∩ A = p.1 := by
            rw [union_inter_distrib_right, inter_eq_left.mpr (mem_powerset.mp hS₁)]
            have hemp : p.2 ∩ A = ∅ := by
              ext x; simp only [mem_inter, notMem_empty, iff_false]
              intro ⟨hx2, hxA⟩
              exact (mem_sdiff.mp (hS₂ hx2)).2 hxA
            rw [hemp, union_empty]
          rw [hinter]; exact hP
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1A := mem_powerset.mp (mem_filter.mp (mem_product.mp hp₁).1).1
          have h1B := mem_powerset.mp (mem_product.mp hp₁).2
          have h2A := mem_powerset.mp (mem_filter.mp (mem_product.mp hp₂).1).1
          have h2B := mem_powerset.mp (mem_product.mp hp₂).2
          have heq1 : p₁.1 = p₂.1 := by
            ext x
            have := congr_arg (fun T => x ∈ T ∩ A) heq
            simp only [mem_inter, mem_union] at this
            constructor
            · intro hx; rcases this.mp ⟨Or.inl hx, h1A hx⟩ with ⟨h | h, hxA⟩
              · exact h
              · exact absurd hxA (mem_sdiff.mp (h2B h)).2
            · intro hx; rcases this.mpr ⟨Or.inl hx, h2A hx⟩ with ⟨h | h, hxA⟩
              · exact h
              · exact absurd hxA (mem_sdiff.mp (h1B h)).2
          have heq2 : p₁.2 = p₂.2 := by
            ext x
            have := congr_arg (fun T => x ∈ T ∩ B) heq
            simp only [mem_inter, mem_union] at this
            constructor
            · intro hx; rcases this.mp ⟨Or.inr hx, h1B hx⟩ with ⟨h | h, hxB⟩
              · exact absurd (h2A h) (mem_sdiff.mp hxB).2
              · exact h
            · intro hx; rcases this.mpr ⟨Or.inr hx, h2B hx⟩ with ⟨h | h, hxB⟩
              · exact absurd (h1A h) (mem_sdiff.mp hxB).2
              · exact h
          exact Prod.ext heq1 heq2
        · intro S hS
          obtain ⟨_, hP⟩ := mem_filter.mp hS
          refine ⟨(S ∩ A, S ∩ B), ?_, ?_⟩
          · exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right, hP⟩,
              mem_powerset.mpr inter_subset_right⟩
          · ext x; simp only [mem_union, mem_inter, B, mem_sdiff, mem_univ, true_and]; tauto
        · intro _ _; rfl
    _ = ∑ S₁ ∈ A.powerset.filter P, ∑ S₂ ∈ B.powerset, w1k k univ (S₁ ∪ S₂) := sum_product _ _ _
    _ = ∑ S₁ ∈ A.powerset.filter P, ∑ S₂ ∈ B.powerset, w1k k A S₁ * w1k k B S₂ := by
        apply sum_congr rfl; intro S₁ hS₁
        apply sum_congr rfl; intro S₂ hS₂
        exact w1k_univ_split k A B hdisj hunion S₁ S₂
          (mem_powerset.mp (mem_filter.mp hS₁).1) (mem_powerset.mp hS₂)
    _ = ∑ S₁ ∈ A.powerset.filter P, w1k k A S₁ * ∑ S₂ ∈ B.powerset, w1k k B S₂ := by
        apply sum_congr rfl; intro S₁ _
        rw [← mul_sum]

/-- Parametric telescoping potential `T_k(d) = (d + 2k - 2) * ((k-1)/k)^d`. -/
def teleT1k (k d : ℕ) : ℚ :=
  ((d : ℚ) + 2 * (k : ℚ) - 2) * (((k : ℚ) - 1) / (k : ℚ)) ^ d

/-- Parametric tail term `g_k(d) = (d + k - 1)/k * ((k-1)/k)^d`. -/
def bernTail1k (k d : ℕ) : ℚ :=
  ((d : ℚ) + (k : ℚ) - 1) / (k : ℚ) * (((k : ℚ) - 1) / (k : ℚ)) ^ d

lemma teleT1k_sub_succ (k d : ℕ) (hk : 1 ≤ k) :
    teleT1k k d - teleT1k k (d + 1) = bernTail1k k d := by
  unfold teleT1k bernTail1k
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [pow_succ]
  push_cast
  field_simp [hk0]
  ring

lemma sum_bernTail1k_Ico_eq (k a m : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Ico a (a + m), bernTail1k k d = teleT1k k a - teleT1k k (a + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Ico a (a + (m + 1)) = insert (a + m) (Ico a (a + m)) := by
      ext d; simp only [mem_Ico, mem_insert]; omega
    rw [hsplit, sum_insert (by simp), ih]
    have hsub := teleT1k_sub_succ k (a + m) hk
    have heq : a + (m + 1) = a + m + 1 := by omega
    rw [heq]
    linarith

lemma sum_bernTail1k_Ico_le (k D : ℕ) (hk : 2 ≤ k) :
    ∑ d ∈ Ico 3 D, bernTail1k k d ≤
      (2 * (k : ℚ) + 1) * ((k : ℚ) - 1) ^ 3 / (k : ℚ) ^ 3 := by
  have hk1 : 1 ≤ k := by omega
  have hbase_nn : (0 : ℚ) ≤ ((k : ℚ) - 1) / (k : ℚ) := by
    apply div_nonneg
    · have : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
      linarith
    · positivity
  have ht3 : teleT1k k 3 = (2 * (k : ℚ) + 1) * ((k : ℚ) - 1) ^ 3 / (k : ℚ) ^ 3 := by
    unfold teleT1k
    have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    field_simp [hk0]
    ring
  by_cases hD : D ≤ 3
  · have hemp : Ico 3 D = ∅ := by ext d; simp only [mem_Ico, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty, ← ht3]
    unfold teleT1k
    have hcoef_nn : (0 : ℚ) ≤ (3 : ℚ) + 2 * (k : ℚ) - 2 := by
      have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      linarith
    exact mul_nonneg hcoef_nn (pow_nonneg hbase_nn 3)
  · have hD_eq : D = 3 + (D - 3) := by omega
    rw [hD_eq, sum_bernTail1k_Ico_eq k 3 (D - 3) hk1, ← ht3]
    have hnn : 0 ≤ teleT1k k (3 + (D - 3)) := by
      unfold teleT1k
      have hcoef_nn : (0 : ℚ) ≤ ((3 + (D - 3) : ℕ) : ℚ) + 2 * (k : ℚ) - 2 := by
        have : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        push_cast; linarith
      exact mul_nonneg hcoef_nn (pow_nonneg hbase_nn _)
    linarith

/-- Exact per-vertex `p = 1/k` rational weight equals `1/k + bernTail1k k (G.degree v)`. -/
lemma vertex_weight1k_div_eq (k : ℕ) (hk : 2 ≤ k) (v : V) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
      (k : ℚ) ^ Fintype.card V =
      1 / (k : ℚ) + bernTail1k k (G.degree v) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
  let A : Finset V := insert v (G.neighborFinset v)
  have hvN : v ∉ G.neighborFinset v := G.notMem_neighborFinset_self v
  have hA_card : A.card = G.degree v + 1 := by
    rw [card_insert_of_notMem hvN, G.card_neighborFinset_eq_degree]
  have hcond : ∀ S : Finset V,
      (v ∈ bernRepair G S) ↔ (v ∈ (S ∩ A) ∨ (v ∉ (S ∩ A) ∧ ((S ∩ A).filter (G.Adj v)).card ≤ 1)) := by
    intro S
    have hfilt : S.filter (G.Adj v) = (S ∩ A).filter (G.Adj v) := by
      ext x
      simp only [mem_filter, mem_inter, A, mem_insert, G.mem_neighborFinset]
      constructor
      · intro ⟨hxS, hadj⟩; exact ⟨⟨hxS, Or.inr hadj⟩, hadj⟩
      · intro ⟨⟨hxS, _⟩, hadj⟩; exact ⟨hxS, hadj⟩
    have hv_iff : v ∈ S ↔ v ∈ S ∩ A := by simp [mem_inter, A]
    unfold bernRepair
    simp only [mem_union, mem_filter, mem_univ, true_and, hfilt, hv_iff]
  have hrew : (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S) =
      (univ : Finset V).powerset.filter
        (fun S => v ∈ (S ∩ A) ∨ (v ∉ (S ∩ A) ∧ ((S ∩ A).filter (G.Adj v)).card ≤ 1)) := by
    ext S; simp only [mem_filter, hcond S]
  rw [hrew, sum_w1k_restrict k hk1 A
    (fun T => v ∈ T ∨ (v ∉ T ∧ (T.filter (G.Adj v)).card ≤ 1))]
  let P_in := A.powerset.filter (fun T => v ∈ T)
  let P_0 := A.powerset.filter (fun T => v ∉ T ∧ (T.filter (G.Adj v)).card = 0)
  let P_1 := A.powerset.filter (fun T => v ∉ T ∧ (T.filter (G.Adj v)).card = 1)
  have hpart : A.powerset.filter (fun T => v ∈ T ∨ (v ∉ T ∧ (T.filter (G.Adj v)).card ≤ 1)) =
      P_in ∪ (P_0 ∪ P_1) := by
    ext T
    simp only [P_in, P_0, P_1, mem_union, mem_filter]
    constructor
    · rintro ⟨hT, h | ⟨hn, hc⟩⟩
      · exact Or.inl ⟨hT, h⟩
      · by_cases h0 : (T.filter (G.Adj v)).card = 0
        · exact Or.inr (Or.inl ⟨hT, hn, h0⟩)
        · exact Or.inr (Or.inr ⟨hT, hn, by omega⟩)
    · rintro (⟨hT, h⟩ | ⟨hT, hn, hc⟩ | ⟨hT, hn, hc⟩)
      · exact ⟨hT, Or.inl h⟩
      · exact ⟨hT, Or.inr ⟨hn, by omega⟩⟩
      · exact ⟨hT, Or.inr ⟨hn, by omega⟩⟩
  have hd_in : Disjoint P_in (P_0 ∪ P_1) := by
    rw [Finset.disjoint_left]; intro T h1 h2
    have := (mem_filter.mp h1).2
    rcases mem_union.mp h2 with h | h <;> exact (mem_filter.mp h).2.1 this
  have hd_01 : Disjoint P_0 P_1 := by
    rw [Finset.disjoint_left]; intro T h1 h2
    have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.2; omega
  have hsum_in : ∑ T ∈ P_in, w1k k A T = k ^ G.degree v := by
    have hpow_deg : ∑ T ∈ (G.neighborFinset v).powerset, w1k k (G.neighborFinset v) T = k ^ G.degree v := by
      rw [sum_w1k_powerset k hk1, G.card_neighborFinset_eq_degree]
    rw [← hpow_deg]
    apply sum_bij (fun T _ => T.erase v)
    · intro T hT
      have hTA := mem_powerset.mp (mem_filter.mp hT).1
      exact mem_powerset.mpr (fun x hx => by
        have := hTA (mem_of_mem_erase hx)
        rcases mem_insert.mp this with rfl | hN
        · exact absurd rfl (ne_of_mem_erase hx)
        · exact hN)
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1 := (mem_filter.mp hT₁).2; have h2 := (mem_filter.mp hT₂).2
      have := congr_arg (insert v) heq
      simpa [insert_erase h1, insert_erase h2] using this
    · intro U hU
      refine ⟨insert v U, mem_filter.mpr ⟨mem_powerset.mpr
        (insert_subset_insert v (mem_powerset.mp hU)), mem_insert_self v U⟩, ?_⟩
      exact erase_insert (fun hvU => hvN (mem_powerset.mp hU hvU))
    · intro T hT
      have hvT := (mem_filter.mp hT).2
      simp only [w1k, hA_card, G.card_neighborFinset_eq_degree]
      have hce : (T.erase v).card + 1 = T.card := card_erase_add_one hvT
      have hsub : G.degree v + 1 - T.card = G.degree v - (T.erase v).card := by omega
      rw [hsub]
  have hP0_eq : P_0 = {∅} := by
    ext T; simp only [P_0, mem_filter, mem_powerset, mem_singleton]
    constructor
    · intro ⟨hTA, hvT, hcard0⟩
      rw [card_eq_zero, filter_eq_empty_iff] at hcard0
      ext x; simp only [notMem_empty, iff_false]
      intro hxT
      rcases mem_insert.mp (hTA hxT) with rfl | hN
      · exact hvT hxT
      · exact hcard0 hxT ((G.mem_neighborFinset v x).mp hN)
    · rintro rfl; simp
  have hsum_0 : ∑ T ∈ P_0, w1k k A T = (k - 1) * (k - 1) ^ G.degree v := by
    rw [hP0_eq, sum_singleton]
    simp only [w1k, card_empty, hA_card, Nat.sub_zero, pow_succ]
    ring
  have hP1_eq : P_1 = (G.neighborFinset v).image (fun u => {u}) := by
    ext T; simp only [P_1, mem_filter, mem_powerset, mem_image, G.mem_neighborFinset]
    constructor
    · intro ⟨hTA, hvT, hcard1⟩
      obtain ⟨u, hu_eq⟩ := card_eq_one.mp hcard1
      have huT : u ∈ T := (mem_filter.mp (hu_eq ▸ mem_singleton_self u)).1
      have huv : G.Adj v u := (mem_filter.mp (hu_eq ▸ mem_singleton_self u)).2
      refine ⟨u, huv, ?_⟩
      ext x; simp only [mem_singleton]
      constructor
      · rintro rfl; exact huT
      · intro hx
        have hx_in : x ∈ T.filter (G.Adj v) := mem_filter.mpr ⟨hx,
          by rcases mem_insert.mp (hTA hx) with rfl | hN
             · exact absurd hx hvT
             · exact (G.mem_neighborFinset v x).mp hN⟩
        exact mem_singleton.mp (hu_eq ▸ hx_in)
    · rintro ⟨u, huv, rfl⟩
      refine ⟨fun x hx => by
        rw [mem_singleton.mp hx]; exact mem_insert_of_mem ((G.mem_neighborFinset v u).mpr huv),
        fun h => G.loopless.irrefl v (mem_singleton.mp h ▸ huv), ?_⟩
      have hf : ({u} : Finset V).filter (G.Adj v) = {u} := by
        ext x; simp only [mem_filter, mem_singleton, and_iff_left_iff_imp]
        rintro rfl; exact huv
      rw [hf, card_singleton]
  have hsum_1 : ∑ T ∈ P_1, w1k k A T = G.degree v * (k - 1) ^ G.degree v := by
    rw [hP1_eq, sum_image (fun _ _ _ _ h => singleton_injective h)]
    have hconst : ∀ u ∈ G.neighborFinset v, w1k k A {u} = (k - 1) ^ G.degree v := by
      intro u _
      simp only [w1k, card_singleton, hA_card]
      have hsub : G.degree v + 1 - 1 = G.degree v := by omega
      rw [hsub]
    calc ∑ u ∈ G.neighborFinset v, w1k k A {u}
        = ∑ _u ∈ G.neighborFinset v, ((k - 1) ^ G.degree v) := sum_congr rfl hconst
      _ = (G.neighborFinset v).card * ((k - 1) ^ G.degree v) := by rw [sum_const, smul_eq_mul]
      _ = G.degree v * (k - 1) ^ G.degree v := by rw [G.card_neighborFinset_eq_degree]
  rw [hpart, sum_union hd_in, sum_union hd_01, hsum_in, hsum_0, hsum_1]
  have hcompl : G.degree v + 1 + (univ \ A).card = Fintype.card V := by
    rw [← hA_card]
    have := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ] at this
    omega
  rw [← hcompl, pow_add, pow_succ]
  unfold bernTail1k
  push_cast
  rw [hkm1]
  have hp1 : (k : ℚ) ^ G.degree v ≠ 0 := by positivity
  have hp2 : (k : ℚ) ^ (univ \ A).card ≠ 0 := by positivity
  rw [div_pow]
  field_simp [hk0, hp1, hp2]
  ring

/-- Trivial upper bound `w(v) / k^n ≤ 1` for every vertex `v : V`. -/
lemma vertex_weight1k_div_le_one (k : ℕ) (hk : 1 ≤ k) (v : V) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
      (k : ℚ) ^ Fintype.card V ≤ 1 := by
  have hpos : (0 : ℚ) < (k : ℚ) ^ Fintype.card V := by positivity
  rw [div_le_one hpos]
  have hle : ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S ≤
      ∑ S ∈ (univ : Finset V).powerset, w1k k univ S :=
    sum_le_sum_of_subset (filter_subset _ _)
  rw [sum_w1k_powerset k hk, card_univ] at hle
  exact_mod_cast hle

theorem universal_p1k_gamma2_bound (k : ℕ) (hk : 2 ≤ k) :
    k ^ 3 * gamma2 G ≤
      k ^ 2 * Fintype.card V + (2 * k + 1) * (k - 1) ^ 3 * maxDegMult G +
        (k - 1) * k ^ 2 * lowDegCount G := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
  have hpos : (0 : ℚ) < (k : ℚ) ^ Fintype.card V := by positivity
  have hgamma_le_sum :
      (gamma2 G : ℚ) ≤
        ∑ v : V,
          ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
            (k : ℚ) ^ Fintype.card V := by
    rw [← sum_div, le_div_iff₀ hpos]
    have hnat : gamma2 G * k ^ Fintype.card V ≤
        ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S := by
      have htot := sum_w1k_powerset k hk1 (univ : Finset V)
      rw [card_univ] at htot
      have hswap :
          ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S =
            ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * w1k k univ S := by
        calc ∑ v : V, ∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S
            = ∑ v : V, ∑ S ∈ (univ : Finset V).powerset,
                (if v ∈ bernRepair G S then w1k k univ S else 0) := by
              apply sum_congr rfl; intro v _; rw [sum_filter]
          _ = ∑ S ∈ (univ : Finset V).powerset,
                ∑ v : V, (if v ∈ bernRepair G S then w1k k univ S else 0) := sum_comm
          _ = ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * w1k k univ S := by
              apply sum_congr rfl; intro S _
              rw [← sum_filter]
              have hfe : (univ : Finset V).filter (fun v => v ∈ bernRepair G S) = bernRepair G S := by
                ext v; simp
              rw [hfe, sum_const, smul_eq_mul]
      rw [hswap]
      calc gamma2 G * k ^ Fintype.card V
          = gamma2 G * ∑ S ∈ (univ : Finset V).powerset, w1k k univ S := by rw [htot]
        _ = ∑ S ∈ (univ : Finset V).powerset, gamma2 G * w1k k univ S := by rw [mul_sum]
        _ ≤ ∑ S ∈ (univ : Finset V).powerset, (bernRepair G S).card * w1k k univ S := by
            apply sum_le_sum; intro S _
            exact Nat.mul_le_mul_right _ (gamma2_le_card G (bernRepair_isTwoDom G S))
    exact_mod_cast hnat
  let L := (univ : Finset V).filter (fun v => G.degree v ≤ 2)
  let H := (univ : Finset V).filter (fun v => 3 ≤ G.degree v)
  have hLH_disj : Disjoint L H := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hLH_union : L ∪ H = univ := by
    ext v; simp only [L, H, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact le_or_gt (G.degree v) 2
  let C_k : ℚ := (2 * (k : ℚ) + 1) * ((k : ℚ) - 1) ^ 3 / (k : ℚ) ^ 3
  have hH_sum :
      ∑ v ∈ H, bernTail1k k (G.degree v) ≤ C_k * (maxDegMult G : ℚ) := by
    let D := H.sup (fun v => G.degree v) + 1
    have hfiber :
        ∑ v ∈ H, bernTail1k k (G.degree v) =
          ∑ d ∈ Ico 3 D, ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTail1k k d := by
      have hmaps : ∀ v ∈ H, G.degree v ∈ Ico 3 D := by
        intro v hv
        exact mem_Ico.mpr ⟨(mem_filter.mp hv).2, Nat.lt_succ_of_le (le_sup (f := fun v => G.degree v) hv)⟩
      rw [← sum_fiberwise_of_maps_to hmaps]
      apply sum_congr rfl; intro d _
      calc ∑ v ∈ H.filter (fun v => G.degree v = d), bernTail1k k (G.degree v)
          = ∑ _v ∈ H.filter (fun v => G.degree v = d), bernTail1k k d := by
            apply sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2]
        _ = ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTail1k k d := by
            rw [sum_const, nsmul_eq_mul]
    rw [hfiber]
    calc ∑ d ∈ Ico 3 D, ((H.filter (fun v => G.degree v = d)).card : ℚ) * bernTail1k k d
        ≤ ∑ d ∈ Ico 3 D, (maxDegMult G : ℚ) * bernTail1k k d := by
          apply sum_le_sum; intro d _
          apply mul_le_mul_of_nonneg_right
          · have hsub : H.filter (fun v => G.degree v = d) ⊆
                (univ : Finset V).filter (fun v => G.degree v = d) :=
              filter_subset_filter _ (subset_univ _)
            exact_mod_cast le_trans (card_le_card hsub) (card_filter_deg_eq_le G d)
          · unfold bernTail1k
            have hk_ge2 : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
            apply mul_nonneg
            · apply div_nonneg (by linarith) (by positivity)
            · exact pow_nonneg (div_nonneg (by linarith) (by positivity)) _
      _ = (maxDegMult G : ℚ) * ∑ d ∈ Ico 3 D, bernTail1k k d := by rw [← mul_sum]
      _ ≤ (maxDegMult G : ℚ) * C_k := by
          apply mul_le_mul_of_nonneg_left (sum_bernTail1k_Ico_le k D hk) (by positivity)
      _ = C_k * (maxDegMult G : ℚ) := by ring
  have hsum_bound :
      (gamma2 G : ℚ) ≤
        (Fintype.card V : ℚ) / (k : ℚ) + C_k * (maxDegMult G : ℚ) +
          ((k : ℚ) - 1) / (k : ℚ) * (lowDegCount G : ℚ) := by
    calc (gamma2 G : ℚ)
        ≤ ∑ v ∈ L ∪ H,
            ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
              (k : ℚ) ^ Fintype.card V := by rw [hLH_union]; exact hgamma_le_sum
      _ = (∑ v ∈ L,
            ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
              (k : ℚ) ^ Fintype.card V) +
          (∑ v ∈ H,
            ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => v ∈ bernRepair G S), w1k k univ S : ℕ) : ℚ) /
              (k : ℚ) ^ Fintype.card V) := sum_union hLH_disj
      _ ≤ (∑ _v ∈ L, (1 : ℚ)) + ∑ v ∈ H, (1 / (k : ℚ) + bernTail1k k (G.degree v)) := by
          apply add_le_add
          · exact sum_le_sum (fun v _ => vertex_weight1k_div_le_one G k hk1 v)
          · apply sum_le_sum; intro v _; rw [vertex_weight1k_div_eq G k hk v]
      _ = (L.card : ℚ) + ((H.card : ℚ) / (k : ℚ) + ∑ v ∈ H, bernTail1k k (G.degree v)) := by
          rw [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
      _ ≤ (L.card : ℚ) + ((H.card : ℚ) / (k : ℚ) + C_k * (maxDegMult G : ℚ)) := by
          linarith
      _ = ((L.card : ℚ) + (H.card : ℚ)) / (k : ℚ) + C_k * (maxDegMult G : ℚ) +
            ((k : ℚ) - 1) / (k : ℚ) * (L.card : ℚ) := by
          field_simp [hk0]; ring
      _ = (Fintype.card V : ℚ) / (k : ℚ) + C_k * (maxDegMult G : ℚ) +
            ((k : ℚ) - 1) / (k : ℚ) * (lowDegCount G : ℚ) := by
          have hcard_eq : L.card + H.card = Fintype.card V := by
            rw [← card_union_of_disjoint hLH_disj, hLH_union, card_univ]
          have hL_eq : L.card = lowDegCount G := rfl
          have hcast : (L.card : ℚ) + (H.card : ℚ) = (Fintype.card V : ℚ) := by exact_mod_cast hcard_eq
          rw [hcast, hL_eq]
  have hmul : (k : ℚ) ^ 3 * (gamma2 G : ℚ) ≤
      (k : ℚ) ^ 2 * (Fintype.card V : ℚ) +
        (2 * (k : ℚ) + 1) * ((k : ℚ) - 1) ^ 3 * (maxDegMult G : ℚ) +
        ((k : ℚ) - 1) * (k : ℚ) ^ 2 * (lowDegCount G : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_bound (show (0 : ℚ) ≤ (k : ℚ) ^ 3 by positivity)
    calc (k : ℚ) ^ 3 * (gamma2 G : ℚ)
        ≤ (k : ℚ) ^ 3 * ((Fintype.card V : ℚ) / (k : ℚ) + C_k * (maxDegMult G : ℚ) +
            ((k : ℚ) - 1) / (k : ℚ) * (lowDegCount G : ℚ)) := h1
      _ = (k : ℚ) ^ 2 * (Fintype.card V : ℚ) +
            (2 * (k : ℚ) + 1) * ((k : ℚ) - 1) ^ 3 * (maxDegMult G : ℚ) +
            ((k : ℚ) - 1) * (k : ℚ) ^ 2 * (lowDegCount G : ℚ) := by
          simp only [C_k]; field_simp [hk0]
  have hq_nat : ((k ^ 3 * gamma2 G : ℕ) : ℚ) ≤
      ((k ^ 2 * Fintype.card V + (2 * k + 1) * (k - 1) ^ 3 * maxDegMult G +
          (k - 1) * k ^ 2 * lowDegCount G : ℕ) : ℚ) := by
    push_cast; rw [hkm1]; exact hmul
  exact_mod_cast hq_nat

theorem q_ge_18_a1_a2_closed (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (hq : 18 ≤ quartileDeg G)
    (ha12 : lowDegCount G = 1 ∨ lowDegCount G = 2) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  have hm := two_le_maxDegMult G hconn hn
  have hp6 := universal_p1k_gamma2_bound G 6 (by norm_num)
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  have hqs : quartileDeg G - 2 + 2 = quartileDeg G := by omega
  rcases ha12 with ha | ha <;> (rw [ha] at hp6 hub ⊢; zify [show 2 ≤ quartileDeg G by omega] at hp6 hub ⊢; nlinarith)

theorem q_ge_19_a0_closed (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (hq : 19 ≤ quartileDeg G) (ha : lowDegCount G = 0) :
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G) := by
  have hp6 := universal_p1k_gamma2_bound G 6 (by norm_num)
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha] at hp6 hub ⊢
  zify [show 2 ≤ quartileDeg G by omega] at hp6 hub ⊢
  nlinarith

theorem q16_q17_a1_mult_caps (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 1)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    (quartileDeg G = 16 → maxDegMult G ≤ 10) ∧
    (quartileDeg G = 17 → maxDegMult G ≤ 3) := by
  have hp6 := universal_p1k_gamma2_bound G 6 (by norm_num)
  rw [ha] at hp6 hfail
  constructor
  · intro hq
    have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
    rw [ha, hq] at hub; rw [hq] at hfail; nlinarith
  · intro hq
    have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
    rw [ha, hq] at hub; rw [hq] at hfail; nlinarith

theorem q13_to_q17_a2_mult_caps (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 2)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    (quartileDeg G = 13 → maxDegMult G ≤ 5) ∧
    (quartileDeg G = 14 → maxDegMult G ≤ 4) ∧
    (quartileDeg G = 15 → maxDegMult G ≤ 3) ∧
    (quartileDeg G = 16 → maxDegMult G ≤ 2) ∧
    (quartileDeg G = 17 → maxDegMult G ≤ 2) := by
  have hp5 := universal_p1k_gamma2_bound G 5 (by norm_num)
  have hp6 := universal_p1k_gamma2_bound G 6 (by norm_num)
  rw [ha] at hp5 hp6 hfail
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro hq
     have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
     rw [ha, hq] at hub; rw [hq] at hfail; nlinarith)

theorem a2_universal_mult_le_seventeen (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 2) (hq : 4 ≤ quartileDeg G)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G ≤ 17 := by
  have hp4 := universal_p1k_gamma2_bound G 4 (by norm_num)
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha] at hp4 hub hfail
  zify [show 2 ≤ quartileDeg G by omega] at hp4 hub hfail
  nlinarith

end ParametricBernoulliOneOverK

end WrittenOnTheWall.QuartileTwoDomination.Reciprocal
