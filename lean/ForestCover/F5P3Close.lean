-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

set_option maxHeartbeats 4000000
set_option linter.all false

namespace F5P3Close

namespace ForestCoverBipartiteF5P3

def p3Opp (u v : Fin 8) : Bool := (u.val % 2) != (v.val % 2)

def p3Adj (u v : Fin 8) : Bool :=
  p3Opp u v &&
  !((u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1))

def c8 (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 6 | 5 => 5 | 6 => 2 | _ => 7

theorem c8_is_cycle : ∀ i : Fin 8, p3Adj (c8 i) (c8 (i + 1)) = true := by decide
theorem c8_injective : Function.Injective c8 := by decide
theorem c8_surjective : Function.Surjective c8 := by decide

def hasBit (m : Nat) (x : Fin 8) : Bool := ((m >>> x.val) &&& 1) == 1

def maskSub (a b : Nat) : Bool := (a &&& b) == a

def pop8 (m : Nat) : Nat :=
  (if hasBit m 0 then 1 else 0) + (if hasBit m 1 then 1 else 0) +
  (if hasBit m 2 then 1 else 0) + (if hasBit m 3 then 1 else 0) +
  (if hasBit m 4 then 1 else 0) + (if hasBit m 5 then 1 else 0) +
  (if hasBit m 6 then 1 else 0) + (if hasBit m 7 then 1 else 0)

def evenPop (m : Nat) : Nat :=
  (if hasBit m 0 then 1 else 0) + (if hasBit m 2 then 1 else 0) +
  (if hasBit m 4 then 1 else 0) + (if hasBit m 6 then 1 else 0)

def oddPop (m : Nat) : Nat :=
  (if hasBit m 1 then 1 else 0) + (if hasBit m 3 then 1 else 0) +
  (if hasBit m 5 then 1 else 0) + (if hasBit m 7 then 1 else 0)

def p3GoodEdge (m1 m2 : Nat) (i : Fin 8) : Bool :=
  (hasBit m1 (c8 i) && hasBit m2 (c8 (i + 1))) ||
  (hasBit m1 (c8 (i + 1)) && hasBit m2 (c8 i))

def p3GoodMask (m1 m2 : Nat) : Nat :=
  (if p3GoodEdge m1 m2 0 then 1 else 0) + (if p3GoodEdge m1 m2 1 then 2 else 0) +
  (if p3GoodEdge m1 m2 2 then 4 else 0) + (if p3GoodEdge m1 m2 3 then 8 else 0) +
  (if p3GoodEdge m1 m2 4 then 16 else 0) + (if p3GoodEdge m1 m2 5 then 32 else 0) +
  (if p3GoodEdge m1 m2 6 then 64 else 0) + (if p3GoodEdge m1 m2 7 then 128 else 0)

def hitW1 (m : Nat) : Bool :=
  ((if hasBit m 1 then 1 else 0) + (if hasBit m 4 then 1 else 0) + (if hasBit m 6 then 1 else 0)) ≤ 1

def hitW2 (m : Nat) : Bool :=
  hasBit m 1 && !hasBit m 2 &&
  ((if hasBit m 3 then 1 else 0) + (if hasBit m 5 then 1 else 0) + (if hasBit m 7 then 1 else 0)) == 1

def hitW3 (m : Nat) : Bool :=
  hasBit m 1 && !hasBit m 0 &&
  ((if hasBit m 3 then 1 else 0) + (if hasBit m 5 then 1 else 0) + (if hasBit m 7 then 1 else 0)) == 1

def isP3Valid (m : Nat) : Bool :=
  m < 256 && 2 ≤ evenPop m && 2 ≤ oddPop m && 5 ≤ pop8 m &&
  !hitW1 m && !hitW2 m && !hitW3 m

def p3Mins28 : List Nat :=
  [31, 55, 59, 62, 79, 103, 107, 110, 121, 122, 124, 151, 155, 158,
   179, 182, 199, 203, 206, 217, 218, 220, 227, 230, 241, 242, 244, 248]

def p3Small25 : List Nat :=
  [31, 55, 59, 62, 79, 103, 107, 110, 121, 124, 151, 158,
   179, 182, 199, 203, 206, 217, 218, 220, 227, 241, 242, 244, 248]

theorem p3_valid_has_min :
    (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        let m := hi * 16 + lo
        !isP3Valid m || p3Mins28.any (fun a => maskSub a m))) = true := by
  decide

theorem p3_min_distinct_good_ge_four :
    p3Mins28.all (fun a =>
      p3Mins28.all (fun b => a == b || 4 ≤ pop8 (p3GoodMask a b))) = true := by
  decide

theorem p3_min_superset_good_ge_four :
    p3Mins28.all (fun a =>
      (List.range 8).all (fun k =>
        (((a >>> k) &&& 1) == 1) || 4 ≤ pop8 (p3GoodMask a (a ||| (1 <<< k))))) = true := by
  decide

theorem p3_diag_ge_two :
    p3Mins28.all (fun a => 2 ≤ pop8 (p3GoodMask a a)) = true := by
  decide

theorem p3_diag_two_same_part :
    p3Mins28.all (fun a =>
      !(pop8 (p3GoodMask a a) == 2) || (evenPop a ≤ 2 || oddPop a ≤ 2)) = true := by
  decide

theorem p3_diag_two_inj :
    p3Mins28.all (fun a =>
      p3Mins28.all (fun b =>
        !(pop8 (p3GoodMask a a) == 2 && pop8 (p3GoodMask b b) == 2 &&
          p3GoodMask a a == p3GoodMask b b) || a == b)) = true := by
  decide

theorem p3_diag_le_three_mem_small25 :
    p3Mins28.all (fun a => !(pop8 (p3GoodMask a a) ≤ 3) || p3Small25.contains a) = true := by
  decide

theorem p3_small25_pair_common_miss :
    p3Small25.all (fun a =>
      p3Small25.all (fun b =>
        !(pop8 (p3GoodMask a a ||| p3GoodMask b b) ≤ 3) ||
        (List.range 8).any (fun k => (((a ||| b) >>> k) &&& 1) == 0))) = true := by
  decide

theorem p3_small25_no_triple :
    p3Small25.all (fun a =>
      p3Small25.all (fun b =>
        !(a < b && pop8 (p3GoodMask a a ||| p3GoodMask b b) ≤ 3) ||
        p3Small25.all (fun c =>
          !(b < c && pop8 (p3GoodMask a a ||| p3GoodMask b b ||| p3GoodMask c c) ≤ 3)))) = true := by
  decide

lemma hasBit_eq_testBit (m : Nat) (x : Fin 8) :
    hasBit m x = m.testBit x.val := by
  simp only [hasBit, Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> x.val) % 2 with
  | zero => exact (by simp; exact h)
  | succ n =>
    have hn : n = 0 := by omega
    subst hn; exact (by simp; exact h)

lemma hasBit_or (a b : Nat) (x : Fin 8) :
    hasBit (a ||| b) x = (hasBit a x || hasBit b x) := by
  simp only [hasBit_eq_testBit, Nat.testBit_or]

lemma hasBit_one_shift (k : Nat) (x : Fin 8) :
    hasBit (1 <<< k) x = (x.val == k) := by
  rw [hasBit_eq_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : x.val = k
  · simp [h]
  · simp [h, Ne.symm h]

lemma two_pow_ge_256 {i : Nat} (hi : 8 ≤ i) : 256 ≤ 2 ^ i := by
  calc 256 = 2 ^ 8 := by decide
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi

lemma eq_of_hasBit_eq {a b : Nat} (ha : a < 256) (hb : b < 256)
    (h : ∀ x : Fin 8, hasBit a x = hasBit b x) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 8
  · have := h ⟨i, hi⟩
    simpa only [hasBit_eq_testBit] using this
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (two_pow_ge_256 (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (two_pow_ge_256 (by omega)))]

lemma isP3Valid_lt_256 {m : Nat} (hm : isP3Valid m = true) : m < 256 := by
  simp only [isP3Valid, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.1.1.1.1.1.1

lemma p3GoodMask_lt_256 (m1 m2 : Nat) : p3GoodMask m1 m2 < 256 := by
  unfold p3GoodMask
  cases p3GoodEdge m1 m2 0 <;> cases p3GoodEdge m1 m2 1 <;>
  cases p3GoodEdge m1 m2 2 <;> cases p3GoodEdge m1 m2 3 <;>
  cases p3GoodEdge m1 m2 4 <;> cases p3GoodEdge m1 m2 5 <;>
  cases p3GoodEdge m1 m2 6 <;> cases p3GoodEdge m1 m2 7 <;> decide

lemma maskSub_iff_hasBit (a b : Nat) (ha : a < 256) (hb : b < 256) :
    maskSub a b = true ↔ ∀ x : Fin 8, hasBit a x = true → hasBit b x = true := by
  constructor
  · intro h x hx
    simp only [maskSub, beq_iff_eq] at h
    have htb : (a &&& b).testBit x.val = a.testBit x.val := congrArg (fun n => n.testBit x.val) h
    rw [Nat.testBit_and] at htb
    rw [hasBit_eq_testBit] at hx ⊢
    rw [hx] at htb
    simpa using htb
  · intro h
    simp only [maskSub, beq_iff_eq]
    apply eq_of_hasBit_eq (lt_of_le_of_lt Nat.and_le_left ha) ha
    intro x
    rw [hasBit_eq_testBit, hasBit_eq_testBit, Nat.testBit_and]
    cases hax : a.testBit x.val
    · simp
    · have hbx : b.testBit x.val = true := by
        rw [← hasBit_eq_testBit]
        exact h x (by rwa [hasBit_eq_testBit])
      simp [hbx]

lemma pop8_mono {a b : Nat} (h : ∀ x : Fin 8, hasBit a x = true → hasBit b x = true) :
    pop8 a ≤ pop8 b := by
  have step : ∀ x : Fin 8, (if hasBit a x then 1 else 0) ≤ (if hasBit b x then 1 else 0) := fun x => by
    cases ha : hasBit a x
    · simp
    · simp [h x ha]
  have h0 := step 0; have h1 := step 1; have h2 := step 2; have h3 := step 3
  have h4 := step 4; have h5 := step 5; have h6 := step 6; have h7 := step 7
  unfold pop8; omega

lemma pop8_strict_mono {a b : Nat}
    (h : ∀ x : Fin 8, hasBit a x = true → hasBit b x = true)
    {x0 : Fin 8} (ha0 : hasBit a x0 = false) (hb0 : hasBit b x0 = true) :
    pop8 a + 1 ≤ pop8 b := by
  have step : ∀ x : Fin 8,
      (if hasBit a x then 1 else 0) + (if x = x0 then 1 else 0) ≤ (if hasBit b x then 1 else 0) :=
    fun x => by
      by_cases hx : x = x0
      · subst hx; simp [ha0, hb0]
      · simp only [hx, ↓reduceIte, add_zero]
        cases ha : hasBit a x
        · simp
        · simp [h x ha]
  have h0 := step 0; have h1 := step 1; have h2 := step 2; have h3 := step 3
  have h4 := step 4; have h5 := step 5; have h6 := step 6; have h7 := step 7
  have hsum :
      (if (0 : Fin 8) = x0 then 1 else 0) + (if (1 : Fin 8) = x0 then 1 else 0) +
      (if (2 : Fin 8) = x0 then 1 else 0) + (if (3 : Fin 8) = x0 then 1 else 0) +
      (if (4 : Fin 8) = x0 then 1 else 0) + (if (5 : Fin 8) = x0 then 1 else 0) +
      (if (6 : Fin 8) = x0 then 1 else 0) + (if (7 : Fin 8) = x0 then 1 else 0) = 1 := by
    fin_cases x0 <;> decide
  unfold pop8; omega

lemma hasBit_p3GoodMask (m1 m2 : Nat) (i : Fin 8) :
    hasBit (p3GoodMask m1 m2) i = p3GoodEdge m1 m2 i := by
  fin_cases i <;>
    simp [hasBit, p3GoodMask] <;>
    cases p3GoodEdge m1 m2 0 <;> cases p3GoodEdge m1 m2 1 <;>
    cases p3GoodEdge m1 m2 2 <;> cases p3GoodEdge m1 m2 3 <;>
    cases p3GoodEdge m1 m2 4 <;> cases p3GoodEdge m1 m2 5 <;>
    cases p3GoodEdge m1 m2 6 <;> cases p3GoodEdge m1 m2 7 <;> rfl

lemma p3GoodMask_mono {a1 a2 b1 b2 : Nat}
    (h1 : ∀ x : Fin 8, hasBit a1 x = true → hasBit b1 x = true)
    (h2 : ∀ x : Fin 8, hasBit a2 x = true → hasBit b2 x = true) :
    ∀ i : Fin 8, hasBit (p3GoodMask a1 a2) i = true → hasBit (p3GoodMask b1 b2) i = true := by
  intro i hi
  rw [hasBit_p3GoodMask] at hi ⊢
  simp only [p3GoodEdge, Bool.or_eq_true, Bool.and_eq_true] at hi ⊢
  rcases hi with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨h1 _ ha, h2 _ hb⟩
  · exact Or.inr ⟨h1 _ ha, h2 _ hb⟩

lemma p3GoodMask_comm (m1 m2 : Nat) : p3GoodMask m1 m2 = p3GoodMask m2 m1 := by
  apply eq_of_hasBit_eq (p3GoodMask_lt_256 m1 m2) (p3GoodMask_lt_256 m2 m1)
  intro i
  rw [hasBit_p3GoodMask, hasBit_p3GoodMask]
  simp [p3GoodEdge, Bool.and_comm, Bool.or_comm]

theorem p3_valid_has_min_forall {m : Nat} (hm : isP3Valid m = true) :
    ∃ a ∈ p3Mins28, maskSub a m = true := by
  have hm_lt : m < 256 := isP3Valid_lt_256 hm
  have h1 := List.all_eq_true.mp p3_valid_has_min (m / 16) (List.mem_range.mpr (by omega))
  have h2 := List.all_eq_true.mp h1 (m % 16) (List.mem_range.mpr (by omega))
  have hdiv : m / 16 * 16 + m % 16 = m := by omega
  simp only [hdiv, hm, Bool.not_true, Bool.false_or, List.any_eq_true] at h2
  exact h2

lemma p3Mins28_lt_256 {a : Nat} (ha : a ∈ p3Mins28) : a < 256 := by
  have h : p3Mins28.all (fun x => x < 256) = true := by decide
  simpa using List.all_eq_true.mp h a ha

lemma exists_bit_diff_of_sub_ne {a m : Nat} (ha : a < 256) (hm : m < 256)
    (hsub : ∀ x : Fin 8, hasBit a x = true → hasBit m x = true) (hne : m ≠ a) :
    ∃ x : Fin 8, hasBit a x = false ∧ hasBit m x = true := by
  by_contra hall; push Not at hall
  apply hne
  apply eq_of_hasBit_eq hm ha
  intro x
  cases hax : hasBit a x
  · cases hmx : hasBit m x
    · rfl
    · exact absurd hmx (by simpa using hall x hax)
  · rw [hsub x hax]

lemma four_le_good_of_superset {a m1 m2 : Nat} (ha : a ∈ p3Mins28)
    (h1 : ∀ x : Fin 8, hasBit a x = true → hasBit m1 x = true)
    (h2 : ∀ x : Fin 8, hasBit a x = true → hasBit m2 x = true)
    {x : Fin 8} (hx0 : hasBit a x = false) (hxm : hasBit m2 x = true) :
    4 ≤ pop8 (p3GoodMask m1 m2) := by
  have hsup := List.all_eq_true.mp (List.all_eq_true.mp p3_min_superset_good_ge_four a ha)
    x.val (List.mem_range.mpr x.isLt)
  have hx_bit : ((a >>> x.val) &&& 1 == 1) = false := hx0
  have h4 : 4 ≤ pop8 (p3GoodMask a (a ||| (1 <<< x.val))) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hsup
    refine hsup.resolve_left ?_
    intro h1eq
    rw [h1eq] at hx_bit
    exact Bool.noConfusion hx_bit
  exact le_trans h4 (pop8_mono (p3GoodMask_mono h1 (fun y hy => by
    rw [hasBit_or, Bool.or_eq_true] at hy
    rcases hy with hya | hyx
    · exact h2 y hya
    · rw [hasBit_one_shift, beq_iff_eq] at hyx
      exact (Fin.ext hyx : y = x) ▸ hxm)))

theorem p3_good_ge_four_of_ne {m1 m2 : Nat}
    (h1 : isP3Valid m1 = true) (h2 : isP3Valid m2 = true) (hne : m1 ≠ m2) :
    4 ≤ pop8 (p3GoodMask m1 m2) := by
  have hm1_lt := isP3Valid_lt_256 h1
  have hm2_lt := isP3Valid_lt_256 h2
  obtain ⟨a, ha, hsub_a⟩ := p3_valid_has_min_forall h1
  obtain ⟨b, hb, hsub_b⟩ := p3_valid_has_min_forall h2
  have ha_sub := (maskSub_iff_hasBit a m1 (p3Mins28_lt_256 ha) hm1_lt).mp hsub_a
  have hb_sub := (maskSub_iff_hasBit b m2 (p3Mins28_lt_256 hb) hm2_lt).mp hsub_b
  by_cases hab : a = b
  · subst hab
    by_cases h1a : m1 = a
    · obtain ⟨x, hx0, hxm⟩ := exists_bit_diff_of_sub_ne (p3Mins28_lt_256 ha) hm2_lt hb_sub (by intro h; exact hne (h1a.trans h.symm))
      exact four_le_good_of_superset ha ha_sub hb_sub hx0 hxm
    · obtain ⟨x, hx0, hxm⟩ := exists_bit_diff_of_sub_ne (p3Mins28_lt_256 ha) hm1_lt ha_sub h1a
      rw [p3GoodMask_comm]
      exact four_le_good_of_superset ha hb_sub ha_sub hx0 hxm
  · have h4 := List.all_eq_true.mp (List.all_eq_true.mp p3_min_distinct_good_ge_four a ha) b hb
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h4
    exact le_trans (h4.resolve_left hab) (pop8_mono (p3GoodMask_mono ha_sub hb_sub))

theorem p3_diag_le_three_mem_small25_of_valid {m : Nat}
    (hm : isP3Valid m = true) (hle : pop8 (p3GoodMask m m) ≤ 3) :
    m ∈ p3Small25 := by
  have hm_lt := isP3Valid_lt_256 hm
  obtain ⟨a, ha, hsub_a⟩ := p3_valid_has_min_forall hm
  have ha_sub := (maskSub_iff_hasBit a m (p3Mins28_lt_256 ha) hm_lt).mp hsub_a
  have hma : m = a := by
    by_contra hne
    obtain ⟨x, hx0, hxm⟩ := exists_bit_diff_of_sub_ne (p3Mins28_lt_256 ha) hm_lt ha_sub hne
    have hge4 := four_le_good_of_superset ha ha_sub ha_sub hx0 hxm
    omega
  subst hma
  have hmem := List.all_eq_true.mp p3_diag_le_three_mem_small25 m ha
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.contains_eq_mem, decide_eq_true_eq] at hmem
  exact hmem.resolve_left (not_not.mpr hle)

theorem p3_valid_good_ge_two {m1 m2 : Nat}
    (h1 : isP3Valid m1 = true) (h2 : isP3Valid m2 = true) :
    2 ≤ pop8 (p3GoodMask m1 m2) := by
  by_cases hne : m1 = m2
  · subst hne
    by_cases hle : pop8 (p3GoodMask m1 m1) ≤ 3
    · have hmem := p3_diag_le_three_mem_small25_of_valid h1 hle
      have hmin : m1 ∈ p3Mins28 := by
        have hsub : p3Small25.all (fun x => p3Mins28.contains x) = true := by decide
        simpa [List.contains_eq_mem] using List.all_eq_true.mp hsub m1 hmem
      simpa using List.all_eq_true.mp p3_diag_ge_two m1 hmin
    · omega
  · exact le_trans (by decide : 2 ≤ 4) (p3_good_ge_four_of_ne h1 h2 hne)

theorem p3_valid_hall3_collapse {m1 n1 m2 n2 : Nat}
    (h1 : isP3Valid m1 = true) (hn1 : isP3Valid n1 = true)
    (h2 : isP3Valid m2 = true) (hn2 : isP3Valid n2 = true)
    (hle : pop8 (p3GoodMask m1 n1 ||| p3GoodMask m2 n2) ≤ 2) :
    m1 = n1 ∧ m2 = n2 ∧ m1 = m2 ∧ (evenPop m1 ≤ 2 ∨ oddPop m1 ≤ 2) := by
  have h1le : pop8 (p3GoodMask m1 n1) ≤ 2 :=
    le_trans (pop8_mono (fun x hx => by rw [hasBit_or, hx]; rfl)) hle
  have h2le : pop8 (p3GoodMask m2 n2) ≤ 2 :=
    le_trans (pop8_mono (fun x hx => by rw [hasBit_or, hx]; simp)) hle
  have heq1 : m1 = n1 := by
    by_contra hne; have := p3_good_ge_four_of_ne h1 hn1 hne; omega
  have heq2 : m2 = n2 := by
    by_contra hne; have := p3_good_ge_four_of_ne h2 hn2 hne; omega
  subst heq1 heq2
  have h1eq2 : pop8 (p3GoodMask m1 m1) = 2 :=
    le_antisymm h1le (p3_valid_good_ge_two h1 h1)
  have h2eq2 : pop8 (p3GoodMask m2 m2) = 2 :=
    le_antisymm h2le (p3_valid_good_ge_two h2 h2)
  have hgm_eq : p3GoodMask m1 m1 = p3GoodMask m2 m2 := by
    apply eq_of_hasBit_eq (p3GoodMask_lt_256 m1 m1) (p3GoodMask_lt_256 m2 m2)
    intro x
    cases h1x : hasBit (p3GoodMask m1 m1) x <;> cases h2x : hasBit (p3GoodMask m2 m2) x
    · rfl
    · have := pop8_strict_mono (a := p3GoodMask m1 m1) (b := p3GoodMask m1 m1 ||| p3GoodMask m2 m2)
        (fun y hy => by rw [hasBit_or, hy]; rfl) h1x (by rw [hasBit_or, h2x]; simp)
      omega
    · have := pop8_strict_mono (a := p3GoodMask m2 m2) (b := p3GoodMask m1 m1 ||| p3GoodMask m2 m2)
        (fun y hy => by rw [hasBit_or, hy]; simp) h2x (by rw [hasBit_or, h1x]; rfl)
      omega
    · rfl
  have hm1_min : m1 ∈ p3Mins28 := by
    have hmem := p3_diag_le_three_mem_small25_of_valid h1 (by omega)
    have hsub : p3Small25.all (fun x => p3Mins28.contains x) = true := by decide
    simpa [List.contains_eq_mem] using List.all_eq_true.mp hsub m1 hmem
  have hm2_min : m2 ∈ p3Mins28 := by
    have hmem := p3_diag_le_three_mem_small25_of_valid h2 (by omega)
    have hsub : p3Small25.all (fun x => p3Mins28.contains x) = true := by decide
    simpa [List.contains_eq_mem] using List.all_eq_true.mp hsub m2 hmem
  have h1eq2_m : m1 = m2 := by
    have hinj := List.all_eq_true.mp (List.all_eq_true.mp p3_diag_two_inj m1 hm1_min) m2 hm2_min
    simpa [h1eq2, h2eq2, hgm_eq] using hinj
  have hsame := List.all_eq_true.mp p3_diag_two_same_part m1 hm1_min
  simp only [h1eq2, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    decide_eq_true_eq] at hsame
  exact ⟨rfl, rfl, h1eq2_m, hsame⟩

theorem p3_valid_hall4_common_miss
    {m1 n1 m2 n2 m3 n3 m4 n4 : Nat}
    (h1 : isP3Valid m1 = true) (hn1 : isP3Valid n1 = true)
    (h2 : isP3Valid m2 = true) (hn2 : isP3Valid n2 = true)
    (h3 : isP3Valid m3 = true) (hn3 : isP3Valid n3 = true)
    (h4 : isP3Valid m4 = true) (hn4 : isP3Valid n4 = true)
    (hle : pop8 (p3GoodMask m1 n1 ||| p3GoodMask m2 n2 ||| p3GoodMask m3 n3 ||| p3GoodMask m4 n4) ≤ 3) :
    ∃ x : Fin 8, hasBit m1 x = false ∧ hasBit m2 x = false ∧
      hasBit m3 x = false ∧ hasBit m4 x = false := by
  have sub_le : ∀ {a b : Nat}, (∀ x : Fin 8, hasBit a x = true → hasBit b x = true) →
      pop8 b ≤ 3 → pop8 a ≤ 3 := fun h hb => le_trans (pop8_mono h) hb
  have h1le : pop8 (p3GoodMask m1 n1) ≤ 3 :=
    sub_le (fun x hx => by simp [hasBit_or, hx]) hle
  have h2le : pop8 (p3GoodMask m2 n2) ≤ 3 :=
    sub_le (fun x hx => by simp [hasBit_or, hx]) hle
  have h3le : pop8 (p3GoodMask m3 n3) ≤ 3 :=
    sub_le (fun x hx => by simp [hasBit_or, hx]) hle
  have h4le : pop8 (p3GoodMask m4 n4) ≤ 3 :=
    sub_le (fun x hx => by simp [hasBit_or, hx]) hle
  have he1 : m1 = n1 := by by_contra h; have := p3_good_ge_four_of_ne h1 hn1 h; omega
  have he2 : m2 = n2 := by by_contra h; have := p3_good_ge_four_of_ne h2 hn2 h; omega
  have he3 : m3 = n3 := by by_contra h; have := p3_good_ge_four_of_ne h3 hn3 h; omega
  have he4 : m4 = n4 := by by_contra h; have := p3_good_ge_four_of_ne h4 hn4 h; omega
  subst he1 he2 he3 he4
  have hm1 := p3_diag_le_three_mem_small25_of_valid h1 h1le
  have hm2 := p3_diag_le_three_mem_small25_of_valid h2 h2le
  have hm3 := p3_diag_le_three_mem_small25_of_valid h3 h3le
  have hm4 := p3_diag_le_three_mem_small25_of_valid h4 h4le
  have hpair : ∀ a b : Nat, a ∈ p3Small25 → b ∈ p3Small25 →
      pop8 (p3GoodMask a a ||| p3GoodMask b b) ≤ 3 →
      ∃ x : Fin 8, hasBit a x = false ∧ hasBit b x = false := by
    intro a b ha hb hpu
    have h := List.all_eq_true.mp (List.all_eq_true.mp p3_small25_pair_common_miss a ha) b hb
    simp only [hpu, decide_true, Bool.not_true, Bool.false_or, List.any_eq_true,
      List.mem_range, beq_iff_eq] at h
    obtain ⟨k, hk, hzero⟩ := h
    have hbit0 : hasBit (a ||| b) ⟨k, hk⟩ = false := by
      simp [hasBit, hzero]
    rw [hasBit_or, Bool.or_eq_false_iff] at hbit0
    exact ⟨⟨k, hk⟩, hbit0.1, hbit0.2⟩
  have hno3 : ∀ a b c : Nat, a ∈ p3Small25 → b ∈ p3Small25 → c ∈ p3Small25 →
      pop8 (p3GoodMask a a ||| p3GoodMask b b ||| p3GoodMask c c) ≤ 3 →
      a = b ∨ a = c ∨ b = c := by
    intro a b c ha hb hc h3u
    by_contra hne; push Not at hne
    obtain ⟨hab, hac, hbc⟩ := hne
    have hsort : ∀ x y z : Nat, x ∈ p3Small25 → y ∈ p3Small25 → z ∈ p3Small25 →
        x < y → y < z → pop8 (p3GoodMask x x ||| p3GoodMask y y ||| p3GoodMask z z) ≤ 3 → False := by
      intro x y z hx hy hz hxy hyz hxyz
      have hxy_le : pop8 (p3GoodMask x x ||| p3GoodMask y y) ≤ 3 :=
        sub_le (fun i hi => by simp [hasBit_or, hi]) hxyz
      have h := List.all_eq_true.mp (List.all_eq_true.mp p3_small25_no_triple x hx) y hy
      simp only [hxy, hxy_le, decide_true, Bool.and_self, Bool.not_true, Bool.false_or] at h
      have hc' := List.all_eq_true.mp h z hz
      simp only [hyz, hxyz, decide_true, Bool.and_self, Bool.not_true] at hc'
      contradiction
    rcases lt_or_gt_of_ne hab with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
    · exact hsort a b c ha hb hc h1 h3 h3u
    · exact hsort a c b ha hc hb h2 h3 (by convert h3u using 2; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]; cases (p3GoodMask a a).testBit k <;> cases (p3GoodMask b b).testBit k <;> cases (p3GoodMask c c).testBit k <;> rfl)
    · exact absurd (lt_trans h1 h3) (not_lt.mpr (le_of_lt h2))
    · exact hsort c a b hc ha hb h2 h1 (by convert h3u using 2; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]; cases (p3GoodMask a a).testBit k <;> cases (p3GoodMask b b).testBit k <;> cases (p3GoodMask c c).testBit k <;> rfl)
    · exact hsort b a c hb ha hc h1 h2 (by convert h3u using 2; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]; cases (p3GoodMask a a).testBit k <;> cases (p3GoodMask b b).testBit k <;> cases (p3GoodMask c c).testBit k <;> rfl)
    · exact absurd (lt_trans h3 h1) (not_lt.mpr (le_of_lt h2))
    · exact hsort b c a hb hc ha h3 h2 (by convert h3u using 2; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]; cases (p3GoodMask a a).testBit k <;> cases (p3GoodMask b b).testBit k <;> cases (p3GoodMask c c).testBit k <;> rfl)
    · exact hsort c b a hc hb ha h3 h1 (by convert h3u using 2; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]; cases (p3GoodMask a a).testBit k <;> cases (p3GoodMask b b).testBit k <;> cases (p3GoodMask c c).testBit k <;> rfl)
  have h123 : m1 = m2 ∨ m1 = m3 ∨ m2 = m3 :=
    hno3 m1 m2 m3 hm1 hm2 hm3 (sub_le (fun i hi => by
      simp only [hasBit_or, Bool.or_eq_true] at hi ⊢; exact Or.inl hi) hle)
  have h124 : m1 = m2 ∨ m1 = m4 ∨ m2 = m4 :=
    hno3 m1 m2 m4 hm1 hm2 hm4 (sub_le (fun i hi => by
      simp only [hasBit_or, Bool.or_eq_true] at hi ⊢
      rcases hi with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h) hle)
  have h134 : m1 = m3 ∨ m1 = m4 ∨ m3 = m4 :=
    hno3 m1 m3 m4 hm1 hm3 hm4 (sub_le (fun i hi => by
      simp only [hasBit_or, Bool.or_eq_true] at hi ⊢
      rcases hi with (h | h) | h
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h) hle)
  have hred : ∃ a b : Nat, a ∈ p3Small25 ∧ b ∈ p3Small25 ∧
      pop8 (p3GoodMask a a ||| p3GoodMask b b) ≤ 3 ∧
      (m1 = a ∨ m1 = b) ∧ (m2 = a ∨ m2 = b) ∧ (m3 = a ∨ m3 = b) ∧ (m4 = a ∨ m4 = b) := by
    by_cases h12 : m1 = m2
    · by_cases h13 : m1 = m3
      · exact ⟨m1, m4, hm1, hm4, sub_le (fun i hi => by
          simp only [hasBit_or, Bool.or_eq_true] at hi ⊢
          rcases hi with h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inr h) hle,
          Or.inl rfl, Or.inl h12.symm, Or.inl h13.symm, Or.inr rfl⟩
      · refine ⟨m1, m3, hm1, hm3, sub_le (fun i hi => by
          simp only [hasBit_or, Bool.or_eq_true] at hi ⊢
          rcases hi with h | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inr h)) hle,
          Or.inl rfl, Or.inl h12.symm, Or.inr rfl, ?_⟩
        rcases h134 with h | h | h
        · exact absurd h h13
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    · refine ⟨m1, m2, hm1, hm2, sub_le (fun i hi => by
        simp only [hasBit_or, Bool.or_eq_true] at hi ⊢
        exact Or.inl (Or.inl hi)) hle,
        Or.inl rfl, Or.inr rfl, ?_, ?_⟩
      · rcases h123 with h | h | h
        · exact absurd h h12
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rcases h124 with h | h | h
        · exact absurd h h12
        · exact Or.inl h.symm
        · exact Or.inr h.symm
  obtain ⟨a, b, ha, hb, hpu, hm1ab, hm2ab, hm3ab, hm4ab⟩ := hred
  obtain ⟨x, hax, hbx⟩ := hpair a b ha hb hpu
  exact ⟨x,
    by rcases hm1ab with rfl | rfl <;> assumption,
    by rcases hm2ab with rfl | rfl <;> assumption,
    by rcases hm3ab with rfl | rfl <;> assumption,
    by rcases hm4ab with rfl | rfl <;> assumption⟩

end ForestCoverBipartiteF5P3

namespace ForestCoverBipartiteF5P3Graph

open ForestCoverBipartiteF5P3 SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def IsP3Copy (f : Fin 8 → V) : Prop :=
  Function.Injective f ∧ ∀ i j : Fin 8, G.Adj (f i) (f j) ↔ p3Adj i j = true

def p3Mask (f : Fin 8 → V) (v : V) : Nat :=
  (if G.Adj v (f 0) then 1 else 0) + (if G.Adj v (f 1) then 2 else 0) +
  (if G.Adj v (f 2) then 4 else 0) + (if G.Adj v (f 3) then 8 else 0) +
  (if G.Adj v (f 4) then 16 else 0) + (if G.Adj v (f 5) then 32 else 0) +
  (if G.Adj v (f 6) then 64 else 0) + (if G.Adj v (f 7) then 128 else 0)

lemma p3Mask_lt_256 (f : Fin 8 → V) (v : V) : p3Mask G f v < 256 := by
  unfold p3Mask
  split_ifs <;> omega

lemma hasBit_p3Mask_eq_true (f : Fin 8 → V) (v : V) (i : Fin 8) :
    hasBit (p3Mask G f v) i = true ↔ G.Adj v (f i) := by
  have hb : ∀ (a b c d e g h k : Nat),
      a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 → e ≤ 1 → g ≤ 1 → h ≤ 1 → k ≤ 1 →
      ∀ i : Fin 8,
        ((a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * g + 64 * h + 128 * k) >>> i.val) &&& 1 =
        (match i.val with
         | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g | 6 => h | _ => k) := by
    intro a b c d e g h k ha hb hc hd he hg hh hk i
    have hlt : a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ g ≤ 1 ∧ h ≤ 1 ∧ k ≤ 1 :=
      ⟨ha, hb, hc, hd, he, hg, hh, hk⟩
    fin_cases i <;> simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] <;> omega
  have hval := hb
    (if G.Adj v (f 0) then 1 else 0) (if G.Adj v (f 1) then 1 else 0)
    (if G.Adj v (f 2) then 1 else 0) (if G.Adj v (f 3) then 1 else 0)
    (if G.Adj v (f 4) then 1 else 0) (if G.Adj v (f 5) then 1 else 0)
    (if G.Adj v (f 6) then 1 else 0) (if G.Adj v (f 7) then 1 else 0)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) i
  have hmask : p3Mask G f v =
      (if G.Adj v (f 0) then 1 else 0) + 2 * (if G.Adj v (f 1) then 1 else 0) +
      4 * (if G.Adj v (f 2) then 1 else 0) + 8 * (if G.Adj v (f 3) then 1 else 0) +
      16 * (if G.Adj v (f 4) then 1 else 0) + 32 * (if G.Adj v (f 5) then 1 else 0) +
      64 * (if G.Adj v (f 6) then 1 else 0) + 128 * (if G.Adj v (f 7) then 1 else 0) := by
    unfold p3Mask; split_ifs <;> omega
  simp only [hasBit, hmask, hval, beq_iff_eq]
  fin_cases i <;> simp

lemma hasBit_p3Mask_eq_false (f : Fin 8 → V) (v : V) (i : Fin 8) :
    hasBit (p3Mask G f v) i = false ↔ ¬ G.Adj v (f i) := by
  have := hasBit_p3Mask_eq_true G f v i
  cases h : hasBit (p3Mask G f v) i <;> simp_all

theorem isAcyclic_induce_insert_deg_le_one {S : Finset V} {x : V}
    (hx : x ∉ S)
    (hdeg : ∀ u ∈ S, ∀ v ∈ S, G.Adj x u → G.Adj x v → u = v)
    (hS : (G.induce (S : Set V)).IsAcyclic) :
    (G.induce ((insert x S : Finset V) : Set V)).IsAcyclic := by
  classical
  intro v c hc
  have hx_not : ∀ k : ℕ, k ≤ c.length → (c.getVert k).1 ≠ x := by
    intro k hk heq
    have hlen3 : 3 ≤ c.length := hc.three_le_length
    have hv_eq : ∀ {a b : ℕ}, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b := by
      intro a b ha hb hab
      have hnd := hc.support_nodup
      have hlen_t : c.support.tail.length = c.length := by
        rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
      have hidx : ∀ (i : ℕ) (hi : i < c.length),
          c.support.tail[i]'(by rw [hlen_t]; exact hi) = c.getVert (i + 1) := by
        intro i hi
        rw [List.getElem_tail]
        exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
      have hmod : ∀ (i : ℕ) (hi : i < c.length),
          c.support.tail[(i + c.length - 1) % c.length]'(by rw [hlen_t]; exact Nat.mod_lt _ (by omega)) =
          c.getVert i := by
        intro i hi
        by_cases h0 : i = 0
        · subst h0
          have hm : (0 + c.length - 1) % c.length = c.length - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          simp only [hm]
          rw [hidx (c.length - 1) (by omega), show c.length - 1 + 1 = c.length by omega,
            SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        · have hm : (i + c.length - 1) % c.length = i - 1 := by
            rw [show i + c.length - 1 = (i - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          simp only [hm]
          rw [hidx (i - 1) (by omega), show i - 1 + 1 = i by omega]
      have h1 : (fun i : Fin c.support.tail.length => c.support.tail[i.val])
          ⟨(a + c.length - 1) % c.length, by rw [hlen_t]; exact Nat.mod_lt _ (by omega)⟩ =
          (fun i : Fin c.support.tail.length => c.support.tail[i.val])
          ⟨(b + c.length - 1) % c.length, by rw [hlen_t]; exact Nat.mod_lt _ (by omega)⟩ := by
        simp only [hmod a ha, hmod b hb, hab]
      have heqm := (List.nodup_iff_injective_getElem.mp hnd) h1
      have : (a + c.length - 1) % c.length = (b + c.length - 1) % c.length := congrArg Fin.val heqm
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
      · omega
      · subst ha0
        rw [show (0 + c.length - 1) % c.length = c.length - 1 by
              rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
          show (b + c.length - 1) % c.length = b - 1 by
            rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at this
        omega
      · subst hb0
        rw [show (0 + c.length - 1) % c.length = c.length - 1 by
              rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
          show (a + c.length - 1) % c.length = a - 1 by
            rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at this
        omega
      · rw [show (a + c.length - 1) % c.length = a - 1 by
            rw [show a + c.length - 1 = (a - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)],
          show (b + c.length - 1) % c.length = b - 1 by
            rw [show b + c.length - 1 = (b - 1) + c.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]] at this
        omega
    let k0 := if k = c.length then 0 else k
    have hk0_lt : k0 < c.length := by dsimp [k0]; split_ifs <;> omega
    have hk0_eq : (c.getVert k0).1 = x := by
      dsimp [k0]; split_ifs with h
      · subst h; rw [SimpleGraph.Walk.getVert_zero, ← SimpleGraph.Walk.getVert_length c]; exact heq
      · exact heq
    let prev := if k0 = 0 then c.length - 1 else k0 - 1
    let next := if k0 + 1 = c.length then 0 else k0 + 1
    have hprev_lt : prev < c.length := by dsimp [prev]; split_ifs <;> omega
    have hnext_lt : next < c.length := by dsimp [next]; split_ifs <;> omega
    have hp_ne_n : prev ≠ next := by dsimp [prev, next]; split_ifs <;> omega
    have hadj_p0 : G.Adj (c.getVert k0).1 (c.getVert prev).1 := by
      dsimp [prev]; split_ifs with h0
      · rw [h0]
        have := c.adj_getVert_succ (i := c.length - 1) (by omega)
        rw [show c.length - 1 + 1 = c.length by omega, SimpleGraph.Walk.getVert_length] at this
        simpa [SimpleGraph.Walk.getVert_zero] using this.symm
      · have := c.adj_getVert_succ (i := k0 - 1) (by omega)
        rw [show k0 - 1 + 1 = k0 by omega] at this
        exact this.symm
    have hadj_n0 : G.Adj (c.getVert k0).1 (c.getVert next).1 := by
      dsimp [next]; split_ifs with h1
      · have := c.adj_getVert_succ (i := k0) (by omega)
        rw [h1, SimpleGraph.Walk.getVert_length] at this
        simpa [SimpleGraph.Walk.getVert_zero] using this
      · exact c.adj_getVert_succ (i := k0) (by omega)
    have hadj_p : G.Adj x (c.getVert prev).1 := by rwa [hk0_eq] at hadj_p0
    have hadj_n : G.Adj x (c.getVert next).1 := by rwa [hk0_eq] at hadj_n0
    have hmem_S : ∀ {t : ℕ}, t < c.length → t ≠ k0 → (c.getVert t).1 ∈ S := by
      intro t ht hne
      rcases Finset.mem_insert.mp (c.getVert t).2 with hxeq | hS'
      · exact absurd (hv_eq ht hk0_lt (Subtype.ext (hxeq.trans hk0_eq.symm))) hne
      · exact hS'
    have hprev_ne : prev ≠ k0 := by dsimp [prev]; split_ifs <;> omega
    have hnext_ne : next ≠ k0 := by dsimp [next]; split_ifs <;> omega
    have heq_pn : (c.getVert prev).1 = (c.getVert next).1 :=
      hdeg _ (hmem_S hprev_lt hprev_ne) _ (hmem_S hnext_lt hnext_ne) hadj_p hadj_n
    exact hp_ne_n (hv_eq hprev_lt hnext_lt (Subtype.ext heq_pn))
  have hmap : ∀ {a b : ((insert x S : Finset V) : Set V)}
      (w : (G.induce ((insert x S : Finset V) : Set V)).Walk a b)
      (hw : ∀ k ≤ w.length, (w.getVert k).1 ≠ x),
      ∃ w' : (G.induce (S : Set V)).Walk
        ⟨a.1, by rcases Finset.mem_insert.mp a.2 with h | h; exact absurd h (by simpa using hw 0 (Nat.zero_le _)); exact h⟩
        ⟨b.1, by rcases Finset.mem_insert.mp b.2 with h | h; exact absurd h (by simpa [SimpleGraph.Walk.getVert_length] using hw w.length le_rfl); exact h⟩,
        w'.support.map Subtype.val = w.support.map Subtype.val := by
    intro a b w
    induction w with
    | nil =>
      intro _
      exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | @cons p q r hadj rest ih =>
      intro hall
      have hrest : ∀ k ≤ rest.length, (rest.getVert k).1 ≠ x := fun k hk =>
        hall (k + 1) (by simp; omega)
      obtain ⟨w', hw'⟩ := ih hrest
      have hqS : q.1 ∈ S := by
        rcases Finset.mem_insert.mp q.2 with h | h
        · exact absurd h (by simpa using hall 1 (by simp))
        · exact h
      have hadj' : (G.induce (S : Set V)).Adj
          ⟨p.1, by rcases Finset.mem_insert.mp p.2 with h | h; exact absurd h (by simpa using hall 0 (Nat.zero_le _)); exact h⟩
          ⟨q.1, hqS⟩ := hadj
      exact ⟨SimpleGraph.Walk.cons hadj' w', by simp [hw']⟩
  obtain ⟨c', hc'⟩ := hmap c hx_not
  have hclen : c'.length = c.length := by
    have := congrArg List.length hc'
    simp only [List.length_map, SimpleGraph.Walk.length_support] at this
    omega
  have hc'_cyc : c'.IsCycle := by
    have hnd_tail : c'.support.tail.Nodup := by
      have hnd : (c.support.tail.map Subtype.val).Nodup :=
        hc.support_nodup.map (fun _ _ h => Subtype.ext h)
      have heq_t : c'.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
        have := congrArg List.tail hc'
        simpa [List.map_tail] using this
      rw [← heq_t] at hnd
      exact List.Nodup.of_map Subtype.val hnd
    have hne_nil : c' ≠ SimpleGraph.Walk.nil := by
      intro hnil
      have h0 : c'.length = 0 := by rw [hnil]; rfl
      have := hc.three_le_length
      omega
    have hnd_edges : c'.edges.Nodup := by
      have hedges_eq : ∀ {l1 l2 : List V}, l1 = l2 →
          (l1.zipWith (fun a b => s(a, b)) l1.tail) =
          (l2.zipWith (fun a b => s(a, b)) l2.tail) := fun h => by rw [h]
      have hwalk_e : ∀ {T : Finset V} {p q : (T : Set V)} (w : (G.induce (T : Set V)).Walk p q),
          w.edges.map (Sym2.map Subtype.val) =
          (w.support.map Subtype.val).zipWith (fun a b => s(a, b)) (w.support.map Subtype.val).tail := by
        intro T p q w
        induction w with
        | nil => simp
        | cons h rest ih =>
          cases rest with
          | nil => simp
          | cons h' r' =>
            simp only [SimpleGraph.Walk.edges_cons, List.map_cons,
              SimpleGraph.Walk.support_cons, List.tail_cons, List.zipWith_cons_cons] at ih ⊢
            exact congrArg₂ List.cons rfl ih
      have hmap_e : c'.edges.map (Sym2.map Subtype.val) = c.edges.map (Sym2.map Subtype.val) := by
        rw [hwalk_e c', hwalk_e c, hedges_eq hc']
      have hc_nd_e : (c.edges.map (Sym2.map Subtype.val)).Nodup :=
        hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      rw [← hmap_e] at hc_nd_e
      exact List.Nodup.of_map _ hc_nd_e
    exact ⟨⟨⟨hnd_edges⟩, hne_nil⟩, hnd_tail⟩
  exact hS c' hc'_cyc

omit [Fintype V] [DecidableEq V] in
theorem isAcyclic_induce_card_le_two {S : Finset V} (hcard : S.card ≤ 2) :
    (G.induce (S : Set V)).IsAcyclic := by
  classical
  intro v c hc
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hsub : c.support.tail.toFinset ⊆ Finset.univ := Finset.subset_univ _
  have hcard_t : c.support.tail.toFinset.card = c.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hle : (Finset.univ : Finset (S : Set V)).card = S.card := Fintype.card_coe S
  have := Finset.card_le_card hsub
  omega

theorem p3_not_hitW1 {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno6 : ∀ S : Finset V, (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5)
    {v : V} (hv : ∀ i : Fin 8, v ≠ f i) :
    hitW1 (p3Mask G f v) = false := by
  by_contra h
  have hh : hitW1 (p3Mask G f v) = true := by cases h1 : hitW1 (p3Mask G f v) <;> simp_all
  have hle1 : (if G.Adj v (f 1) then 1 else 0) + (if G.Adj v (f 4) then 1 else 0) +
      (if G.Adj v (f 6) then 1 else 0) ≤ 1 := by
    simp only [hitW1, decide_eq_true_eq] at hh
    have e1 := hasBit_p3Mask_eq_true G f v 1
    have e4 := hasBit_p3Mask_eq_true G f v 4
    have e6 := hasBit_p3Mask_eq_true G f v 6
    by_cases a1 : G.Adj v (f 1) <;> by_cases a4 : G.Adj v (f 4) <;> by_cases a6 : G.Adj v (f 6) <;>
      simp_all
  have hne : ∀ i j : Fin 8, i ≠ j → f i ≠ f j := fun _ _ hne heq => hne (hf.1 heq)
  have h14 : (G.induce (({f 1, f 4} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_card_le_two G (by have := Finset.card_le_two (a := f 1) (b := f 4); exact this)
  have h146 : (G.induce ((insert (f 6) {f 1, f 4} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G (by simp [hne 6 1 (by decide), hne 6 4 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · rfl
        · exfalso; have := (hf.2 6 4).mp hxb; revert this; decide
        · exfalso; have := (hf.2 6 4).mp hxa; revert this; decide
        · rfl) h14
  have hv146 : (G.induce ((insert v (insert (f 6) {f 1, f 4}) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G (by simp [hv 6, hv 1, hv 4])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          try rfl
        all_goals (exfalso; split_ifs at hle1 <;> omega)) h146
  have h0v : (G.induce ((insert (f 0) (insert v (insert (f 6) {f 1, f 4})) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G
      (by simp [(hv 0).symm, hne 0 6 (by decide), hne 0 1 (by decide), hne 0 4 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have h06 : ¬ G.Adj (f 0) (f 6) := by rw [hf.2]; decide
        have h01 : ¬ G.Adj (f 0) (f 1) := by rw [hf.2]; decide
        have h04 : ¬ G.Adj (f 0) (f 4) := by rw [hf.2]; decide
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          first | rfl | contradiction) hv146
  have h20 : (G.induce ((insert (f 2) (insert (f 0) (insert v (insert (f 6) {f 1, f 4}))) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G
      (by simp [hne 2 0 (by decide), (hv 2).symm, hne 2 6 (by decide), hne 2 1 (by decide), hne 2 4 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        have h20 : ¬ G.Adj (f 2) (f 0) := by rw [hf.2]; decide
        have h26 : ¬ G.Adj (f 2) (f 6) := by rw [hf.2]; decide
        have h21 : ¬ G.Adj (f 2) (f 1) := by rw [hf.2]; decide
        have h24 : ¬ G.Adj (f 2) (f 4) := by rw [hf.2]; decide
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | contradiction) h0v
  have hcard : (insert (f 2) (insert (f 0) (insert v (insert (f 6) ({f 1, f 4} : Finset V))))).card = 6 := by
    simp [Finset.card_insert_of_notMem, hne 2 0 (by decide), (hv 2).symm, hne 2 6 (by decide),
      hne 2 1 (by decide), hne 2 4 (by decide), (hv 0).symm, hne 0 6 (by decide),
      hne 0 1 (by decide), hne 0 4 (by decide), hv 6, hv 1, hv 4,
      hne 6 1 (by decide), hne 6 4 (by decide), hne 1 4 (by decide)]
  have := hno6 _ h20
  omega

private theorem p3_not_hitW_star {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno6 : ∀ S : Finset V, (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5)
    {v : V} (hv : ∀ i : Fin 8, v ≠ f i) (c : Fin 8) (hc : c = 0 ∨ c = 2)
    (h1 : G.Adj v (f 1)) (hnc : ¬ G.Adj v (f c))
    (hsum : (if G.Adj v (f 3) then 1 else 0) + (if G.Adj v (f 5) then 1 else 0) +
      (if G.Adj v (f 7) then 1 else 0) = 1) : False := by
  have hne : ∀ i j : Fin 8, i ≠ j → f i ≠ f j := fun _ _ hne heq => hne (hf.1 heq)
  have hc3 : c ≠ 3 := by rcases hc with rfl | rfl <;> decide
  have hc5 : c ≠ 5 := by rcases hc with rfl | rfl <;> decide
  have hc7 : c ≠ 7 := by rcases hc with rfl | rfl <;> decide
  have hc1 : c ≠ 1 := by rcases hc with rfl | rfl <;> decide
  have h35 : ¬ G.Adj (f 3) (f 5) := by rw [hf.2]; decide
  have h37 : ¬ G.Adj (f 3) (f 7) := by rw [hf.2]; decide
  have h57 : ¬ G.Adj (f 5) (f 7) := by rw [hf.2]; decide
  have h13 : ¬ G.Adj (f 1) (f 3) := by rw [hf.2]; decide
  have h15 : ¬ G.Adj (f 1) (f 5) := by rw [hf.2]; decide
  have h17 : ¬ G.Adj (f 1) (f 7) := by rw [hf.2]; decide
  have h1c : ¬ G.Adj (f 1) (f c) := by rw [hf.2]; rcases hc with rfl | rfl <;> decide
  have hc3' : (G.induce (({f c, f 3} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_card_le_two G Finset.card_le_two
  have h5 : (G.induce ((insert (f 5) {f c, f 3} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G (by simp [hne 5 c hc5.symm, hne 5 3 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | rfl | exact absurd hxa.symm h35 | exact absurd hxb.symm h35) hc3'
  have h7 : (G.induce ((insert (f 7) (insert (f 5) {f c, f 3}) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G
      (by simp [hne 7 5 (by decide), hne 7 c hc7.symm, hne 7 3 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          first | rfl | exact absurd hxa.symm h57 | exact absurd hxb.symm h57
                | exact absurd hxa.symm h37 | exact absurd hxb.symm h37) h5
  have hvS : (G.induce ((insert v (insert (f 7) (insert (f 5) {f c, f 3})) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G (by simp [hv 7, hv 5, hv c, hv 3])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
          try rfl
        all_goals (exfalso; first | exact hnc hxa | exact hnc hxb | (split_ifs at hsum <;> omega))) h7
  have h1S : (G.induce ((insert (f 1) (insert v (insert (f 7) (insert (f 5) {f c, f 3}))) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_deg_le_one G
      (by simp [(hv 1).symm, hne 1 7 (by decide), hne 1 5 (by decide), hne 1 c hc1.symm, hne 1 3 (by decide)])
      (fun a ha b hb hxa hxb => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact absurd hxa h17 | exact absurd hxb h17
                | exact absurd hxa h15 | exact absurd hxb h15
                | exact absurd hxa h1c | exact absurd hxb h1c
                | exact absurd hxa h13 | exact absurd hxb h13) hvS
  have hcard : (insert (f 1) (insert v (insert (f 7) (insert (f 5) ({f c, f 3} : Finset V))))).card = 6 := by
    simp [Finset.card_insert_of_notMem, (hv 1).symm, hne 1 7 (by decide), hne 1 5 (by decide),
      hne 1 c hc1.symm, hne 1 3 (by decide), hv 7, hv 5, hv c, hv 3,
      hne 7 5 (by decide), hne 7 c hc7.symm, hne 7 3 (by decide),
      hne 5 c hc5.symm, hne 5 3 (by decide), hne c 3 hc3]
  have := hno6 _ h1S
  omega

theorem p3_ext_mask_valid {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno6 : ∀ S : Finset V, (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5)
    {v : V} (hv : ∀ i : Fin 8, v ≠ f i)
    (hdegA : 2 ≤ evenPop (p3Mask G f v))
    (hdegB : 2 ≤ oddPop (p3Mask G f v))
    (hdeg5 : 5 ≤ pop8 (p3Mask G f v)) :
    isP3Valid (p3Mask G f v) = true := by
  have hw1 : hitW1 (p3Mask G f v) = false := p3_not_hitW1 G hf hno6 hv
  have hw2 : hitW2 (p3Mask G f v) = false := by
    by_contra h
    have hh : hitW2 (p3Mask G f v) = true := by cases h1 : hitW2 (p3Mask G f v) <;> simp_all
    simp only [hitW2, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hh
    have h1 := (hasBit_p3Mask_eq_true G f v 1).mp hh.1.1
    have hnc := (hasBit_p3Mask_eq_false G f v 2).mp hh.1.2
    have hsum : (if G.Adj v (f 3) then 1 else 0) + (if G.Adj v (f 5) then 1 else 0) +
        (if G.Adj v (f 7) then 1 else 0) = 1 := by
      have e3 := hasBit_p3Mask_eq_true G f v 3
      have e5 := hasBit_p3Mask_eq_true G f v 5
      have e7 := hasBit_p3Mask_eq_true G f v 7
      by_cases a3 : G.Adj v (f 3) <;> by_cases a5 : G.Adj v (f 5) <;> by_cases a7 : G.Adj v (f 7) <;>
        simp_all
    exact p3_not_hitW_star G hf hno6 hv 2 (Or.inr rfl) h1 hnc hsum
  have hw3 : hitW3 (p3Mask G f v) = false := by
    by_contra h
    have hh : hitW3 (p3Mask G f v) = true := by cases h1 : hitW3 (p3Mask G f v) <;> simp_all
    simp only [hitW3, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hh
    have h1 := (hasBit_p3Mask_eq_true G f v 1).mp hh.1.1
    have hnc := (hasBit_p3Mask_eq_false G f v 0).mp hh.1.2
    have hsum : (if G.Adj v (f 3) then 1 else 0) + (if G.Adj v (f 5) then 1 else 0) +
        (if G.Adj v (f 7) then 1 else 0) = 1 := by
      have e3 := hasBit_p3Mask_eq_true G f v 3
      have e5 := hasBit_p3Mask_eq_true G f v 5
      have e7 := hasBit_p3Mask_eq_true G f v 7
      by_cases a3 : G.Adj v (f 3) <;> by_cases a5 : G.Adj v (f 5) <;> by_cases a7 : G.Adj v (f 7) <;>
        simp_all
    exact p3_not_hitW_star G hf hno6 hv 0 (Or.inl rfl) h1 hnc hsum
  simp [isP3Valid, p3Mask_lt_256 G f v, hdegA, hdegB, hdeg5, hw1, hw2, hw3]

theorem p3_no_three_bad_pairs {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno5_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 4)
    {u1 w1 u2 w2 u3 w3 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (ha12 : ¬ G.Adj u1 u2) (ha13 : ¬ G.Adj u1 u3) (ha23 : ¬ G.Adj u2 u3)
    (ho1 : ∀ i : Fin 8, u1 ≠ f i) (ho2 : ∀ i : Fin 8, u2 ≠ f i) (ho3 : ∀ i : Fin 8, u3 ≠ f i)
    (hv1 : isP3Valid (p3Mask G f u1) = true) (hv1' : isP3Valid (p3Mask G f w1) = true)
    (hv2 : isP3Valid (p3Mask G f u2) = true) (hv2' : isP3Valid (p3Mask G f w2) = true)
    (hv3 : isP3Valid (p3Mask G f u3) = true) (hv3' : isP3Valid (p3Mask G f w3) = true)
    (hle : pop8 (p3GoodMask (p3Mask G f u1) (p3Mask G f w1) |||
                 p3GoodMask (p3Mask G f u2) (p3Mask G f w2) |||
                 p3GoodMask (p3Mask G f u3) (p3Mask G f w3)) ≤ 2) : False := by
  have hle12 : pop8 (p3GoodMask (p3Mask G f u1) (p3Mask G f w1) |||
                     p3GoodMask (p3Mask G f u2) (p3Mask G f w2)) ≤ 2 :=
    le_trans (pop8_mono (fun x hx => by simp only [hasBit_or, Bool.or_eq_true] at hx ⊢; exact Or.inl hx)) hle
  have hle13 : pop8 (p3GoodMask (p3Mask G f u1) (p3Mask G f w1) |||
                     p3GoodMask (p3Mask G f u3) (p3Mask G f w3)) ≤ 2 :=
    le_trans (pop8_mono (fun x hx => by
      simp only [hasBit_or, Bool.or_eq_true] at hx ⊢
      rcases hx with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h)) hle
  obtain ⟨_, _, hm12, hsame⟩ := p3_valid_hall3_collapse hv1 hv1' hv2 hv2' hle12
  obtain ⟨_, _, hm13, _⟩ := p3_valid_hall3_collapse hv1 hv1' hv3 hv3' hle13
  have hex_pair : ∃ x y : Fin 8, x ≠ y ∧ ¬ G.Adj (f x) (f y) ∧
      hasBit (p3Mask G f u1) x = false ∧ hasBit (p3Mask G f u1) y = false := by
    rcases hsame with heven | hodd
    · have h0 : ∃ x ∈ ([0, 2, 4, 6] : List (Fin 8)), hasBit (p3Mask G f u1) x = false := by
        by_contra hall; push Not at hall
        have b0 : hasBit (p3Mask G f u1) 0 = true := by cases h : hasBit (p3Mask G f u1) 0 <;> simp_all
        have b2 : hasBit (p3Mask G f u1) 2 = true := by cases h : hasBit (p3Mask G f u1) 2 <;> simp_all
        have b4 : hasBit (p3Mask G f u1) 4 = true := by cases h : hasBit (p3Mask G f u1) 4 <;> simp_all
        have b6 : hasBit (p3Mask G f u1) 6 = true := by cases h : hasBit (p3Mask G f u1) 6 <;> simp_all
        simp [evenPop, b0, b2, b4, b6] at heven
      obtain ⟨x, hxL, hx0⟩ := h0
      have h1 : ∃ y ∈ (([0, 2, 4, 6] : List (Fin 8)).filter (· ≠ x)), hasBit (p3Mask G f u1) y = false := by
        by_contra hall; push Not at hall
        have hp : ∀ z : Fin 8, z ∈ ([0, 2, 4, 6] : List (Fin 8)) → z ≠ x →
            hasBit (p3Mask G f u1) z = true := fun z hz hzx => by
          have := hall z (List.mem_filter.mpr ⟨hz, by simp [hzx]⟩)
          cases h : hasBit (p3Mask G f u1) z <;> simp_all
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
        rcases hxL with rfl | rfl | rfl | rfl <;>
          simp [evenPop, hp, hx0] at heven
      obtain ⟨y, hyL, hy0⟩ := h1
      have ⟨hy_ev, hy_ne_b⟩ := List.mem_filter.mp hyL
      have hxy : y ≠ x := by simpa using hy_ne_b
      have hna : ¬ G.Adj (f x) (f y) := by
        rw [hf.2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL hy_ev
        rcases hxL with rfl | rfl | rfl | rfl <;> rcases hy_ev with rfl | rfl | rfl | rfl <;> decide
      exact ⟨x, y, hxy.symm, hna, hx0, hy0⟩
    · have h0 : ∃ x ∈ ([1, 3, 5, 7] : List (Fin 8)), hasBit (p3Mask G f u1) x = false := by
        by_contra hall; push Not at hall
        have b1 : hasBit (p3Mask G f u1) 1 = true := by cases h : hasBit (p3Mask G f u1) 1 <;> simp_all
        have b3 : hasBit (p3Mask G f u1) 3 = true := by cases h : hasBit (p3Mask G f u1) 3 <;> simp_all
        have b5 : hasBit (p3Mask G f u1) 5 = true := by cases h : hasBit (p3Mask G f u1) 5 <;> simp_all
        have b7 : hasBit (p3Mask G f u1) 7 = true := by cases h : hasBit (p3Mask G f u1) 7 <;> simp_all
        simp [oddPop, b1, b3, b5, b7] at hodd
      obtain ⟨x, hxL, hx0⟩ := h0
      have h1 : ∃ y ∈ (([1, 3, 5, 7] : List (Fin 8)).filter (· ≠ x)), hasBit (p3Mask G f u1) y = false := by
        by_contra hall; push Not at hall
        have hp : ∀ z : Fin 8, z ∈ ([1, 3, 5, 7] : List (Fin 8)) → z ≠ x →
            hasBit (p3Mask G f u1) z = true := fun z hz hzx => by
          have := hall z (List.mem_filter.mpr ⟨hz, by simp [hzx]⟩)
          cases h : hasBit (p3Mask G f u1) z <;> simp_all
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
        rcases hxL with rfl | rfl | rfl | rfl <;>
          simp [oddPop, hp, hx0] at hodd
      obtain ⟨y, hyL, hy0⟩ := h1
      have ⟨hy_od, hy_ne_b⟩ := List.mem_filter.mp hyL
      have hxy : y ≠ x := by simpa using hy_ne_b
      have hna : ¬ G.Adj (f x) (f y) := by
        rw [hf.2]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL hy_od
        rcases hxL with rfl | rfl | rfl | rfl <;> rcases hy_od with rfl | rfl | rfl | rfl <;> decide
      exact ⟨x, y, hxy.symm, hna, hx0, hy0⟩
  obtain ⟨x, y, hxy, hna_xy, hx1, hy1⟩ := hex_pair
  have h1x : ¬ G.Adj u1 (f x) := (hasBit_p3Mask_eq_false G f u1 x).mp hx1
  have h1y : ¬ G.Adj u1 (f y) := (hasBit_p3Mask_eq_false G f u1 y).mp hy1
  have h2x : ¬ G.Adj u2 (f x) := (hasBit_p3Mask_eq_false G f u2 x).mp (by rwa [← hm12])
  have h2y : ¬ G.Adj u2 (f y) := (hasBit_p3Mask_eq_false G f u2 y).mp (by rwa [← hm12])
  have h3x : ¬ G.Adj u3 (f x) := (hasBit_p3Mask_eq_false G f u3 x).mp (by rwa [← hm13])
  have h3y : ¬ G.Adj u3 (f y) := (hasBit_p3Mask_eq_false G f u3 y).mp (by rwa [← hm13])
  let I : Finset V := {u1, u2, u3, f x, f y}
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | exact G.loopless.irrefl _ | exact ha12 | exact fun h => ha12 h.symm
            | exact ha13 | exact fun h => ha13 h.symm | exact ha23 | exact fun h => ha23 h.symm
            | exact h1x | exact fun h => h1x h.symm | exact h1y | exact fun h => h1y h.symm
            | exact h2x | exact fun h => h2x h.symm | exact h2y | exact fun h => h2y h.symm
            | exact h3x | exact fun h => h3x h.symm | exact h3y | exact fun h => h3y h.symm
            | exact hna_xy | exact fun h => hna_xy h.symm
  have hcard : I.card = 5 := by
    simp [I, Finset.card_insert_of_notMem, h12, h13, h23, ho1 x, ho1 y, ho2 x, ho2 y, ho3 x, ho3 y,
      Finset.card_pair (fun heq => hxy (hf.1 heq))]
  have := hno5_ind I hind
  omega

theorem p3_no_four_bad_pairs {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno5_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 4)
    {u1 w1 u2 w2 u3 w3 u4 w4 : V}
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h14 : u1 ≠ u4)
    (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h34 : u3 ≠ u4)
    (ha12 : ¬ G.Adj u1 u2) (ha13 : ¬ G.Adj u1 u3) (ha14 : ¬ G.Adj u1 u4)
    (ha23 : ¬ G.Adj u2 u3) (ha24 : ¬ G.Adj u2 u4) (ha34 : ¬ G.Adj u3 u4)
    (ho1 : ∀ i : Fin 8, u1 ≠ f i) (ho2 : ∀ i : Fin 8, u2 ≠ f i)
    (ho3 : ∀ i : Fin 8, u3 ≠ f i) (ho4 : ∀ i : Fin 8, u4 ≠ f i)
    (hv1 : isP3Valid (p3Mask G f u1) = true) (hv1' : isP3Valid (p3Mask G f w1) = true)
    (hv2 : isP3Valid (p3Mask G f u2) = true) (hv2' : isP3Valid (p3Mask G f w2) = true)
    (hv3 : isP3Valid (p3Mask G f u3) = true) (hv3' : isP3Valid (p3Mask G f w3) = true)
    (hv4 : isP3Valid (p3Mask G f u4) = true) (hv4' : isP3Valid (p3Mask G f w4) = true)
    (hle : pop8 (p3GoodMask (p3Mask G f u1) (p3Mask G f w1) |||
                 p3GoodMask (p3Mask G f u2) (p3Mask G f w2) |||
                 p3GoodMask (p3Mask G f u3) (p3Mask G f w3) |||
                 p3GoodMask (p3Mask G f u4) (p3Mask G f w4)) ≤ 3) : False := by
  obtain ⟨x, hx1, hx2, hx3, hx4⟩ :=
    p3_valid_hall4_common_miss hv1 hv1' hv2 hv2' hv3 hv3' hv4 hv4' hle
  have h1x : ¬ G.Adj u1 (f x) := (hasBit_p3Mask_eq_false G f u1 x).mp hx1
  have h2x : ¬ G.Adj u2 (f x) := (hasBit_p3Mask_eq_false G f u2 x).mp hx2
  have h3x : ¬ G.Adj u3 (f x) := (hasBit_p3Mask_eq_false G f u3 x).mp hx3
  have h4x : ¬ G.Adj u4 (f x) := (hasBit_p3Mask_eq_false G f u4 x).mp hx4
  let I : Finset V := {u1, u2, u3, u4, f x}
  have hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
    intro a ha b hb
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
      first | exact G.loopless.irrefl _
            | exact ha12 | exact fun h => ha12 h.symm
            | exact ha13 | exact fun h => ha13 h.symm
            | exact ha14 | exact fun h => ha14 h.symm
            | exact ha23 | exact fun h => ha23 h.symm
            | exact ha24 | exact fun h => ha24 h.symm
            | exact ha34 | exact fun h => ha34 h.symm
            | exact h1x | exact fun h => h1x h.symm
            | exact h2x | exact fun h => h2x h.symm
            | exact h3x | exact fun h => h3x h.symm
            | exact h4x | exact fun h => h4x h.symm
  have hcard : I.card = 5 := by
    simp [I, Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34,
      ho1 x, ho2 x, ho3 x, ho4 x]
  have := hno5_ind I hind
  omega

end ForestCoverBipartiteF5P3Graph

namespace ForestCoverBipartiteF5P3B8

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma path_append_edge {a b c d : V}
    (p : G.Walk a b) (hp : p.IsPath)
    (q : G.Walk c d) (hq : q.IsPath)
    (hdisj : Disjoint p.support.toFinset q.support.toFinset)
    (hbc : G.Adj b c) :
    ∃ r : G.Walk a d, r.IsPath ∧
      r.support.toFinset = p.support.toFinset ∪ q.support.toFinset := by
  refine ⟨p.append (SimpleGraph.Walk.cons hbc q), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
    exact List.Nodup.append hp.support_nodup hq.support_nodup (by
      intro x hxp hxq
      exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxp) (List.mem_toFinset.mpr hxq))
  · ext x
    simp only [List.mem_toFinset, Finset.mem_union, SimpleGraph.Walk.support_append,
      SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append]

lemma singleton_path (v : V) :
    ∃ r : G.Walk v v, r.IsPath ∧ r.support.toFinset = {v} :=
  ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

def EdgeGadget (x y : V) (S : Finset V) : Prop :=
  ∃ r : G.Walk x y, r.IsPath ∧ r.support.toFinset = {x, y} ∪ S

lemma edgeGadget_direct {x y : V} (hxy : G.Adj x y) :
    EdgeGadget G x y ∅ := by
  refine ⟨SimpleGraph.Walk.cons hxy SimpleGraph.Walk.nil, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [SimpleGraph.Adj.ne hxy]
  · ext z; simp

lemma edgeGadget_splice {x y u v : V}
    (q : G.Walk u v) (hq : q.IsPath)
    (hxq : x ∉ q.support.toFinset) (hyq : y ∉ q.support.toFinset)
    (hxy : x ≠ y)
    (hxu : G.Adj x u) (hvy : G.Adj v y) :
    EdgeGadget G x y q.support.toFinset := by
  have h1 : ∃ r1 : G.Walk x v, r1.IsPath ∧ r1.support.toFinset = {x} ∪ q.support.toFinset := by
    refine ⟨SimpleGraph.Walk.cons hxu q, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons, List.nodup_cons]
      exact ⟨fun h => hxq (List.mem_toFinset.mpr h), hq.support_nodup⟩
    · ext z; simp [SimpleGraph.Walk.support_cons]
  obtain ⟨r1, hr1, hr1s⟩ := h1
  have hdisj : Disjoint r1.support.toFinset ({y} : Finset V) := by
    rw [hr1s, Finset.disjoint_left]
    intro z hz hzy
    simp only [Finset.mem_singleton] at hzy; subst hzy
    simp only [Finset.mem_union, Finset.mem_singleton] at hz
    rcases hz with rfl | hmem
    · exact hxy rfl
    · exact hyq hmem
  obtain ⟨r2, hr2, hr2s⟩ := path_append_edge G r1 hr1 SimpleGraph.Walk.nil
    SimpleGraph.Walk.IsPath.nil (by simpa using hdisj) hvy
  refine ⟨r2, hr2, ?_⟩
  rw [hr2s, hr1s]; ext z; simp

lemma chain_edgeGadget {a x y : V} {S T : Finset V}
    (p : G.Walk a x) (hp : p.IsPath) (hps : p.support.toFinset = S)
    (hg : EdgeGadget G x y T)
    (hyS : y ∉ S)
    (hST : Disjoint S T) :
    ∃ r : G.Walk a y, r.IsPath ∧ r.support.toFinset = S ∪ {y} ∪ T := by
  obtain ⟨q, hq, hqs⟩ := hg
  have hxS : x ∈ S := hps ▸ List.mem_toFinset.mpr p.end_mem_support
  have hxy : x ≠ y := fun h => hyS (h ▸ hxS)

  cases q with
  | nil => exact absurd rfl hxy
  | @cons _ w _ hxw q' =>
    have hq'_nodup : q'.support.Nodup := by
      have := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
      exact this.2
    have hq'_path : q'.IsPath := (SimpleGraph.Walk.isPath_def _).mpr hq'_nodup
    have hx_not_q' : x ∉ q'.support.toFinset := by
      have := hq.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
      intro h; exact this.1 (List.mem_toFinset.mp h)
    have hq'_sub : q'.support.toFinset ⊆ {y} ∪ T := by
      intro z hz
      have hzq : z ∈ (SimpleGraph.Walk.cons hxw q').support.toFinset := by
        rw [List.mem_toFinset, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem x (List.mem_toFinset.mp hz)
      rw [hqs] at hzq
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union] at hzq ⊢
      rcases hzq with (rfl | rfl) | hT
      · exact absurd hz hx_not_q'
      · exact Or.inl rfl
      · exact Or.inr hT
    have hdisj : Disjoint p.support.toFinset q'.support.toFinset := by
      rw [hps, Finset.disjoint_left]
      intro z hzS hzq'
      have h := hq'_sub hzq'
      simp only [Finset.mem_union, Finset.mem_singleton] at h
      rcases h with rfl | hzT
      · exact hyS hzS
      · exact Finset.disjoint_left.mp hST hzS hzT
    obtain ⟨r, hr, hrs⟩ := path_append_edge G p hp q' hq'_path hdisj hxw
    refine ⟨r, hr, ?_⟩
    rw [hrs, hps]
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (hzS | hzq')
      · exact Or.inl (Or.inl hzS)
      · have h := hq'_sub hzq'
        simp only [Finset.mem_union, Finset.mem_singleton] at h
        rcases h with rfl | hzT
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr hzT
    · rintro ((hzS | rfl) | hzT)
      · exact Or.inl hzS
      · exact Or.inr (List.mem_toFinset.mpr q'.end_mem_support)
      · have hzq : z ∈ (SimpleGraph.Walk.cons hxw q').support.toFinset := by
          rw [hqs]; exact Finset.mem_union_right _ hzT
        rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons] at hzq
        rcases hzq with rfl | hzq'
        · exact Or.inl hxS
        · exact Or.inr (List.mem_toFinset.mpr hzq')

theorem splice_seven_edge_gadgets {c : Fin 8 → V}
    (hc : Function.Injective c)
    (T : Fin 7 → Finset V)
    (hg : ∀ i : Fin 7, EdgeGadget G (c i.castSucc) (c i.succ) (T i))
    (hdisj_c : ∀ i : Fin 7, ∀ j : Fin 8, c j ∉ T i)
    (hdisj_T : ∀ i j : Fin 7, i ≠ j → Disjoint (T i) (T j)) :
    ∃ r : G.Walk (c 0) (c 7), r.IsPath ∧
      r.support.toFinset = Finset.univ.image c ∪ (T 0 ∪ T 1 ∪ T 2 ∪ T 3 ∪ T 4 ∪ T 5 ∪ T 6) := by
  have hne : ∀ i j : Fin 8, i ≠ j → c i ≠ c j := fun i j h => fun heq => h (hc heq)
  have h0 := chain_edgeGadget G (SimpleGraph.Walk.nil : G.Walk (c 0) (c 0)) SimpleGraph.Walk.IsPath.nil
    (S := {c 0}) (by simp) (hg 0) (by simp [hne 1 0 (by decide)])
    (Finset.disjoint_left.mpr (fun z hz hT => by simp only [Finset.mem_singleton] at hz; exact hdisj_c 0 0 (hz ▸ hT)))
  obtain ⟨r1, hr1, hr1s⟩ := h0
  have h1 := chain_edgeGadget G r1 hr1 hr1s (hg 1)
    (by simp [hne 2 0 (by decide), hne 2 1 (by decide), hdisj_c 0 2])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hz0
      · exact hdisj_c 1 0 hT
      · exact hdisj_c 1 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 1 (by decide)) hz0 hT))
  obtain ⟨r2, hr2, hr2s⟩ := h1
  have h2 := chain_edgeGadget G r2 hr2 hr2s (hg 2)
    (by simp [hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), hdisj_c 0 3, hdisj_c 1 3])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((rfl | rfl) | hz0) | rfl) | hz1
      · exact hdisj_c 2 0 hT
      · exact hdisj_c 2 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 2 (by decide)) hz0 hT
      · exact hdisj_c 2 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 2 (by decide)) hz1 hT))
  obtain ⟨r3, hr3, hr3s⟩ := h2
  have h3 := chain_edgeGadget G r3 hr3 hr3s (hg 3)
    (by simp [hne 4 0 (by decide), hne 4 1 (by decide), hne 4 2 (by decide), hne 4 3 (by decide),
      hdisj_c 0 4, hdisj_c 1 4, hdisj_c 2 4])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2
      · exact hdisj_c 3 0 hT
      · exact hdisj_c 3 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 3 (by decide)) hz0 hT
      · exact hdisj_c 3 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 3 (by decide)) hz1 hT
      · exact hdisj_c 3 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 3 (by decide)) hz2 hT))
  obtain ⟨r4, hr4, hr4s⟩ := h3
  have h4 := chain_edgeGadget G r4 hr4 hr4s (hg 4)
    (by simp [hne 5 0 (by decide), hne 5 1 (by decide), hne 5 2 (by decide), hne 5 3 (by decide),
      hne 5 4 (by decide), hdisj_c 0 5, hdisj_c 1 5, hdisj_c 2 5, hdisj_c 3 5])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3
      · exact hdisj_c 4 0 hT
      · exact hdisj_c 4 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 4 (by decide)) hz0 hT
      · exact hdisj_c 4 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 4 (by decide)) hz1 hT
      · exact hdisj_c 4 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 4 (by decide)) hz2 hT
      · exact hdisj_c 4 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 4 (by decide)) hz3 hT))
  obtain ⟨r5, hr5, hr5s⟩ := h4
  have h5 := chain_edgeGadget G r5 hr5 hr5s (hg 5)
    (by simp [hne 6 0 (by decide), hne 6 1 (by decide), hne 6 2 (by decide), hne 6 3 (by decide),
      hne 6 4 (by decide), hne 6 5 (by decide), hdisj_c 0 6, hdisj_c 1 6, hdisj_c 2 6, hdisj_c 3 6, hdisj_c 4 6])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3) | rfl) | hz4
      · exact hdisj_c 5 0 hT
      · exact hdisj_c 5 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 5 (by decide)) hz0 hT
      · exact hdisj_c 5 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 5 (by decide)) hz1 hT
      · exact hdisj_c 5 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 5 (by decide)) hz2 hT
      · exact hdisj_c 5 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 5 (by decide)) hz3 hT
      · exact hdisj_c 5 5 hT
      · exact Finset.disjoint_left.mp (hdisj_T 4 5 (by decide)) hz4 hT))
  obtain ⟨r6, hr6, hr6s⟩ := h5
  have h6 := chain_edgeGadget G r6 hr6 hr6s (hg 6)
    (by simp [hne 7 0 (by decide), hne 7 1 (by decide), hne 7 2 (by decide), hne 7 3 (by decide),
      hne 7 4 (by decide), hne 7 5 (by decide), hne 7 6 (by decide),
      hdisj_c 0 7, hdisj_c 1 7, hdisj_c 2 7, hdisj_c 3 7, hdisj_c 4 7, hdisj_c 5 7])
    (Finset.disjoint_left.mpr (fun z hz hT => by
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with (((((((((((rfl | rfl) | hz0) | rfl) | hz1) | rfl) | hz2) | rfl) | hz3) | rfl) | hz4) | rfl) | hz5
      · exact hdisj_c 6 0 hT
      · exact hdisj_c 6 1 hT
      · exact Finset.disjoint_left.mp (hdisj_T 0 6 (by decide)) hz0 hT
      · exact hdisj_c 6 2 hT
      · exact Finset.disjoint_left.mp (hdisj_T 1 6 (by decide)) hz1 hT
      · exact hdisj_c 6 3 hT
      · exact Finset.disjoint_left.mp (hdisj_T 2 6 (by decide)) hz2 hT
      · exact hdisj_c 6 4 hT
      · exact Finset.disjoint_left.mp (hdisj_T 3 6 (by decide)) hz3 hT
      · exact hdisj_c 6 5 hT
      · exact Finset.disjoint_left.mp (hdisj_T 4 6 (by decide)) hz4 hT
      · exact hdisj_c 6 6 hT
      · exact Finset.disjoint_left.mp (hdisj_T 5 6 (by decide)) hz5 hT))
  obtain ⟨r7, hr7, hr7s⟩ := h6
  refine ⟨r7, hr7, ?_⟩
  rw [hr7s]
  ext z
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    rcases h with (((((((((((((rfl | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h) | rfl) | h
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
    · exact Or.inl ⟨3, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
    · exact Or.inl ⟨4, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact Or.inl ⟨5, rfl⟩
    · exact Or.inr (Or.inl (Or.inl (Or.inr h)))
    · exact Or.inl ⟨6, rfl⟩
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl ⟨7, rfl⟩
    · exact Or.inr (Or.inr h)
  · rintro (⟨i, rfl⟩ | h)
    · fin_cases i <;> simp
    · simp only [or_assoc] at h ⊢
      tauto

theorem splice_eight_cycle_to_path {c : Fin 8 → V}
    (hc : Function.Injective c)
    (T : Fin 8 → Finset V)
    (hg : ∀ i : Fin 8, EdgeGadget G (c i) (c (i + 1)) (T i))
    (hdisj_c : ∀ i : Fin 8, ∀ j : Fin 8, c j ∉ T i)
    (hdisj_T : ∀ i j : Fin 8, i ≠ j → Disjoint (T i) (T j)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧
      r.support.toFinset = Finset.univ.image c ∪ Finset.univ.biUnion T := by
  have hg7 : ∀ i : Fin 7, EdgeGadget G (c i.castSucc) (c i.succ) (T i.castSucc) := fun i => by
    have : i.castSucc + 1 = i.succ := by fin_cases i <;> decide
    simpa [this] using hg i.castSucc
  obtain ⟨r, hr, hrs⟩ := splice_seven_edge_gadgets G hc (fun i => T i.castSucc) hg7
    (fun i j => hdisj_c i.castSucc j)
    (fun i j hij => hdisj_T i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
  have hS : r.support.toFinset ∪ T 7 = Finset.univ.image c ∪ Finset.univ.biUnion T := by
    rw [hrs]; ext z
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ((hc' | ht) | h7)
      · exact Or.inl hc'
      · rcases ht with ((((((h | h) | h) | h) | h) | h) | h)
        · exact Or.inr ⟨0, h⟩
        · exact Or.inr ⟨1, h⟩
        · exact Or.inr ⟨2, h⟩
        · exact Or.inr ⟨3, h⟩
        · exact Or.inr ⟨4, h⟩
        · exact Or.inr ⟨5, h⟩
        · exact Or.inr ⟨6, h⟩
      · exact Or.inr ⟨7, h7⟩
    · rintro (hc' | ⟨i, hi⟩)
      · exact Or.inl (Or.inl hc')
      · fin_cases i <;> tauto
  by_cases hT7 : T 7 = ∅
  · refine ⟨c 0, c 7, r, hr, ?_⟩
    rw [← hS, hT7, Finset.union_empty]
  ·
    have hg7_eq : EdgeGadget G (c 7) (c 0) (T 7) := by
      have h7eq : (7 : Fin 8) + 1 = 0 := by decide
      simpa [h7eq] using hg 7
    obtain ⟨g7, hg7p, hg7s⟩ := hg7_eq
    have hc70 : c 7 ≠ c 0 := fun h => absurd (hc h) (by decide)
    have hpeel : ∀ {a b : V} (g : G.Walk a b), a ≠ b → a ∉ T 7 → b ∉ T 7 → g.IsPath → g.support.toFinset = {a, b} ∪ T 7 →
        (∃ u w : V, ∃ q : G.Walk u w, q.IsPath ∧ G.Adj a u ∧ q.support.toFinset = T 7) ∨ T 7 = ∅ := by
      intro a b g hab ha_not hb_not hgp hgs
      cases g with
      | nil => exact absurd rfl hab
      | @cons _ u _ hau rest =>
        cases hrev : rest.reverse with
        | nil =>
          right
          have hrest_nil : rest = SimpleGraph.Walk.nil := by
            have := congrArg SimpleGraph.Walk.reverse hrev; simpa using this
          subst hrest_nil
          ext z; simp only [Finset.notMem_empty, iff_false]
          intro hz
          have : z ∈ ({a, b} : Finset V) := by
            have h1 : z ∈ (SimpleGraph.Walk.cons hau SimpleGraph.Walk.nil).support.toFinset := by
              rw [hgs]; exact Finset.mem_union_right _ hz
            simpa using h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl
          · exact ha_not hz
          · exact hb_not hz
        | @cons _ w _ hbw q_rev =>
          left
          let q := q_rev.reverse
          have hq_nodup : q.support.Nodup := by
            have hnod : (SimpleGraph.Walk.cons hbw q_rev).support.Nodup := by
              rw [← hrev, SimpleGraph.Walk.support_reverse]
              have := hgp.support_nodup
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at this
              exact List.nodup_reverse.mpr this.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
            rw [SimpleGraph.Walk.support_reverse]
            exact List.nodup_reverse.mpr hnod.2
          refine ⟨u, w, q, (SimpleGraph.Walk.isPath_def _).mpr hq_nodup, hau, ?_⟩
          have hmem_rest : ∀ t, t ∈ rest.support ↔ t = b ∨ t ∈ q.support := by
            intro t
            have h1 : t ∈ rest.support ↔ t ∈ rest.reverse.support := by
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
            rw [h1, hrev, SimpleGraph.Walk.support_cons, List.mem_cons,
                SimpleGraph.Walk.support_reverse, List.mem_reverse]
          have hnod_all : (SimpleGraph.Walk.cons hau rest).support.Nodup := hgp.support_nodup
          have ha_not_q : a ∉ q.support := by
            intro hz; rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod_all
            exact hnod_all.1 ((hmem_rest a).mpr (Or.inr hz))
          have hb_not_q : b ∉ q.support := by
            have hnod : (SimpleGraph.Walk.cons hbw q_rev).support.Nodup := by
              rw [← hrev, SimpleGraph.Walk.support_reverse]
              rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod_all
              exact List.nodup_reverse.mpr hnod_all.2
            rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnod
            intro hz; rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
            exact hnod.1 hz
          ext z; rw [List.mem_toFinset]
          constructor
          · intro hz
            have h : z ∈ (SimpleGraph.Walk.cons hau rest).support.toFinset := by
              rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons]
              exact Or.inr ((hmem_rest z).mpr (Or.inr hz))
            rw [hgs] at h
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with (rfl | rfl) | hT
            · exact absurd hz ha_not_q
            · exact absurd hz hb_not_q
            · exact hT
          · intro hz
            have h : z ∈ (SimpleGraph.Walk.cons hau rest).support.toFinset := by
              rw [hgs]; exact Finset.mem_union_right _ hz
            rw [List.mem_toFinset, SimpleGraph.Walk.support_cons, List.mem_cons, hmem_rest] at h
            rcases h with rfl | rfl | hq'
            · exact absurd hz ha_not
            · exact absurd hz hb_not
            · exact hq'
    rcases hpeel g7 hc70 (hdisj_c 7 7) (hdisj_c 7 0) hg7p hg7s with ⟨u, w, q, hq_path, h7u, hq_eq⟩ | hempty
    · have hdisj_rq : Disjoint r.support.toFinset q.support.toFinset := by
        rw [hrs, hq_eq, Finset.disjoint_left]
        intro z hz hz7
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨j, rfl⟩ | ht
        · exact hdisj_c 7 j hz7
        · rcases ht with ((((((h | h) | h) | h) | h) | h) | h)
          · exact Finset.disjoint_left.mp (hdisj_T 0 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 1 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 2 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 3 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 4 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 5 7 (by decide)) h hz7
          · exact Finset.disjoint_left.mp (hdisj_T 6 7 (by decide)) h hz7
      obtain ⟨rf, hrf, hrfs⟩ := path_append_edge G r hr q hq_path hdisj_rq h7u
      refine ⟨c 0, w, rf, hrf, ?_⟩
      rw [hrfs, hq_eq, hS]
    · exact absurd hempty hT7

end ForestCoverBipartiteF5P3B8

theorem exists_inj_of_hall_le_four {α : Type*} [DecidableEq α] :
    ∀ {k : ℕ} (_hk : k ≤ 4) (E : Fin k → Finset α)
      (_h2 : ∀ i : Fin k, 2 ≤ (E i).card)
      (_h3 : ∀ i j l : Fin k, i ≠ j → i ≠ l → j ≠ l → 3 ≤ (E i ∪ E j ∪ E l).card)
      (_h4 : ∀ i j l m : Fin k, i ≠ j → i ≠ l → i ≠ m → j ≠ l → j ≠ m → l ≠ m →
        4 ≤ (E i ∪ E j ∪ E l ∪ E m).card),
      ∃ f : Fin k → α, Function.Injective f ∧ ∀ i : Fin k, f i ∈ E i
  | 0, _, _, _, _, _ =>
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | 1, _, E, h2, _, _ => by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by have := h2 0; omega : 0 < (E 0).card)
    refine ⟨fun _ => x0, fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
    fin_cases i; exact hx0
  | 2, _, E, h2, _, _ => by
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by have := h2 0; omega : 0 < (E 0).card)
    have h1 : 0 < ((E 1).erase x0).card := by
      have := h2 1
      have hle : (E 1).card - 1 ≤ ((E 1).erase x0).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp h1
    refine ⟨![x0, x1], ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Finset.ne_of_mem_erase hx1, (Finset.ne_of_mem_erase hx1).symm]
    · intro i; fin_cases i
      · exact hx0
      · exact Finset.mem_of_mem_erase hx1
  | 3, _, E, h2, h3, _ => by
    have hhall : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion E).card := by
      intro s
      have hsc : s.card ≤ 3 := by simpa using Finset.card_le_univ s
      by_cases h0 : s.card = 0
      · rw [h0]; exact Nat.zero_le _
      · by_cases h1 : s.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          simp only [Finset.card_singleton, Finset.singleton_biUnion]
          exact le_trans (by decide : 1 ≤ 2) (h2 i)
        · by_cases h2' : s.card = 2
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2'
            have hle : (E i).card ≤ (({i, j} : Finset (Fin 3)).biUnion E).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp))
            rw [Finset.card_pair hij]
            exact le_trans (h2 i) hle
          · have h3' : s.card = 3 := by omega
            have hs : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h3')
            rw [hs]
            have hsub : E 0 ∪ E 1 ∪ E 2 ⊆ Finset.univ.biUnion E := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (h | h) | h
              · exact ⟨0, h⟩
              · exact ⟨1, h⟩
              · exact ⟨2, h⟩
            exact le_trans (h3 0 1 2 (by decide) (by decide) (by decide)) (Finset.card_le_card hsub)
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hhall
  | 4, _, E, h2, h3, h4 => by
    have hhall : ∀ s : Finset (Fin 4), s.card ≤ (s.biUnion E).card := by
      intro s
      have hsc : s.card ≤ 4 := by simpa using Finset.card_le_univ s
      by_cases h0 : s.card = 0
      · rw [h0]; exact Nat.zero_le _
      · by_cases h1 : s.card = 1
        · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          simp only [Finset.card_singleton, Finset.singleton_biUnion]
          exact le_trans (by decide : 1 ≤ 2) (h2 i)
        · by_cases h2' : s.card = 2
          · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2'
            have hle : (E i).card ≤ (({i, j} : Finset (Fin 4)).biUnion E).card :=
              Finset.card_le_card (Finset.subset_biUnion_of_mem E (by simp))
            rw [Finset.card_pair hij]
            exact le_trans (h2 i) hle
          · by_cases h3' : s.card = 3
            ·
              obtain ⟨m, hm⟩ := Finset.card_eq_one.mp
                (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, h3'] :
                  (Finset.univ \ s).card = 1)
              have hms : m ∉ s := (Finset.mem_sdiff.mp (hm ▸ Finset.mem_singleton_self m)).2
              have hmem : ∀ x : Fin 4, x ≠ m → x ∈ s := fun x hx => by
                by_contra hxs
                have : x ∈ Finset.univ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxs⟩
                rw [hm, Finset.mem_singleton] at this; exact hx this
              rw [h3']
              fin_cases m
              · refine le_trans (h3 1 2 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 2 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 1 3 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨3, hmem 3 (by decide), h⟩
              · refine le_trans (h3 0 1 2 (by decide) (by decide) (by decide)) (Finset.card_le_card ?_)
                intro x hx; simp only [Finset.mem_union, Finset.mem_biUnion] at hx ⊢
                rcases hx with (h | h) | h
                · exact ⟨0, hmem 0 (by decide), h⟩
                · exact ⟨1, hmem 1 (by decide), h⟩
                · exact ⟨2, hmem 2 (by decide), h⟩
            · have h4' : s.card = 4 := by omega
              have hs : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using h4')
              rw [hs]
              have hsub : E 0 ∪ E 1 ∪ E 2 ∪ E 3 ⊆ Finset.univ.biUnion E := by
                intro x hx
                simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hx ⊢
                rcases hx with ((h | h) | h) | h
                · exact ⟨0, h⟩
                · exact ⟨1, h⟩
                · exact ⟨2, h⟩
                · exact ⟨3, h⟩
              exact le_trans (h4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
                (Finset.card_le_card hsub)
    exact (Finset.all_card_le_biUnion_card_iff_exists_injective E).mp hhall
  | _ + 5, hk, _, _, _, _ => by omega

namespace ForestCoverBipartiteF5P3Ham

open ForestCoverBipartiteF5P3 ForestCoverBipartiteF5P3Graph ForestCoverBipartiteF5P3B8

def finsetToMask (S : Finset (Fin 8)) : Nat :=
  (if (0 : Fin 8) ∈ S then 1 else 0) + (if (1 : Fin 8) ∈ S then 2 else 0) +
  (if (2 : Fin 8) ∈ S then 4 else 0) + (if (3 : Fin 8) ∈ S then 8 else 0) +
  (if (4 : Fin 8) ∈ S then 16 else 0) + (if (5 : Fin 8) ∈ S then 32 else 0) +
  (if (6 : Fin 8) ∈ S then 64 else 0) + (if (7 : Fin 8) ∈ S then 128 else 0)

lemma finsetToMask_lt (S : Finset (Fin 8)) : finsetToMask S < 256 := by
  unfold finsetToMask; split_ifs <;> omega

lemma hasBit_finsetToMask (S : Finset (Fin 8)) (i : Fin 8) :
    hasBit (finsetToMask S) i = decide (i ∈ S) := by
  have hb : ∀ (a b c d e g h k : Nat),
      a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 → e ≤ 1 → g ≤ 1 → h ≤ 1 → k ≤ 1 →
      ∀ j : Fin 8,
        ((a + 2 * b + 4 * c + 8 * d + 16 * e + 32 * g + 64 * h + 128 * k) >>> j.val) &&& 1 =
        (match j.val with
         | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => g | 6 => h | _ => k) := by
    intro a b c d e g h k ha hb hc hd he hg hh hk j
    fin_cases j <;> simp only [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow] <;> omega
  have hval := hb
    (if (0 : Fin 8) ∈ S then 1 else 0) (if (1 : Fin 8) ∈ S then 1 else 0)
    (if (2 : Fin 8) ∈ S then 1 else 0) (if (3 : Fin 8) ∈ S then 1 else 0)
    (if (4 : Fin 8) ∈ S then 1 else 0) (if (5 : Fin 8) ∈ S then 1 else 0)
    (if (6 : Fin 8) ∈ S then 1 else 0) (if (7 : Fin 8) ∈ S then 1 else 0)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) i
  have hmask : finsetToMask S =
      (if (0 : Fin 8) ∈ S then 1 else 0) + 2 * (if (1 : Fin 8) ∈ S then 1 else 0) +
      4 * (if (2 : Fin 8) ∈ S then 1 else 0) + 8 * (if (3 : Fin 8) ∈ S then 1 else 0) +
      16 * (if (4 : Fin 8) ∈ S then 1 else 0) + 32 * (if (5 : Fin 8) ∈ S then 1 else 0) +
      64 * (if (6 : Fin 8) ∈ S then 1 else 0) + 128 * (if (7 : Fin 8) ∈ S then 1 else 0) := by
    unfold finsetToMask; split_ifs <;> omega
  have hbit : ∀ (p : Prop) [Decidable p], ((if p then (1 : Nat) else 0) == 1) = decide p := by
    intro p _; by_cases hp : p <;> simp [hp]
  simp only [hasBit, hmask, hval]
  fin_cases i <;> exact hbit _

lemma pop8_finsetToMask (S : Finset (Fin 8)) : pop8 (finsetToMask S) = S.card := by
  unfold pop8
  simp only [hasBit_finsetToMask, decide_eq_true_eq]
  have : S.card = ∑ i : Fin 8, if i ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext i; simp
  rw [this, Fin.sum_univ_eight]

lemma p3GoodMask_eq_finsetToMask (m1 m2 : Nat) :
    p3GoodMask m1 m2 =
      finsetToMask (Finset.univ.filter (fun i : Fin 8 => p3GoodEdge m1 m2 i = true)) := by
  unfold p3GoodMask finsetToMask
  simp

lemma pop8_or_goodMask_eq_card_union {a b c d : Finset (Fin 8)} :
    pop8 (finsetToMask a ||| finsetToMask b) = (a ∪ b).card := by
  rw [← pop8_finsetToMask (a ∪ b)]
  congr 1
  apply eq_of_hasBit_eq
  · exact Nat.or_lt_two_pow (n := 8) (finsetToMask_lt a) (finsetToMask_lt b)
  · exact finsetToMask_lt (a ∪ b)
  · intro i
    rw [hasBit_or, hasBit_finsetToMask, hasBit_finsetToMask, hasBit_finsetToMask]
    simp

theorem p3_hamiltonian_path_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : Fin 8 → V} (hf : IsP3Copy G f)
    (hno5_ind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 4)
    (hno6 : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ 5)
    (hdegA : ∀ v : V, (∀ i : Fin 8, v ≠ f i) → 2 ≤ evenPop (p3Mask G f v))
    (hdegB : ∀ v : V, (∀ i : Fin 8, v ≠ f i) → 2 ≤ oddPop (p3Mask G f v))
    (hdeg5 : ∀ v : V, (∀ i : Fin 8, v ≠ f i) → 5 ≤ pop8 (p3Mask G f v))
    {k : ℕ} (hk : k ≤ 4)
    (u w : Fin k → V) (q : ∀ j : Fin k, G.Walk (u j) (w j))
    (hq : ∀ j : Fin k, (q j).IsPath)
    (hdisj_q : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (q j₁).support.toFinset (q j₂).support.toFinset)
    (hout_q : ∀ j : Fin k, ∀ i : Fin 8, f i ∉ (q j).support.toFinset)
    (hcov : ∀ v : V, (∀ i : Fin 8, v ≠ f i) → ∃ j : Fin k, v ∈ (q j).support.toFinset)
    (hind_u : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  classical
  have hc8_adj : ∀ i : Fin 8, G.Adj (f (c8 i)) (f (c8 (i + 1))) := fun i =>
    (hf.2 (c8 i) (c8 (i + 1))).mpr (c8_is_cycle i)
  have hu_mem : ∀ j : Fin k, u j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).start_mem_support
  have hw_mem : ∀ j : Fin k, w j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).end_mem_support
  have hu_out : ∀ j : Fin k, ∀ i : Fin 8, u j ≠ f i := fun j i heq =>
    hout_q j i (heq ▸ hu_mem j)
  have hw_out : ∀ j : Fin k, ∀ i : Fin 8, w j ≠ f i := fun j i heq =>
    hout_q j i (heq ▸ hw_mem j)
  have hu_ne : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → u j₁ ≠ u j₂ := fun j₁ j₂ hne heq =>
    Finset.disjoint_left.mp (hdisj_q j₁ j₂ hne) (hu_mem j₁) (by rw [heq]; exact hu_mem j₂)
  have hm : ∀ j : Fin k, isP3Valid (p3Mask G f (u j)) = true := fun j =>
    p3_ext_mask_valid G hf hno6 (hu_out j) (hdegA _ (hu_out j)) (hdegB _ (hu_out j)) (hdeg5 _ (hu_out j))
  have hn : ∀ j : Fin k, isP3Valid (p3Mask G f (w j)) = true := fun j =>
    p3_ext_mask_valid G hf hno6 (hw_out j) (hdegA _ (hw_out j)) (hdegB _ (hw_out j)) (hdeg5 _ (hw_out j))
  let E : Fin k → Finset (Fin 8) := fun j =>
    Finset.univ.filter (fun i : Fin 8 => p3GoodEdge (p3Mask G f (u j)) (p3Mask G f (w j)) i = true)
  have hE_mask : ∀ j : Fin k, finsetToMask (E j) = p3GoodMask (p3Mask G f (u j)) (p3Mask G f (w j)) :=
    fun j => (p3GoodMask_eq_finsetToMask _ _).symm
  have hor_eq : ∀ A B : Finset (Fin 8), finsetToMask A ||| finsetToMask B = finsetToMask (A ∪ B) := by
    intro A B
    apply eq_of_hasBit_eq
    · exact Nat.or_lt_two_pow (n := 8) (finsetToMask_lt A) (finsetToMask_lt B)
    · exact finsetToMask_lt (A ∪ B)
    · intro i
      rw [hasBit_or, hasBit_finsetToMask, hasBit_finsetToMask, hasBit_finsetToMask]
      simp
  have hE2 : ∀ j : Fin k, 2 ≤ (E j).card := fun j => by
    have hpop := p3_valid_good_ge_two (hm j) (hn j)
    rw [p3GoodMask_eq_finsetToMask, pop8_finsetToMask] at hpop
    exact hpop
  have hE3 : ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      3 ≤ (E j1 ∪ E j2 ∪ E j3).card := by
    intro j1 j2 j3 h12 h13 h23
    by_contra hlt
    have hle2 : pop8 (p3GoodMask (p3Mask G f (u j1)) (p3Mask G f (w j1)) |||
                      p3GoodMask (p3Mask G f (u j2)) (p3Mask G f (w j2)) |||
                      p3GoodMask (p3Mask G f (u j3)) (p3Mask G f (w j3))) ≤ 2 := by
      rw [← hE_mask j1, ← hE_mask j2, ← hE_mask j3, hor_eq, hor_eq, pop8_finsetToMask]
      omega
    exact p3_no_three_bad_pairs G hf hno5_ind
      (hu_ne j1 j2 h12) (hu_ne j1 j3 h13) (hu_ne j2 j3 h23)
      (hind_u j1 j2 h12) (hind_u j1 j3 h13) (hind_u j2 j3 h23)
      (hu_out j1) (hu_out j2) (hu_out j3)
      (hm j1) (hn j1) (hm j2) (hn j2) (hm j3) (hn j3) hle2
  have hE4 : ∀ j1 j2 j3 j4 : Fin k,
      j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
      4 ≤ (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card := by
    intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
    by_contra hlt
    have hle3 : pop8 (p3GoodMask (p3Mask G f (u j1)) (p3Mask G f (w j1)) |||
                      p3GoodMask (p3Mask G f (u j2)) (p3Mask G f (w j2)) |||
                      p3GoodMask (p3Mask G f (u j3)) (p3Mask G f (w j3)) |||
                      p3GoodMask (p3Mask G f (u j4)) (p3Mask G f (w j4))) ≤ 3 := by
      rw [← hE_mask j1, ← hE_mask j2, ← hE_mask j3, ← hE_mask j4, hor_eq, hor_eq, hor_eq, pop8_finsetToMask]
      omega
    exact p3_no_four_bad_pairs G hf hno5_ind
      (hu_ne j1 j2 h12) (hu_ne j1 j3 h13) (hu_ne j1 j4 h14)
      (hu_ne j2 j3 h23) (hu_ne j2 j4 h24) (hu_ne j3 j4 h34)
      (hind_u j1 j2 h12) (hind_u j1 j3 h13) (hind_u j1 j4 h14)
      (hind_u j2 j3 h23) (hind_u j2 j4 h24) (hind_u j3 j4 h34)
      (hu_out j1) (hu_out j2) (hu_out j3) (hu_out j4)
      (hm j1) (hn j1) (hm j2) (hn j2) (hm j3) (hn j3) (hm j4) (hn j4) hle3
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := exists_inj_of_hall_le_four hk E hE2 hE3 hE4
  let c : Fin 8 → V := fun i => f (c8 i)
  have hc_inj : Function.Injective c := hf.1.comp c8_injective
  let T : Fin 8 → Finset V := fun i =>
    if h : ∃ j : Fin k, σ j = i then (q (Classical.choose h)).support.toFinset else ∅
  have hT_eq : ∀ j : Fin k, T (σ j) = (q j).support.toFinset := fun j => by
    have h : ∃ j' : Fin k, σ j' = σ j := ⟨j, rfl⟩
    simp only [T, dif_pos h]
    have hch : Classical.choose h = j := hσ_inj (Classical.choose_spec h)
    rw [hch]
  have hg : ∀ i : Fin 8, EdgeGadget G (c i) (c (i + 1)) (T i) := fun i => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]
      set j := Classical.choose h
      have hj : σ j = i := Classical.choose_spec h
      have hgood : p3GoodEdge (p3Mask G f (u j)) (p3Mask G f (w j)) i = true := by
        have := hσ_mem j
        rw [hj] at this
        exact (Finset.mem_filter.mp this).2
      unfold p3GoodEdge at hgood
      simp only [Bool.or_eq_true, Bool.and_eq_true, hasBit_p3Mask_eq_true] at hgood
      have hne_c : c i ≠ c (i + 1) := fun heq => (hc8_adj i).ne heq
      rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact edgeGadget_splice G (q j) (hq j) (hout_q j (c8 i)) (hout_q j (c8 (i + 1)))
          hne_c h1.symm h2
      · have hrev_supp : (q j).reverse.support.toFinset = (q j).support.toFinset := by
          ext z; simp [SimpleGraph.Walk.support_reverse]
        rw [← hrev_supp]
        exact edgeGadget_splice G (q j).reverse (hq j).reverse
          (hrev_supp.symm ▸ hout_q j (c8 i)) (hrev_supp.symm ▸ hout_q j (c8 (i + 1)))
          hne_c h2.symm h1
    · simp only [T, dif_neg h]
      exact edgeGadget_direct G (hc8_adj i)
  have hdisj_c : ∀ i : Fin 8, ∀ l : Fin 8, c l ∉ T i := fun i l => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]; exact hout_q _ (c8 l)
    · simp only [T, dif_neg h]; exact Finset.notMem_empty _
  have hdisj_T : ∀ i₁ i₂ : Fin 8, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂) := fun i₁ i₂ hne => by
    by_cases h1 : ∃ j : Fin k, σ j = i₁ <;> by_cases h2 : ∃ j : Fin k, σ j = i₂
    · simp only [T, dif_pos h1, dif_pos h2]
      have hjne : Classical.choose h1 ≠ Classical.choose h2 := fun heq =>
        hne ((Classical.choose_spec h1).symm.trans (by rw [heq]; exact Classical.choose_spec h2))
      exact hdisj_q _ _ hjne
    · simp only [T, dif_pos h1, dif_neg h2, Finset.disjoint_empty_right]
    · simp only [T, dif_neg h1, dif_pos h2, Finset.disjoint_empty_left]
    · simp only [T, dif_neg h1, dif_neg h2, Finset.disjoint_empty_left]
  obtain ⟨a, b, r, hr, hrs⟩ := splice_eight_cycle_to_path G hc_inj T hg hdisj_c hdisj_T
  refine ⟨a, b, r, hr, ?_⟩
  rw [hrs]
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases hv : ∃ i : Fin 8, v = f i
  · obtain ⟨i, rfl⟩ := hv
    obtain ⟨l, hl⟩ := c8_surjective i
    exact Or.inl ⟨l, by simp [c, hl]⟩
  · push Not at hv
    obtain ⟨j, hj⟩ := hcov v hv
    exact Or.inr ⟨σ j, by rwa [hT_eq j]⟩

end ForestCoverBipartiteF5P3Ham

end F5P3Close
