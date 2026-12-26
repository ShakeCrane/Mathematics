-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K44HallClose

def EvenIdx : Finset (Fin 8) := {0, 2, 4, 6}
def OddIdx : Finset (Fin 8) := {1, 3, 5, 7}

def GoodEdge (U W : Finset (Fin 8)) (i : Fin 8) : Prop :=
  (i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)

instance (U W : Finset (Fin 8)) (i : Fin 8) : Decidable (GoodEdge U W i) :=
  inferInstanceAs (Decidable ((i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)))

def edgeSet (U W : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter (GoodEdge U W)

def Valid0 (S : Finset (Fin 8)) : Prop :=
  1 ≤ (S ∩ EvenIdx).card ∧ 1 ≤ (S ∩ OddIdx).card ∧ 4 ≤ S.card ∧
  ((S ∩ EvenIdx).card = 1 → (S ∩ OddIdx).card = 4) ∧
  ((S ∩ OddIdx).card = 1 → (S ∩ EvenIdx).card = 4)

def Q3Valid (S : Finset (Fin 8)) : Prop :=
  2 ≤ (S ∩ EvenIdx).card ∧ 2 ≤ (S ∩ OddIdx).card ∧ 5 ≤ S.card

def Ge6Valid (S : Finset (Fin 8)) : Prop :=
  Q3Valid S ∧ ((S ∩ EvenIdx).card = 4 ∨ (S ∩ OddIdx).card = 4 ∨
    (3 ≤ (S ∩ EvenIdx).card ∧ 3 ≤ (S ∩ OddIdx).card))

def maxW (U E : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter fun j => (j - 1 ∈ U → j - 1 ∈ E) ∧ (j + 1 ∈ U → j ∈ E)

lemma subset_maxW {U W E : Finset (Fin 8)} (h : edgeSet U W ⊆ E) : W ⊆ maxW U E := by
  intro j hj
  simp only [maxW, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hU
    apply h
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge]
    left; exact ⟨hU, by simpa using hj⟩
  · intro hU
    apply h
    simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, GoodEdge]
    right; exact ⟨hU, hj⟩

lemma valid0_mono {W W' : Finset (Fin 8)} (hsub : W ⊆ W') (h : Valid0 W) : Valid0 W' := by
  have he : (W ∩ EvenIdx).card ≤ (W' ∩ EvenIdx).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have ho : (W ∩ OddIdx).card ≤ (W' ∩ OddIdx).card :=
    Finset.card_le_card (Finset.inter_subset_inter_right hsub)
  have hle_e : (W' ∩ EvenIdx).card ≤ 4 := by
    calc (W' ∩ EvenIdx).card ≤ EvenIdx.card := Finset.card_le_card Finset.inter_subset_right
      _ = 4 := by decide
  have hle_o : (W' ∩ OddIdx).card ≤ 4 := by
    calc (W' ∩ OddIdx).card ≤ OddIdx.card := Finset.card_le_card Finset.inter_subset_right
      _ = 4 := by decide
  refine ⟨le_trans h.1 he, le_trans h.2.1 ho, le_trans h.2.2.1 (Finset.card_le_card hsub), ?_, ?_⟩
  · intro h1; have := h.2.2.2.1 (by have := h.1; omega); omega
  · intro h1; have := h.2.2.2.2 (by have := h.2.1; omega); omega

lemma valid0_maxW_of_edgeSet_subset {U W E : Finset (Fin 8)}
    (hW : Valid0 W) (hE : edgeSet U W ⊆ E) : Valid0 (maxW U E) :=
  valid0_mono (subset_maxW hE) hW

def shift (r : Fin 8) (S : Finset (Fin 8)) : Finset (Fin 8) :=
  S.image (fun x => x - r)

lemma mem_shift {r : Fin 8} {S : Finset (Fin 8)} {x : Fin 8} :
    x ∈ shift r S ↔ x + r ∈ S := by
  simp only [shift, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa using hy
  · intro h; exact ⟨x + r, h, by simp⟩

lemma card_shift (r : Fin 8) (S : Finset (Fin 8)) : (shift r S).card = S.card :=
  Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg (· + r) h)

lemma shift_inter (r : Fin 8) (S T : Finset (Fin 8)) :
    shift r (S ∩ T) = shift r S ∩ shift r T := by
  ext x; simp [mem_shift]

lemma shift_subset_iff {r : Fin 8} {S T : Finset (Fin 8)} :
    shift r S ⊆ shift r T ↔ S ⊆ T := by
  constructor
  · intro h x hx
    have h1 : x - r ∈ shift r S := mem_shift.mpr (by simpa using hx)
    have h2 := mem_shift.mp (h h1)
    simpa using h2
  · intro h x hx; exact mem_shift.mpr (h (mem_shift.mp hx))

lemma shift_eq_iff {r : Fin 8} {S T : Finset (Fin 8)} :
    shift r S = shift r T ↔ S = T := by
  constructor
  · intro h; ext x; have := Finset.ext_iff.mp h (x - r); simpa [mem_shift] using this
  · intro h; rw [h]

lemma edgeSet_shift (r : Fin 8) (U W : Finset (Fin 8)) :
    edgeSet (shift r U) (shift r W) = shift r (edgeSet U W) := by
  ext i
  simp only [edgeSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_shift, GoodEdge]
  have hadd : (i + 1) + r = (i + r) + 1 := by fin_cases i <;> fin_cases r <;> decide
  rw [hadd]

private lemma shift_inter_card (r : Fin 8) (S P Q : Finset (Fin 8))
    (h1 : ∀ x : Fin 8, r ∈ EvenIdx → (x ∈ P ↔ x + r ∈ P))
    (h2 : ∀ x : Fin 8, r ∉ EvenIdx → (x ∈ P ↔ x + r ∈ Q)) :
    (shift r S ∩ P).card = if r ∈ EvenIdx then (S ∩ P).card else (S ∩ Q).card := by
  by_cases hr : r ∈ EvenIdx
  · rw [ite_eq_left hr]
    refine Finset.card_bij (fun x _ => x + r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨mem_shift.mp hx1, (h1 x hr).mp hx2⟩
    · intro y hy; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      exact ⟨y - r, Finset.mem_inter.mpr ⟨mem_shift.mpr (by simpa using hy1),
        (h1 (y - r) hr).mpr (by simpa using hy2)⟩, by simp⟩
  · rw [ite_eq_right hr]
    refine Finset.card_bij (fun x _ => x + r) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    · intro x hx; obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨mem_shift.mp hx1, (h2 x hr).mp hx2⟩
    · intro y hy; obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
      exact ⟨y - r, Finset.mem_inter.mpr ⟨mem_shift.mpr (by simpa using hy1),
        (h2 (y - r) hr).mpr (by simpa using hy2)⟩, by simp⟩

lemma shift_inter_even (r : Fin 8) (S : Finset (Fin 8)) :
    (shift r S ∩ EvenIdx).card =
      if r ∈ EvenIdx then (S ∩ EvenIdx).card else (S ∩ OddIdx).card :=
  shift_inter_card r S EvenIdx OddIdx
    (fun x hr => by fin_cases r <;> fin_cases x <;> simp_all [EvenIdx])
    (fun x hr => by fin_cases r <;> fin_cases x <;> simp_all [EvenIdx, OddIdx])

lemma shift_inter_odd (r : Fin 8) (S : Finset (Fin 8)) :
    (shift r S ∩ OddIdx).card =
      if r ∈ EvenIdx then (S ∩ OddIdx).card else (S ∩ EvenIdx).card :=
  shift_inter_card r S OddIdx EvenIdx
    (fun x hr => by fin_cases r <;> fin_cases x <;> simp_all [EvenIdx, OddIdx])
    (fun x hr => by fin_cases r <;> fin_cases x <;> simp_all [EvenIdx, OddIdx])

lemma valid0_shift {r : Fin 8} {S : Finset (Fin 8)} (h : Valid0 S) : Valid0 (shift r S) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [shift_inter_even, shift_inter_odd, card_shift]
  · split_ifs; exact h.1; exact h.2.1
  · split_ifs; exact h.2.1; exact h.1
  · exact h.2.2.1
  · split_ifs; exact h.2.2.2.1; exact h.2.2.2.2
  · split_ifs; exact h.2.2.2.2; exact h.2.2.2.1

lemma q3Valid_shift {r : Fin 8} {S : Finset (Fin 8)} (h : Q3Valid S) : Q3Valid (shift r S) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [shift_inter_even, shift_inter_odd, card_shift]
  · split_ifs; exact h.1; exact h.2.1
  · split_ifs; exact h.2.1; exact h.1
  · exact h.2.2

lemma ge6Valid_shift {r : Fin 8} {S : Finset (Fin 8)} (h : Ge6Valid S) : Ge6Valid (shift r S) := by
  refine ⟨q3Valid_shift h.1, ?_⟩
  simp only [shift_inter_even, shift_inter_odd]
  split_ifs
  · exact h.2
  · rcases h.2 with h1 | h2 | ⟨h3, h4⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨h4, h3⟩)

lemma shift_parity_eq (r x y : Fin 8) :
    ((x ∈ EvenIdx ∧ y ∈ EvenIdx) ∨ (x ∈ OddIdx ∧ y ∈ OddIdx)) ↔
    ((x + r ∈ EvenIdx ∧ y + r ∈ EvenIdx) ∨ (x + r ∈ OddIdx ∧ y + r ∈ OddIdx)) := by
  fin_cases r <;> fin_cases x <;> fin_cases y <;> decide

lemma shift_opp_parity (r x y : Fin 8) :
    ((x ∈ EvenIdx ∧ y ∈ OddIdx) ∨ (x ∈ OddIdx ∧ y ∈ EvenIdx)) ↔
    ((x + r ∈ EvenIdx ∧ y + r ∈ OddIdx) ∨ (x + r ∈ OddIdx ∧ y + r ∈ EvenIdx)) := by
  fin_cases r <;> fin_cases x <;> fin_cases y <;> decide

def maskOf (S : Finset (Fin 8)) : Nat :=
  (if (0 : Fin 8) ∈ S then 1 else 0) |||
  (if (1 : Fin 8) ∈ S then 2 else 0) |||
  (if (2 : Fin 8) ∈ S then 4 else 0) |||
  (if (3 : Fin 8) ∈ S then 8 else 0) |||
  (if (4 : Fin 8) ∈ S then 16 else 0) |||
  (if (5 : Fin 8) ∈ S then 32 else 0) |||
  (if (6 : Fin 8) ∈ S then 64 else 0) |||
  (if (7 : Fin 8) ∈ S then 128 else 0)

def bit (m : Nat) (i : Fin 8) : Bool := m.testBit i.val

private lemma testBit_ite_pow (p : Prop) [Decidable p] (v k : Nat) :
    (if p then v else 0).testBit k = (decide p && v.testBit k) := by
  by_cases h : p <;> simp [h]

lemma bit_maskOf (S : Finset (Fin 8)) (i : Fin 8) : bit (maskOf S) i = decide (i ∈ S) := by
  unfold bit maskOf
  simp only [Nat.testBit_or, testBit_ite_pow]
  have h1 : ∀ b : Fin 8, (1 : Nat).testBit b.val = decide (b = 0) := by decide
  have h2 : ∀ b : Fin 8, (2 : Nat).testBit b.val = decide (b = 1) := by decide
  have h4 : ∀ b : Fin 8, (4 : Nat).testBit b.val = decide (b = 2) := by decide
  have h8 : ∀ b : Fin 8, (8 : Nat).testBit b.val = decide (b = 3) := by decide
  have h16 : ∀ b : Fin 8, (16 : Nat).testBit b.val = decide (b = 4) := by decide
  have h32 : ∀ b : Fin 8, (32 : Nat).testBit b.val = decide (b = 5) := by decide
  have h64 : ∀ b : Fin 8, (64 : Nat).testBit b.val = decide (b = 6) := by decide
  have h128 : ∀ b : Fin 8, (128 : Nat).testBit b.val = decide (b = 7) := by decide
  rw [h1 i, h2 i, h4 i, h8 i, h16 i, h32 i, h64 i, h128 i]
  fin_cases i <;> simp

lemma maskOf_lt (S : Finset (Fin 8)) : maskOf S < 256 := by
  unfold maskOf
  have : ∀ (c0 c1 c2 c3 c4 c5 c6 c7 : Bool),
      ((if c0 then 1 else 0) ||| (if c1 then 2 else 0) ||| (if c2 then 4 else 0) |||
        (if c3 then 8 else 0) ||| (if c4 then 16 else 0) ||| (if c5 then 32 else 0) |||
        (if c6 then 64 else 0) ||| (if c7 then 128 else 0)) < 256 := by decide
  exact by
    have h := this (decide ((0 : Fin 8) ∈ S)) (decide ((1 : Fin 8) ∈ S)) (decide ((2 : Fin 8) ∈ S))
      (decide ((3 : Fin 8) ∈ S)) (decide ((4 : Fin 8) ∈ S)) (decide ((5 : Fin 8) ∈ S))
      (decide ((6 : Fin 8) ∈ S)) (decide ((7 : Fin 8) ∈ S))
    simpa only [decide_eq_true_eq] using h

def popE (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 2 then 1 else 0) +
  (if m.testBit 4 then 1 else 0) + (if m.testBit 6 then 1 else 0)

def popO (m : Nat) : Nat :=
  (if m.testBit 1 then 1 else 0) + (if m.testBit 3 then 1 else 0) +
  (if m.testBit 5 then 1 else 0) + (if m.testBit 7 then 1 else 0)

lemma popE_eq (S : Finset (Fin 8)) : popE (maskOf S) = (S ∩ EvenIdx).card := by
  unfold popE
  have tb : ∀ (i : Fin 8), (maskOf S).testBit i.val = decide (i ∈ S) := fun i => bit_maskOf S i
  have b0 : (maskOf S).testBit 0 = decide ((0 : Fin 8) ∈ S) := tb 0
  have b2 : (maskOf S).testBit 2 = decide ((2 : Fin 8) ∈ S) := tb 2
  have b4 : (maskOf S).testBit 4 = decide ((4 : Fin 8) ∈ S) := tb 4
  have b6 : (maskOf S).testBit 6 = decide ((6 : Fin 8) ∈ S) := tb 6
  rw [b0, b2, b4, b6]
  have hc : (S ∩ EvenIdx).card =
      ((EvenIdx : Finset (Fin 8)).filter (· ∈ S)).card := by
    congr 1; ext x; simp [and_comm]
  rw [hc, EvenIdx]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all

lemma popO_eq (S : Finset (Fin 8)) : popO (maskOf S) = (S ∩ OddIdx).card := by
  unfold popO
  have tb : ∀ (i : Fin 8), (maskOf S).testBit i.val = decide (i ∈ S) := fun i => bit_maskOf S i
  have b1 : (maskOf S).testBit 1 = decide ((1 : Fin 8) ∈ S) := tb 1
  have b3 : (maskOf S).testBit 3 = decide ((3 : Fin 8) ∈ S) := tb 3
  have b5 : (maskOf S).testBit 5 = decide ((5 : Fin 8) ∈ S) := tb 5
  have b7 : (maskOf S).testBit 7 = decide ((7 : Fin 8) ∈ S) := tb 7
  rw [b1, b3, b5, b7]
  have hc : (S ∩ OddIdx).card =
      ((OddIdx : Finset (Fin 8)).filter (· ∈ S)).card := by
    congr 1; ext x; simp [and_comm]
  rw [hc, OddIdx]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  split_ifs <;> simp_all

def valid0B (m : Nat) : Bool :=
  let e := popE m; let o := popO m
  e ≥ 1 && o ≥ 1 && e + o ≥ 4 && (e != 1 || o == 4) && (o != 1 || e == 4)

def q3ValidB (m : Nat) : Bool :=
  let e := popE m; let o := popO m
  e ≥ 2 && o ≥ 2 && e + o ≥ 5

def ge6ValidB (m : Nat) : Bool :=
  let e := popE m; let o := popO m
  q3ValidB m && (e == 4 || o == 4 || (e ≥ 3 && o ≥ 3))

def maxWOK (u e : Nat) : Bool :=
  valid0B (
    (if !(u.testBit 7 && !e.testBit 7) && !(u.testBit 1 && !e.testBit 0) then 1 else 0) |||
    (if !(u.testBit 0 && !e.testBit 0) && !(u.testBit 2 && !e.testBit 1) then 2 else 0) |||
    (if !(u.testBit 1 && !e.testBit 1) && !(u.testBit 3 && !e.testBit 2) then 4 else 0) |||
    (if !(u.testBit 2 && !e.testBit 2) && !(u.testBit 4 && !e.testBit 3) then 8 else 0) |||
    (if !(u.testBit 3 && !e.testBit 3) && !(u.testBit 5 && !e.testBit 4) then 16 else 0) |||
    (if !(u.testBit 4 && !e.testBit 4) && !(u.testBit 6 && !e.testBit 5) then 32 else 0) |||
    (if !(u.testBit 5 && !e.testBit 5) && !(u.testBit 7 && !e.testBit 6) then 64 else 0) |||
    (if !(u.testBit 6 && !e.testBit 6) && !(u.testBit 0 && !e.testBit 7) then 128 else 0))

private lemma card_eq_parts (S : Finset (Fin 8)) :
    S.card = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := by
  have hun : (S ∩ EvenIdx) ∪ (S ∩ OddIdx) = S := by
    rw [← Finset.inter_union_distrib_left]
    have : EvenIdx ∪ OddIdx = Finset.univ := by decide
    rw [this, Finset.inter_univ]
  have hd : Disjoint (S ∩ EvenIdx) (S ∩ OddIdx) :=
    (by decide : Disjoint EvenIdx OddIdx).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card = ((S ∩ EvenIdx) ∪ (S ∩ OddIdx)).card := by rw [hun]
    _ = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := Finset.card_union_of_disjoint hd

lemma valid0B_of (S : Finset (Fin 8)) (h : Valid0 S) : valid0B (maskOf S) = true := by
  unfold valid0B
  rw [popE_eq, popO_eq]
  have hc := card_eq_parts S
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, ?_⟩, ?_⟩
  · by_cases hx : (S ∩ EvenIdx).card = 1
    · exact Or.inr (h4 hx)
    · exact Or.inl hx
  · by_cases hx : (S ∩ OddIdx).card = 1
    · exact Or.inr (h5 hx)
    · exact Or.inl hx

lemma q3ValidB_of (S : Finset (Fin 8)) (h : Q3Valid S) : q3ValidB (maskOf S) = true := by
  unfold q3ValidB
  rw [popE_eq, popO_eq]
  have hc := card_eq_parts S
  rcases h with ⟨h1, h2, h3⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma ge6ValidB_of (S : Finset (Fin 8)) (h : Ge6Valid S) : ge6ValidB (maskOf S) = true := by
  unfold ge6ValidB
  rw [q3ValidB_of S h.1, popE_eq, popO_eq]
  simp only [Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  rcases h.2 with h1 | h2 | h3
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h2)
  · exact Or.inr h3

lemma maskOf_maxW (U E : Finset (Fin 8)) :
    maskOf (maxW U E) =
      ((if !((maskOf U).testBit 7 && !(maskOf E).testBit 7) && !((maskOf U).testBit 1 && !(maskOf E).testBit 0) then 1 else 0) |||
       (if !((maskOf U).testBit 0 && !(maskOf E).testBit 0) && !((maskOf U).testBit 2 && !(maskOf E).testBit 1) then 2 else 0) |||
       (if !((maskOf U).testBit 1 && !(maskOf E).testBit 1) && !((maskOf U).testBit 3 && !(maskOf E).testBit 2) then 4 else 0) |||
       (if !((maskOf U).testBit 2 && !(maskOf E).testBit 2) && !((maskOf U).testBit 4 && !(maskOf E).testBit 3) then 8 else 0) |||
       (if !((maskOf U).testBit 3 && !(maskOf E).testBit 3) && !((maskOf U).testBit 5 && !(maskOf E).testBit 4) then 16 else 0) |||
       (if !((maskOf U).testBit 4 && !(maskOf E).testBit 4) && !((maskOf U).testBit 6 && !(maskOf E).testBit 5) then 32 else 0) |||
       (if !((maskOf U).testBit 5 && !(maskOf E).testBit 5) && !((maskOf U).testBit 7 && !(maskOf E).testBit 6) then 64 else 0) |||
       (if !((maskOf U).testBit 6 && !(maskOf E).testBit 6) && !((maskOf U).testBit 0 && !(maskOf E).testBit 7) then 128 else 0)) := by
  have bU : ∀ i : Fin 8, (maskOf U).testBit i.val = decide (i ∈ U) := fun i => bit_maskOf U i
  have bE : ∀ i : Fin 8, (maskOf E).testBit i.val = decide (i ∈ E) := fun i => bit_maskOf E i
  have hslot : ∀ (j jm jp : Fin 8), j - 1 = jm → j + 1 = jp →
      (j ∈ maxW U E ↔ (jm ∈ U → jm ∈ E) ∧ (jp ∈ U → j ∈ E)) := by
    intro j jm jp hm hp; simp [maxW, hm, hp]
  have h0 : ((maskOf U).testBit 7) = decide ((7 : Fin 8) ∈ U) := bU 7
  have h1 : ((maskOf U).testBit 0) = decide ((0 : Fin 8) ∈ U) := bU 0
  have h2 : ((maskOf U).testBit 1) = decide ((1 : Fin 8) ∈ U) := bU 1
  have h3 : ((maskOf U).testBit 2) = decide ((2 : Fin 8) ∈ U) := bU 2
  have h4 : ((maskOf U).testBit 3) = decide ((3 : Fin 8) ∈ U) := bU 3
  have h5 : ((maskOf U).testBit 4) = decide ((4 : Fin 8) ∈ U) := bU 4
  have h6 : ((maskOf U).testBit 5) = decide ((5 : Fin 8) ∈ U) := bU 5
  have h7 : ((maskOf U).testBit 6) = decide ((6 : Fin 8) ∈ U) := bU 6
  have e0 : ((maskOf E).testBit 0) = decide ((0 : Fin 8) ∈ E) := bE 0
  have e1 : ((maskOf E).testBit 1) = decide ((1 : Fin 8) ∈ E) := bE 1
  have e2 : ((maskOf E).testBit 2) = decide ((2 : Fin 8) ∈ E) := bE 2
  have e3 : ((maskOf E).testBit 3) = decide ((3 : Fin 8) ∈ E) := bE 3
  have e4 : ((maskOf E).testBit 4) = decide ((4 : Fin 8) ∈ E) := bE 4
  have e5 : ((maskOf E).testBit 5) = decide ((5 : Fin 8) ∈ E) := bE 5
  have e6 : ((maskOf E).testBit 6) = decide ((6 : Fin 8) ∈ E) := bE 6
  have e7 : ((maskOf E).testBit 7) = decide ((7 : Fin 8) ∈ E) := bE 7
  have step : ∀ (u1 e1 u2 e2 : Prop) [Decidable u1] [Decidable e1] [Decidable u2] [Decidable e2] (v : Nat),
      (if (u1 → e1) ∧ (u2 → e2) then v else 0) =
      (if !(decide u1 && !decide e1) && !(decide u2 && !decide e2) then v else 0) := by
    intro u1 e1 u2 e2 _ _ _ _ v
    by_cases a1 : u1 <;> by_cases b1 : e1 <;> by_cases a2 : u2 <;> by_cases b2 : e2 <;> simp [a1, b1, a2, b2]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, e0, e1, e2, e3, e4, e5, e6, e7]
  rw [← step, ← step, ← step, ← step, ← step, ← step, ← step, ← step]
  unfold maskOf
  simp only [hslot 0 7 1 (by decide) (by decide), hslot 1 0 2 (by decide) (by decide),
      hslot 2 1 3 (by decide) (by decide), hslot 3 2 4 (by decide) (by decide),
      hslot 4 3 5 (by decide) (by decide), hslot 5 4 6 (by decide) (by decide),
      hslot 6 5 7 (by decide) (by decide), hslot 7 6 0 (by decide) (by decide)]

lemma maxWOK_of {U W E : Finset (Fin 8)} (hW : Valid0 W) (hE : edgeSet U W ⊆ E) :
    maxWOK (maskOf U) (maskOf E) = true := by
  unfold maxWOK
  rw [← maskOf_maxW]
  exact valid0B_of _ (valid0_maxW_of_edgeSet_subset hW hE)

lemma maskOf_inj {S T : Finset (Fin 8)} (h : maskOf S = maskOf T) : S = T := by
  ext i
  have := congrArg (fun m => bit m i) h
  simpa [bit_maskOf] using this

private lemma exists_shift_pair (E : Finset (Fin 8)) (hE : E.card = 2) :
    ∃ r : Fin 8, shift r E = {0, 1} ∨ shift r E = {0, 2} ∨ shift r E = {0, 3} ∨ shift r E = {0, 4} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  have hmem : ∀ (r x y : Fin 8), shift r ({x, y} : Finset (Fin 8)) = {x - r, y - r} := by
    intro r x y; ext z; simp only [shift, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨w, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr rfl, rfl⟩
  have hgoal : ∀ a b : Fin 8, a ≠ b →
      ∃ r : Fin 8, ({a - r, b - r} : Finset (Fin 8)) = {0, 1} ∨
        ({a - r, b - r} : Finset (Fin 8)) = {0, 2} ∨
        ({a - r, b - r} : Finset (Fin 8)) = {0, 3} ∨
        ({a - r, b - r} : Finset (Fin 8)) = {0, 4} := by decide
  obtain ⟨r, hr⟩ := hgoal a b hab
  exact ⟨r, by simpa [hmem] using hr⟩

private lemma exists_shift_triple (E : Finset (Fin 8)) (hE : E.card = 3) :
    ∃ r : Fin 8,
      shift r E = {0, 1, 2} ∨ shift r E = {0, 1, 3} ∨ shift r E = {0, 1, 4} ∨
      shift r E = {0, 1, 5} ∨ shift r E = {0, 1, 6} ∨ shift r E = {0, 2, 4} ∨
      shift r E = {0, 2, 5} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hE
  have hmem : ∀ (r x y z : Fin 8), shift r ({x, y, z} : Finset (Fin 8)) = {x - r, y - r, z - r} := by
    intro r x y z; ext w; simp only [shift, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl | rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨x, Or.inl rfl, rfl⟩
      · exact ⟨y, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨z, Or.inr (Or.inr rfl), rfl⟩
  have hgoal : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      ∃ r : Fin 8, ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 1, 2} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 1, 3} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 1, 4} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 1, 5} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 1, 6} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 2, 4} ∨
        ({a - r, b - r, c - r} : Finset (Fin 8)) = {0, 2, 5} := by decide
  obtain ⟨r, hr⟩ := hgoal a b c hab hac hbc
  exact ⟨r, by simpa [hmem] using hr⟩

private lemma forall_lt_256 (P : Nat → Bool)
    (h : ∀ a : Fin 16, ∀ b : Fin 16, P (16 * a.val + b.val) = true) :
    ∀ u < 256, P u = true := by
  intro u hu
  have := h ⟨u / 16, by omega⟩ ⟨u % 16, by omega⟩
  rwa [show 16 * (u / 16) + u % 16 = u by omega] at this

private lemma check_p2_01 : ∀ u < 256, !(q3ValidB u && maxWOK u 3) = true :=
  forall_lt_256 _ (by decide)
private lemma check_p2_02 : ∀ u < 256, !(q3ValidB u && maxWOK u 5) = true :=
  forall_lt_256 _ (by decide)
private lemma check_p2_04 : ∀ u < 256, !(q3ValidB u && maxWOK u 17) = true :=
  forall_lt_256 _ (by decide)
private lemma check_p2_03 : ∀ u < 256, (!(q3ValidB u && maxWOK u 9) || u == 91) = true :=
  forall_lt_256 _ (by decide)

private lemma check_g3_012 : ∀ u < 256, (!(ge6ValidB u && maxWOK u 7) || u == 111) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_013 : ∀ u < 256, !(ge6ValidB u && maxWOK u 11) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_014 : ∀ u < 256, (!(ge6ValidB u && maxWOK u 19) || u == 183) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_015 : ∀ u < 256, (!(ge6ValidB u && maxWOK u 35) || u == 111) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_016 : ∀ u < 256, !(ge6ValidB u && maxWOK u 67) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_024 : ∀ u < 256, !(ge6ValidB u && maxWOK u 21) = true :=
  forall_lt_256 _ (by decide)
private lemma check_g3_025 : ∀ u < 256, (!(ge6ValidB u && maxWOK u 37) || u == 111) = true :=
  forall_lt_256 _ (by decide)

private lemma check_h4_013 : ∀ u < 256, (!(q3ValidB u && maxWOK u 11) || !u.testBit 2) = true :=
  forall_lt_256 _ (by decide)
private lemma check_h4_016 : ∀ u < 256, (!(q3ValidB u && maxWOK u 67) || !u.testBit 0) = true :=
  forall_lt_256 _ (by decide)
private lemma check_h4_024 : ∀ u < 256, !(q3ValidB u && maxWOK u 21) = true :=
  forall_lt_256 _ (by decide)
private lemma check_h4_025 : ∀ u < 256, (!(q3ValidB u && maxWOK u 37) || !u.testBit 4) = true :=
  forall_lt_256 _ (by decide)

private def h4All256 (P : Nat → Bool) : Bool :=
  (List.finRange 16).all fun a => (List.finRange 16).all fun b => P (16 * a.val + b.val)

private lemma h4All256_spec {P : Nat → Bool} (h : h4All256 P = true) : ∀ u < 256, P u = true := by
  intro u hu
  unfold h4All256 at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h ⟨u / 16, by omega⟩ ⟨u % 16, by omega⟩
  rwa [show 16 * (u / 16) + u % 16 = u by omega] at this

private def h4PairOK (e x y : Nat) : Bool :=
  h4All256 fun u =>
    !(q3ValidB u && maxWOK u e) || (!u.testBit x || !u.testBit y) &&
      (!u.testBit x || h4All256 fun u2 =>
        !(q3ValidB u2 && maxWOK u2 e && u2.testBit y) ||
          (popE (u &&& u2) ≤ 1 || popO (u &&& u2) ≤ 1))

private lemma check_h4_012 : h4PairOK 7 0 4 = true := by decide
private lemma check_h4_014 : h4PairOK 19 2 6 = true := by decide
private lemma check_h4_015 : h4PairOK 35 0 4 = true := by decide

private lemma maskOf_and (S T : Finset (Fin 8)) : maskOf (S ∩ T) = maskOf S &&& maskOf T := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · lift k to Fin 8 using hk
    have h1 := bit_maskOf (S ∩ T) k
    have h2 := bit_maskOf S k
    have h3 := bit_maskOf T k
    simp only [bit] at h1 h2 h3
    rw [h1, Nat.testBit_and, h2, h3]
    simp
  · have hpow : 256 ≤ 2 ^ k := by
      calc 256 = 2 ^ 8 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (maskOf_lt _) hpow),
        Nat.testBit_lt_two_pow (lt_of_le_of_lt (Nat.and_le_left) (lt_of_lt_of_le (maskOf_lt _) hpow))]

private lemma h4Pair_spec (x y : Fin 8) (he_val : Nat) (h : h4PairOK he_val x.val y.val = true)
    {E : Finset (Fin 8)} (hEm : maskOf E = he_val)
    {U₁ W₁ U₂ W₂ : Finset (Fin 8)}
    (hU1 : Q3Valid U₁) (hW1 : Valid0 W₁) (hE1 : edgeSet U₁ W₁ ⊆ E)
    (hU2 : Q3Valid U₂) (hW2 : Valid0 W₂) (hE2 : edgeSet U₂ W₂ ⊆ E) :
    (x ∉ U₁ ∨ y ∉ U₁) ∧
    (x ∈ U₁ → y ∈ U₂ → (U₁ ∩ U₂ ∩ EvenIdx).card ≤ 1 ∨ (U₁ ∩ U₂ ∩ OddIdx).card ≤ 1) := by
  unfold h4PairOK at h
  have h1 := h4All256_spec h (maskOf U₁) (maskOf_lt U₁)
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h1
  have hQ1 := q3ValidB_of U₁ hU1
  have hM1 := hEm ▸ maxWOK_of hW1 hE1
  have hrest := h1.resolve_left (by simp [hQ1, hM1])
  constructor
  · rcases hrest.1 with hx | hy
    · left; intro hmem; have := bit_maskOf U₁ x; simp [bit, hmem] at this; exact (by simp [this] at hx)
    · right; intro hmem; have := bit_maskOf U₁ y; simp [bit, hmem] at this; exact (by simp [this] at hy)
  · intro hx hy
    have hbx : (maskOf U₁).testBit x.val = true := by
      have := bit_maskOf U₁ x; simpa [bit, hx] using this
    have hby : (maskOf U₂).testBit y.val = true := by
      have := bit_maskOf U₂ y; simpa [bit, hy] using this
    have hall2 := hrest.2.resolve_left (by simp [hbx])
    have h2 := h4All256_spec hall2 (maskOf U₂) (maskOf_lt U₂)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h2
    have hQ2 := q3ValidB_of U₂ hU2
    have hM2 := hEm ▸ maxWOK_of hW2 hE2
    have hcard := h2.resolve_left (by simp [hQ2, hM2, hby])
    rw [← maskOf_and, popE_eq, popO_eq] at hcard
    exact hcard

private lemma exists_superset_card {n : Nat} (E : Finset (Fin 8)) (hle : E.card ≤ n) (hn : n ≤ 8) :
    ∃ E' : Finset (Fin 8), E ⊆ E' ∧ E'.card = n :=
  Finset.exists_superset_card_eq hle (by simpa using hn)

theorem q3_p2_unique_same_parity_misses {E U₁ W₁ U₂ W₂ : Finset (Fin 8)}
    (hEcard : E.card ≤ 2)
    (hU1 : Q3Valid U₁) (hW1 : Valid0 W₁) (hE1 : edgeSet U₁ W₁ ⊆ E)
    (hU2 : Q3Valid U₂) (hW2 : Valid0 W₂) (hE2 : edgeSet U₂ W₂ ⊆ E) :
    U₁ = U₂ ∧ ∃ x y : Fin 8, x ≠ y ∧ x ∉ U₁ ∧ y ∉ U₁ ∧
      ((x ∈ EvenIdx ∧ y ∈ EvenIdx) ∨ (x ∈ OddIdx ∧ y ∈ OddIdx)) := by
  obtain ⟨E', hEE', hE'card⟩ := exists_superset_card E hEcard (by omega)
  have hE1' := hE1.trans hEE'
  have hE2' := hE2.trans hEE'
  obtain ⟨r, hr⟩ := exists_shift_pair E' hE'card
  have hU1s := q3Valid_shift (r := r) hU1
  have hU2s := q3Valid_shift (r := r) hU2
  have hW1s := valid0_shift (r := r) hW1
  have hW2s := valid0_shift (r := r) hW2
  have hE1s : edgeSet (shift r U₁) (shift r W₁) ⊆ shift r E' := by
    rw [edgeSet_shift]; exact shift_subset_iff.mpr hE1'
  have hE2s : edgeSet (shift r U₂) (shift r W₂) ⊆ shift r E' := by
    rw [edgeSet_shift]; exact shift_subset_iff.mpr hE2'
  have hQ1 := q3ValidB_of _ hU1s; have hQ2 := q3ValidB_of _ hU2s
  have hM1 := maxWOK_of hW1s hE1s; have hM2 := maxWOK_of hW2s hE2s
  rcases hr with h0 | h0 | h0 | h0
  · rw [h0] at hM1
    have : maskOf ({0, 1} : Finset (Fin 8)) = 3 := by decide
    rw [this] at hM1
    have := check_p2_01 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hQ1, hM1] at this
  · rw [h0] at hM1
    have : maskOf ({0, 2} : Finset (Fin 8)) = 5 := by decide
    rw [this] at hM1
    have := check_p2_02 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hQ1, hM1] at this
  · rw [h0] at hM1 hM2
    have hm : maskOf ({0, 3} : Finset (Fin 8)) = 9 := by decide
    rw [hm] at hM1 hM2
    have h1 := check_p2_03 (maskOf (shift r U₁)) (maskOf_lt _)
    have h2 := check_p2_03 (maskOf (shift r U₂)) (maskOf_lt _)
    simp [hQ1, hM1] at h1; simp [hQ2, hM2] at h2
    have heq : shift r U₁ = shift r U₂ := maskOf_inj (h1.trans h2.symm)
    refine ⟨shift_eq_iff.mp heq, 5 + r, 7 + r, fun h => (by decide : (5 : Fin 8) ≠ 7) (add_right_cancel h), ?_, ?_, ?_⟩
    · intro hmem
      have : (maskOf (shift r U₁)).testBit 5 = true := by
        have := bit_maskOf (shift r U₁) 5; simpa [bit, mem_shift, hmem] using this
      rw [h1] at this; exact Bool.false_ne_true ((by decide : (91 : Nat).testBit 5 = false).symm.trans this)
    · intro hmem
      have : (maskOf (shift r U₁)).testBit 7 = true := by
        have := bit_maskOf (shift r U₁) 7; simpa [bit, mem_shift, hmem] using this
      rw [h1] at this; exact Bool.false_ne_true ((by decide : (91 : Nat).testBit 7 = false).symm.trans this)
    · exact (shift_parity_eq r 5 7).mp (by decide)
  · rw [h0] at hM1
    have : maskOf ({0, 4} : Finset (Fin 8)) = 17 := by decide
    rw [this] at hM1
    have := check_p2_04 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hQ1, hM1] at this

theorem ge6_edge3_unique_opp_parity_misses {E U₁ W₁ U₂ W₂ : Finset (Fin 8)}
    (hEcard : E.card ≤ 3)
    (hU1 : Ge6Valid U₁) (hW1 : Valid0 W₁) (hE1 : edgeSet U₁ W₁ ⊆ E)
    (hU2 : Ge6Valid U₂) (hW2 : Valid0 W₂) (hE2 : edgeSet U₂ W₂ ⊆ E) :
    U₁ = U₂ ∧ ∃ x y : Fin 8, x ≠ y ∧ x ∉ U₁ ∧ y ∉ U₁ ∧
      ((x ∈ EvenIdx ∧ y ∈ OddIdx) ∨ (x ∈ OddIdx ∧ y ∈ EvenIdx)) := by
  obtain ⟨E', hEE', hE'card⟩ := exists_superset_card E hEcard (by omega)
  have hE1' := hE1.trans hEE'; have hE2' := hE2.trans hEE'
  obtain ⟨r, hr⟩ := exists_shift_triple E' hE'card
  have hG1 := ge6ValidB_of _ (ge6Valid_shift (r := r) hU1)
  have hG2 := ge6ValidB_of _ (ge6Valid_shift (r := r) hU2)
  have hE1s : edgeSet (shift r U₁) (shift r W₁) ⊆ shift r E' := by
    rw [edgeSet_shift]; exact shift_subset_iff.mpr hE1'
  have hE2s : edgeSet (shift r U₂) (shift r W₂) ⊆ shift r E' := by
    rw [edgeSet_shift]; exact shift_subset_iff.mpr hE2'
  have hM1 := maxWOK_of (valid0_shift (r := r) hW1) hE1s
  have hM2 := maxWOK_of (valid0_shift (r := r) hW2) hE2s
  have finish : ∀ (a b : Fin 8) (val : Nat), a ≠ b →
      ((a ∈ EvenIdx ∧ b ∈ OddIdx) ∨ (a ∈ OddIdx ∧ b ∈ EvenIdx)) →
      val.testBit a.val = false → val.testBit b.val = false →
      maskOf (shift r U₁) = val → maskOf (shift r U₂) = val →
      U₁ = U₂ ∧ ∃ x y : Fin 8, x ≠ y ∧ x ∉ U₁ ∧ y ∉ U₁ ∧
        ((x ∈ EvenIdx ∧ y ∈ OddIdx) ∨ (x ∈ OddIdx ∧ y ∈ EvenIdx)) := by
    intro a b val hab hpar hfa hfb h1 h2
    refine ⟨shift_eq_iff.mp (maskOf_inj (h1.trans h2.symm)), a + r, b + r,
      fun h => hab (add_right_cancel h), ?_, ?_, (shift_opp_parity r a b).mp hpar⟩
    · intro hmem
      have : (maskOf (shift r U₁)).testBit a.val = true := by
        have := bit_maskOf (shift r U₁) a; simpa [bit, mem_shift, hmem] using this
      rw [h1, hfa] at this; exact Bool.false_ne_true this
    · intro hmem
      have : (maskOf (shift r U₁)).testBit b.val = true := by
        have := bit_maskOf (shift r U₁) b; simpa [bit, mem_shift, hmem] using this
      rw [h1, hfb] at this; exact Bool.false_ne_true this
  rcases hr with h0 | h0 | h0 | h0 | h0 | h0 | h0
  · rw [h0] at hM1 hM2
    have hm : maskOf ({0, 1, 2} : Finset (Fin 8)) = 7 := by decide
    rw [hm] at hM1 hM2
    have h1 := check_g3_012 (maskOf (shift r U₁)) (maskOf_lt _)
    have h2 := check_g3_012 (maskOf (shift r U₂)) (maskOf_lt _)
    simp [hG1, hM1] at h1; simp [hG2, hM2] at h2
    exact finish 4 7 111 (by decide) (by decide) (by decide) (by decide) h1 h2
  · rw [h0] at hM1
    have : maskOf ({0, 1, 3} : Finset (Fin 8)) = 11 := by decide
    rw [this] at hM1
    have := check_g3_013 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hG1, hM1] at this
  · rw [h0] at hM1 hM2
    have hm : maskOf ({0, 1, 4} : Finset (Fin 8)) = 19 := by decide
    rw [hm] at hM1 hM2
    have h1 := check_g3_014 (maskOf (shift r U₁)) (maskOf_lt _)
    have h2 := check_g3_014 (maskOf (shift r U₂)) (maskOf_lt _)
    simp [hG1, hM1] at h1; simp [hG2, hM2] at h2
    exact finish 3 6 183 (by decide) (by decide) (by decide) (by decide) h1 h2
  · rw [h0] at hM1 hM2
    have hm : maskOf ({0, 1, 5} : Finset (Fin 8)) = 35 := by decide
    rw [hm] at hM1 hM2
    have h1 := check_g3_015 (maskOf (shift r U₁)) (maskOf_lt _)
    have h2 := check_g3_015 (maskOf (shift r U₂)) (maskOf_lt _)
    simp [hG1, hM1] at h1; simp [hG2, hM2] at h2
    exact finish 4 7 111 (by decide) (by decide) (by decide) (by decide) h1 h2
  · rw [h0] at hM1
    have : maskOf ({0, 1, 6} : Finset (Fin 8)) = 67 := by decide
    rw [this] at hM1
    have := check_g3_016 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hG1, hM1] at this
  · rw [h0] at hM1
    have : maskOf ({0, 2, 4} : Finset (Fin 8)) = 21 := by decide
    rw [this] at hM1
    have := check_g3_024 (maskOf (shift r U₁)) (maskOf_lt _)
    simp [hG1, hM1] at this
  · rw [h0] at hM1 hM2
    have hm : maskOf ({0, 2, 5} : Finset (Fin 8)) = 37 := by decide
    rw [hm] at hM1 hM2
    have h1 := check_g3_025 (maskOf (shift r U₁)) (maskOf_lt _)
    have h2 := check_g3_025 (maskOf (shift r U₂)) (maskOf_lt _)
    simp [hG1, hM1] at h1; simp [hG2, hM2] at h2
    exact finish 4 7 111 (by decide) (by decide) (by decide) (by decide) h1 h2

theorem q3_hall4_dichotomy {E : Finset (Fin 8)} (hEcard : E.card ≤ 3) :
    (∃ x : Fin 8, ∀ U W, Q3Valid U → Valid0 W → edgeSet U W ⊆ E → x ∉ U) ∨
    (∃ x y : Fin 8, x ≠ y ∧
      (∀ U W, Q3Valid U → Valid0 W → edgeSet U W ⊆ E → x ∉ U ∨ y ∉ U) ∧
      (∀ U₁ W₁ U₂ W₂, Q3Valid U₁ → Valid0 W₁ → edgeSet U₁ W₁ ⊆ E →
        Q3Valid U₂ → Valid0 W₂ → edgeSet U₂ W₂ ⊆ E →
        x ∈ U₁ → y ∈ U₂ →
        (U₁ ∩ U₂ ∩ EvenIdx).card ≤ 1 ∨ (U₁ ∩ U₂ ∩ OddIdx).card ≤ 1)) := by
  obtain ⟨E', hEE', hE'card⟩ := exists_superset_card E hEcard (by omega)
  obtain ⟨r, hr⟩ := exists_shift_triple E' hE'card
  have lift_cm : ∀ (a : Fin 8),
      (∀ u < 256, (!(q3ValidB u && maxWOK u (maskOf (shift r E'))) || !u.testBit a.val) = true) →
      ∃ x : Fin 8, ∀ U W, Q3Valid U → Valid0 W → edgeSet U W ⊆ E → x ∉ U := by
    intro a hchk
    refine ⟨a + r, fun U W hU hW hE hmem => ?_⟩
    have hEs : edgeSet (shift r U) (shift r W) ⊆ shift r E' := by
      rw [edgeSet_shift]; exact shift_subset_iff.mpr (hE.trans hEE')
    have hc := hchk (maskOf (shift r U)) (maskOf_lt _)
    have hQ := q3ValidB_of _ (q3Valid_shift (r := r) hU)
    have hM := maxWOK_of (valid0_shift (r := r) hW) hEs
    have hba : (maskOf (shift r U)).testBit a.val = true := by
      have := bit_maskOf (shift r U) a; simpa [bit, mem_shift, hmem] using this
    simp [hQ, hM, hba] at hc
  have lift_pair : ∀ (a b : Fin 8) (val : Nat), a ≠ b → maskOf (shift r E') = val →
      h4PairOK val a.val b.val = true →
      ∃ x y : Fin 8, x ≠ y ∧
        (∀ U W, Q3Valid U → Valid0 W → edgeSet U W ⊆ E → x ∉ U ∨ y ∉ U) ∧
        (∀ U₁ W₁ U₂ W₂, Q3Valid U₁ → Valid0 W₁ → edgeSet U₁ W₁ ⊆ E →
          Q3Valid U₂ → Valid0 W₂ → edgeSet U₂ W₂ ⊆ E →
          x ∈ U₁ → y ∈ U₂ →
          (U₁ ∩ U₂ ∩ EvenIdx).card ≤ 1 ∨ (U₁ ∩ U₂ ∩ OddIdx).card ≤ 1) := by
    intro a b val hab hEm hok
    refine ⟨a + r, b + r, fun h => hab (add_right_cancel h), ?_, ?_⟩
    · intro U W hU hW hE
      have hEs : edgeSet (shift r U) (shift r W) ⊆ shift r E' := by
        rw [edgeSet_shift]; exact shift_subset_iff.mpr (hE.trans hEE')
      have := (h4Pair_spec a b val hok hEm (q3Valid_shift hU) (valid0_shift hW) hEs
        (q3Valid_shift hU) (valid0_shift hW) hEs).1
      simpa [mem_shift] using this
    · intro U₁ W₁ U₂ W₂ hU1 hW1 hE1 hU2 hW2 hE2 hx hy
      have hE1s : edgeSet (shift r U₁) (shift r W₁) ⊆ shift r E' := by
        rw [edgeSet_shift]; exact shift_subset_iff.mpr (hE1.trans hEE')
      have hE2s : edgeSet (shift r U₂) (shift r W₂) ⊆ shift r E' := by
        rw [edgeSet_shift]; exact shift_subset_iff.mpr (hE2.trans hEE')
      have hcard := (h4Pair_spec a b val hok hEm (q3Valid_shift hU1) (valid0_shift hW1) hE1s
        (q3Valid_shift hU2) (valid0_shift hW2) hE2s).2 (mem_shift.mpr hx) (mem_shift.mpr hy)
      rw [← shift_inter, shift_inter_even, shift_inter_odd] at hcard
      split_ifs at hcard
      · exact hcard
      · exact hcard.symm
  rcases hr with h0 | h0 | h0 | h0 | h0 | h0 | h0
  · right; exact lift_pair 0 4 7 (by decide) (by rw [h0]; decide) check_h4_012
  · left; exact lift_cm 2 (by
      intro u hu; rw [h0]
      have : maskOf ({0, 1, 3} : Finset (Fin 8)) = 11 := by decide
      rw [this]; exact check_h4_013 u hu)
  · right; exact lift_pair 2 6 19 (by decide) (by rw [h0]; decide) check_h4_014
  · right; exact lift_pair 0 4 35 (by decide) (by rw [h0]; decide) check_h4_015
  · left; exact lift_cm 0 (by
      intro u hu; rw [h0]
      have : maskOf ({0, 1, 6} : Finset (Fin 8)) = 67 := by decide
      rw [this]; exact check_h4_016 u hu)
  · left; exact lift_cm 0 (by
      intro u hu; rw [h0]
      have hm : maskOf ({0, 2, 4} : Finset (Fin 8)) = 21 := by decide
      rw [hm]
      have hf : (q3ValidB u && maxWOK u 21) = false := by
        have hc := check_h4_024 u hu
        cases h1 : q3ValidB u <;> cases h2 : maxWOK u 21 <;> simp_all
      simp [hf])
  · left; exact lift_cm 4 (by
      intro u hu; rw [h0]
      have : maskOf ({0, 2, 5} : Finset (Fin 8)) = 37 := by decide
      rw [this]; exact check_h4_025 u hu)

end ForestCoverBipartiteF5K44HallClose
