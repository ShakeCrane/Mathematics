-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5B7

def hasBit7 (m : Nat) (x : Fin 7) : Bool := ((m >>> x.val) &&& 1) == 1

def hasBit8 (m : Nat) (x : Fin 8) : Bool := ((m >>> x.val) &&& 1) == 1

def pop8 (m : Nat) : Nat :=
  (if hasBit8 m 0 then 1 else 0) + (if hasBit8 m 1 then 1 else 0) +
  (if hasBit8 m 2 then 1 else 0) + (if hasBit8 m 3 then 1 else 0) +
  (if hasBit8 m 4 then 1 else 0) + (if hasBit8 m 5 then 1 else 0) +
  (if hasBit8 m 6 then 1 else 0) + (if hasBit8 m 7 then 1 else 0)

def maskSub (g e : Nat) : Bool := (g &&& e) == g

def degA (m : Nat) : Nat :=
  (if hasBit7 m 0 then 1 else 0) + (if hasBit7 m 1 then 1 else 0) +
  (if hasBit7 m 2 then 1 else 0) + (if hasBit7 m 3 then 1 else 0)

def degB (m : Nat) : Nat :=
  (if hasBit7 m 4 then 1 else 0) + (if hasBit7 m 5 then 1 else 0) +
  (if hasBit7 m 6 then 1 else 0)

def degA3 (m : Nat) : Nat :=
  (if hasBit7 m 1 then 1 else 0) + (if hasBit7 m 2 then 1 else 0) +
  (if hasBit7 m 3 then 1 else 0)

def k43Valid (m : Nat) : Bool :=
  1 ≤ degA m && 1 ≤ degB m && (2 ≤ degA m || degB m == 3)

def k13aValid (m : Nat) : Bool :=
  1 ≤ degA3 m && 1 ≤ degB m && 4 ≤ degA3 m + degB m

def p7 (i : Fin 7) : Fin 7 :=
  match i.val with
  | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | _ => 3

def k43Slot (m1 m2 : Nat) (s : Fin 8) : Bool :=
  match s.val with
  | 0 => hasBit7 m1 0 || hasBit7 m2 0
  | 1 => (hasBit7 m1 0 && hasBit7 m2 4) || (hasBit7 m1 4 && hasBit7 m2 0)
  | 2 => (hasBit7 m1 4 && hasBit7 m2 1) || (hasBit7 m1 1 && hasBit7 m2 4)
  | 3 => (hasBit7 m1 1 && hasBit7 m2 5) || (hasBit7 m1 5 && hasBit7 m2 1)
  | 4 => (hasBit7 m1 5 && hasBit7 m2 2) || (hasBit7 m1 2 && hasBit7 m2 5)
  | 5 => (hasBit7 m1 2 && hasBit7 m2 6) || (hasBit7 m1 6 && hasBit7 m2 2)
  | 6 => (hasBit7 m1 6 && hasBit7 m2 3) || (hasBit7 m1 3 && hasBit7 m2 6)
  | _ => hasBit7 m1 3 || hasBit7 m2 3

def k43SlotMask (m1 m2 : Nat) : Nat :=
  (if k43Slot m1 m2 0 then 1 else 0) + (if k43Slot m1 m2 1 then 2 else 0) +
  (if k43Slot m1 m2 2 then 4 else 0) + (if k43Slot m1 m2 3 then 8 else 0) +
  (if k43Slot m1 m2 4 then 16 else 0) + (if k43Slot m1 m2 5 then 32 else 0) +
  (if k43Slot m1 m2 6 then 64 else 0) + (if k43Slot m1 m2 7 then 128 else 0)

def k13aSlot (m1 m2 : Nat) (s : Fin 7) : Bool :=
  match s.val with
  | 0 => hasBit7 m1 1 || hasBit7 m2 1
  | 1 => (hasBit7 m1 1 && hasBit7 m2 4) || (hasBit7 m1 4 && hasBit7 m2 1)
  | 2 => (hasBit7 m1 4 && hasBit7 m2 2) || (hasBit7 m1 2 && hasBit7 m2 4)
  | 3 => (hasBit7 m1 2 && hasBit7 m2 5) || (hasBit7 m1 5 && hasBit7 m2 2)
  | 4 => (hasBit7 m1 5 && hasBit7 m2 3) || (hasBit7 m1 3 && hasBit7 m2 5)
  | 5 => (hasBit7 m1 3 && hasBit7 m2 6) || (hasBit7 m1 6 && hasBit7 m2 3)
  | _ => hasBit7 m1 6 || hasBit7 m2 6

def k13aSlotCount (m1 m2 : Nat) : Nat :=
  (if k13aSlot m1 m2 0 then 1 else 0) + (if k13aSlot m1 m2 1 then 1 else 0) +
  (if k13aSlot m1 m2 2 then 1 else 0) + (if k13aSlot m1 m2 3 then 1 else 0) +
  (if k13aSlot m1 m2 4 then 1 else 0) + (if k13aSlot m1 m2 5 then 1 else 0) +
  (if k13aSlot m1 m2 6 then 1 else 0)

def k43Masks81 : List Nat :=
  [19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31,
   35, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47,
   51, 53, 54, 55, 57, 58, 59, 60, 61, 62, 63,
   67, 69, 70, 71, 73, 74, 75, 76, 77, 78, 79,
   83, 85, 86, 87, 89, 90, 91, 92, 93, 94, 95,
   99, 101, 102, 103, 105, 106, 107, 108, 109, 110, 111,
   113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

def k43Small27 : List Nat :=
  [19, 21, 22, 25, 26, 28, 30, 35, 37, 38, 41, 42, 44, 60,
   67, 69, 70, 71, 73, 74, 76, 86, 99, 113, 114, 116, 120]

def k13aMasks44 : List Nat :=
  [30, 31, 46, 47, 54, 55, 58, 59, 60, 61, 62, 63,
   78, 79, 86, 87, 90, 91, 92, 93, 94, 95,
   102, 103, 106, 107, 108, 109, 110, 111,
   114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

private lemma k43Masks81_complete : ∀ m : Fin 128, k43Valid m.val = true → m.val ∈ k43Masks81 := by
  decide

private lemma k13aMasks44_complete : ∀ m : Fin 128, k13aValid m.val = true → m.val ∈ k13aMasks44 := by
  decide

private lemma k43_slot_ge_one_list :
    k43Masks81.all (fun m1 => k43Masks81.all (fun m2 => 1 ≤ pop8 (k43SlotMask m1 m2))) = true := by
  decide

private lemma k43_le_two_small27_list :
    k43Masks81.all (fun m1 => k43Masks81.all (fun m2 =>
      !(pop8 (k43SlotMask m1 m2) ≤ 2) || (m1 ∈ k43Small27 && m2 ∈ k43Small27))) = true := by
  decide

private lemma k13a_slot_ge_three_list :
    k13aMasks44.all (fun m1 => k13aMasks44.all (fun m2 => 3 ≤ k13aSlotCount m1 m2)) = true := by
  decide

theorem k43_slots_ge_one {m1 m2 : Nat} (h1 : m1 < 128) (h2 : m2 < 128)
    (hv1 : k43Valid m1 = true) (hv2 : k43Valid m2 = true) :
    1 ≤ pop8 (k43SlotMask m1 m2) := by
  have hm1 : m1 ∈ k43Masks81 := k43Masks81_complete ⟨m1, h1⟩ hv1
  have hm2 : m2 ∈ k43Masks81 := k43Masks81_complete ⟨m2, h2⟩ hv2
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp k43_slot_ge_one_list m1 hm1) m2 hm2)

theorem k13a_slots_ge_three {m1 m2 : Nat} (h1 : m1 < 128) (h2 : m2 < 128)
    (hv1 : k13aValid m1 = true) (hv2 : k13aValid m2 = true) :
    3 ≤ k13aSlotCount m1 m2 := by
  have hm1 : m1 ∈ k13aMasks44 := k13aMasks44_complete ⟨m1, h1⟩ hv1
  have hm2 : m2 ∈ k13aMasks44 := k13aMasks44_complete ⟨m2, h2⟩ hv2
  exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp k13a_slot_ge_three_list m1 hm1) m2 hm2)

def samePart7 (x y : Fin 7) : Bool := (x.val < 4 && y.val < 4) || (4 ≤ x.val && 4 ≤ y.val)

private def k43Hall1Check (s : Fin 8) : Bool :=
  let e := 1 <<< s.val
  let hits := k43Small27.filter (fun m1 => k43Small27.any (fun m2 => maskSub (k43SlotMask m1 m2) e))
  let verts : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
  verts.any fun x => verts.any fun y =>
    (x != y) && samePart7 x y && hits.all fun m => !hasBit7 m x && !hasBit7 m y

private lemma k43_hall1_all : ∀ s : Fin 8, k43Hall1Check s = true := by decide

private def k43Hall2Check (s1 s2 : Fin 8) : Bool :=
  let e := (1 <<< s1.val) + (1 <<< s2.val)
  let hits := k43Small27.filter (fun m1 => k43Small27.any (fun m2 => maskSub (k43SlotMask m1 m2) e))
  let verts : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]
  (verts.any fun x => hits.all fun m => !hasBit7 m x) ||
  (hits.all fun m => !(hasBit7 m 1 && hasBit7 m 2))

private lemma k43_hall2_all : ∀ s1 s2 : Fin 8, s1.val < s2.val → k43Hall2Check s1 s2 = true := by
  decide

private lemma hasBit8_eq_testBit (m : Nat) (i : Fin 8) : hasBit8 m i = m.testBit i.val := by
  simp only [hasBit8, Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> i.val) % 2 == 1 <;> simp_all

private lemma hasBit8_of_maskSub {g e : Nat} {i : Fin 8}
    (hsub : maskSub g e = true) (hg : hasBit8 g i = true) : hasBit8 e i = true := by
  simp only [maskSub, beq_iff_eq] at hsub
  rw [hasBit8_eq_testBit] at hg ⊢
  have ht : (g &&& e).testBit i.val = true := by rw [hsub]; exact hg
  rw [Nat.testBit_and] at ht
  exact (Bool.and_eq_true _ _ |>.mp ht).2

private lemma pop8_mono {g e : Nat} (hsub : maskSub g e = true) : pop8 g ≤ pop8 e := by
  have hle : ∀ i : Fin 8, (if hasBit8 g i then 1 else 0) ≤ (if hasBit8 e i then 1 else 0) := fun i => by
    by_cases hg : hasBit8 g i = true
    · simp [hg, hasBit8_of_maskSub hsub hg]
    · simp [hg]
  unfold pop8
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  have h4 := hle 4; have h5 := hle 5; have h6 := hle 6; have h7 := hle 7
  omega

private lemma k43_le_two_forces_small27 {m1 m2 : Nat}
    (h1 : m1 < 128) (h2 : m2 < 128) (hv1 : k43Valid m1 = true) (hv2 : k43Valid m2 = true)
    (hpop : pop8 (k43SlotMask m1 m2) ≤ 2) :
    m1 ∈ k43Small27 ∧ m2 ∈ k43Small27 := by
  have hm1 : m1 ∈ k43Masks81 := k43Masks81_complete ⟨m1, h1⟩ hv1
  have hm2 : m2 ∈ k43Masks81 := k43Masks81_complete ⟨m2, h2⟩ hv2
  have h := List.all_eq_true.mp (List.all_eq_true.mp k43_le_two_small27_list m1 hm1) m2 hm2
  simp only [hpop, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma maskSub_trans_pow {g e : Nat} (hsub : maskSub g e = true) {e' : Nat}
    (himp : ∀ i : Fin 8, hasBit8 e i = true → hasBit8 e' i = true) (hg_lt : g < 256) :
    maskSub g e' = true := by
  unfold maskSub at hsub ⊢
  rw [beq_iff_eq] at hsub ⊢
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 8
  · let i : Fin 8 := ⟨k, hk⟩
    by_cases hgk : g.testBit k = true
    · have hek : e.testBit k = true := by
        have ht : (g &&& e).testBit k = true := by rw [hsub]; exact hgk
        rw [Nat.testBit_and] at ht; exact (Bool.and_eq_true _ _ |>.mp ht).2
      have hei : hasBit8 e i = true := by rw [hasBit8_eq_testBit e i]; exact hek
      have he'i : hasBit8 e' i = true := himp i hei
      have he'k : e'.testBit k = true := by
        change e'.testBit i.val = true
        rw [← hasBit8_eq_testBit e' i]; exact he'i
      simp [hgk, he'k]
    · simp [hgk]
  · have hg0 : g.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hg_lt
        (by have hle : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k); omega))
    simp [hg0]

private lemma k43SlotMask_lt (m1 m2 : Nat) : k43SlotMask m1 m2 < 256 := by
  unfold k43SlotMask; split_ifs <;> omega

private lemma filter_length_eq_sum {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = (l.map (fun x => if p x then 1 else 0)).sum
  | [] => rfl
  | x :: xs => by
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x <;> simp [filter_length_eq_sum p xs, Nat.add_comm]

private lemma active8_length_eq_pop8 (e : Nat) :
    (([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter (hasBit8 e)).length = pop8 e := by
  rw [filter_length_eq_sum]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pop8]
  omega

theorem k43_hall1_common_two_misses {m1 n1 m2 n2 m3 n3 e : Nat}
    (hm1_lt : m1 < 128) (hn1_lt : n1 < 128) (hm1 : k43Valid m1 = true) (hn1 : k43Valid n1 = true)
    (hm2_lt : m2 < 128) (hn2_lt : n2 < 128) (hm2 : k43Valid m2 = true) (hn2 : k43Valid n2 = true)
    (hm3_lt : m3 < 128) (hn3_lt : n3 < 128) (hm3 : k43Valid m3 = true) (hn3 : k43Valid n3 = true)
    (he : pop8 e ≤ 1)
    (hs1 : maskSub (k43SlotMask m1 n1) e = true)
    (hs2 : maskSub (k43SlotMask m2 n2) e = true)
    (hs3 : maskSub (k43SlotMask m3 n3) e = true) :
    ∃ x y : Fin 7, x ≠ y ∧ samePart7 x y = true ∧
      hasBit7 m1 x = false ∧ hasBit7 m1 y = false ∧
      hasBit7 m2 x = false ∧ hasBit7 m2 y = false ∧
      hasBit7 m3 x = false ∧ hasBit7 m3 y = false := by
  have hex : ∃ s : Fin 8, ∀ i : Fin 8, hasBit8 e i = true → hasBit8 (1 <<< s.val) i = true := by
    let active : List (Fin 8) := ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter (hasBit8 e)
    have hlen : active.length ≤ 1 := by rw [active8_length_eq_pop8]; exact he
    have hmem_act : ∀ i : Fin 8, hasBit8 e i = true → i ∈ active := fun i hi =>
      List.mem_filter.mpr ⟨by fin_cases i <;> decide, hi⟩
    have hbit_self : ∀ a : Fin 8, hasBit8 (1 <<< a.val) a = true := by decide
    match hact : active with
    | [] =>
      refine ⟨0, fun i hi => ?_⟩
      exact absurd (hmem_act i hi) (by simp)
    | [a] =>
      refine ⟨a, fun i hi => ?_⟩
      rw [List.mem_singleton.mp (hmem_act i hi)]
      exact hbit_self a
    | _ :: _ :: _ =>
      simp at hlen
  obtain ⟨s, hs_imp⟩ := hex
  have h1' := maskSub_trans_pow hs1 hs_imp (k43SlotMask_lt m1 n1)
  have h2' := maskSub_trans_pow hs2 hs_imp (k43SlotMask_lt m2 n2)
  have h3' := maskSub_trans_pow hs3 hs_imp (k43SlotMask_lt m3 n3)
  have hchk := k43_hall1_all s
  unfold k43Hall1Check at hchk
  simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, List.all_eq_true,
    Bool.not_eq_true', List.mem_filter] at hchk
  obtain ⟨x, _, y, _, ⟨⟨hxy, hsp⟩, hall⟩⟩ := hchk
  have hsm1 := k43_le_two_forces_small27 hm1_lt hn1_lt hm1 hn1 (le_trans (pop8_mono hs1) (by omega))
  have hsm2 := k43_le_two_forces_small27 hm2_lt hn2_lt hm2 hn2 (le_trans (pop8_mono hs2) (by omega))
  have hsm3 := k43_le_two_forces_small27 hm3_lt hn3_lt hm3 hn3 (le_trans (pop8_mono hs3) (by omega))
  have hit1 := hall m1 ⟨hsm1.1, n1, hsm1.2, h1'⟩
  have hit2 := hall m2 ⟨hsm2.1, n2, hsm2.2, h2'⟩
  have hit3 := hall m3 ⟨hsm3.1, n3, hsm3.2, h3'⟩
  exact ⟨x, y, hxy, hsp, hit1.1, hit1.2, hit2.1, hit2.2, hit3.1, hit3.2⟩

theorem k43_hall2_miss_or_double_star {m1 n1 m2 n2 m3 n3 m4 n4 e : Nat}
    (hm1_lt : m1 < 128) (hn1_lt : n1 < 128) (hm1 : k43Valid m1 = true) (hn1 : k43Valid n1 = true)
    (hm2_lt : m2 < 128) (hn2_lt : n2 < 128) (hm2 : k43Valid m2 = true) (hn2 : k43Valid n2 = true)
    (hm3_lt : m3 < 128) (hn3_lt : n3 < 128) (hm3 : k43Valid m3 = true) (hn3 : k43Valid n3 = true)
    (hm4_lt : m4 < 128) (hn4_lt : n4 < 128) (hm4 : k43Valid m4 = true) (hn4 : k43Valid n4 = true)
    (he : pop8 e ≤ 2)
    (hs1 : maskSub (k43SlotMask m1 n1) e = true)
    (hs2 : maskSub (k43SlotMask m2 n2) e = true)
    (hs3 : maskSub (k43SlotMask m3 n3) e = true)
    (hs4 : maskSub (k43SlotMask m4 n4) e = true) :
    (∃ x : Fin 7, hasBit7 m1 x = false ∧ hasBit7 m2 x = false ∧
      hasBit7 m3 x = false ∧ hasBit7 m4 x = false) ∨
    ((!(hasBit7 m1 1 && hasBit7 m1 2) = true) ∧
     (!(hasBit7 m2 1 && hasBit7 m2 2) = true) ∧
     (!(hasBit7 m3 1 && hasBit7 m3 2) = true) ∧
     (!(hasBit7 m4 1 && hasBit7 m4 2) = true)) := by
  have hex : ∃ s1 s2 : Fin 8, s1.val < s2.val ∧
      ∀ i : Fin 8, hasBit8 e i = true → hasBit8 ((1 <<< s1.val) + (1 <<< s2.val)) i = true := by
    let active : List (Fin 8) := ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter (hasBit8 e)
    have hlen : active.length ≤ 2 := by rw [active8_length_eq_pop8]; exact he
    have hmem_act : ∀ i : Fin 8, hasBit8 e i = true → i ∈ active := fun i hi =>
      List.mem_filter.mpr ⟨by fin_cases i <;> decide, hi⟩
    have hbit_pair : ∀ (a b : Fin 8), a.val < b.val →
        hasBit8 ((1 <<< a.val) + (1 <<< b.val)) a = true ∧
        hasBit8 ((1 <<< a.val) + (1 <<< b.val)) b = true := by decide
    have hpw : active.Pairwise (fun a b : Fin 8 => a.val < b.val) :=
      List.Pairwise.filter _ (by decide)
    match hact : active with
    | [] =>
      refine ⟨0, 1, by decide, fun i hi => ?_⟩
      exact absurd (hmem_act i hi) (by simp)
    | [a] =>
      by_cases ha0 : a.val = 0
      · have ha : a = 0 := Fin.ext ha0
        refine ⟨0, 1, by decide, fun i hi => ?_⟩
        rw [List.mem_singleton.mp (hmem_act i hi), ha]
        exact (hbit_pair 0 1 (by decide)).1
      · refine ⟨0, a, by omega, fun i hi => ?_⟩
        rw [List.mem_singleton.mp (hmem_act i hi)]
        exact (hbit_pair 0 a (by omega)).2
    | [a, b] =>
      have hab : a.val < b.val := (List.pairwise_cons.mp hpw).1 b (by simp)
      refine ⟨a, b, hab, fun i hi => ?_⟩
      have hm := hmem_act i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hia | hib
      · rw [hia]; exact (hbit_pair a b hab).1
      · rw [hib]; exact (hbit_pair a b hab).2
    | _ :: _ :: _ :: _ =>
      simp at hlen
  obtain ⟨s1, s2, hs12, hs_imp⟩ := hex
  have h1' := maskSub_trans_pow hs1 hs_imp (k43SlotMask_lt m1 n1)
  have h2' := maskSub_trans_pow hs2 hs_imp (k43SlotMask_lt m2 n2)
  have h3' := maskSub_trans_pow hs3 hs_imp (k43SlotMask_lt m3 n3)
  have h4' := maskSub_trans_pow hs4 hs_imp (k43SlotMask_lt m4 n4)
  have hchk := k43_hall2_all s1 s2 hs12
  unfold k43Hall2Check at hchk
  simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.mem_filter] at hchk
  have hsm1 := k43_le_two_forces_small27 hm1_lt hn1_lt hm1 hn1 (le_trans (pop8_mono hs1) he)
  have hsm2 := k43_le_two_forces_small27 hm2_lt hn2_lt hm2 hn2 (le_trans (pop8_mono hs2) he)
  have hsm3 := k43_le_two_forces_small27 hm3_lt hn3_lt hm3 hn3 (le_trans (pop8_mono hs3) he)
  have hsm4 := k43_le_two_forces_small27 hm4_lt hn4_lt hm4 hn4 (le_trans (pop8_mono hs4) he)
  rcases hchk with ⟨x, _, hall⟩ | hall
  · left
    exact ⟨x,
      hall m1 ⟨hsm1.1, n1, hsm1.2, h1'⟩,
      hall m2 ⟨hsm2.1, n2, hsm2.2, h2'⟩,
      hall m3 ⟨hsm3.1, n3, hsm3.2, h3'⟩,
      hall m4 ⟨hsm4.1, n4, hsm4.2, h4'⟩⟩
  · right
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hall m1 ⟨hsm1.1, n1, hsm1.2, h1'⟩; simp [this]
    · have := hall m2 ⟨hsm2.1, n2, hsm2.2, h2'⟩; simp [this]
    · have := hall m3 ⟨hsm3.1, n3, hsm3.2, h3'⟩; simp [this]
    · have := hall m4 ⟨hsm4.1, n4, hsm4.2, h4'⟩; simp [this]

end ForestCoverBipartiteF5B7
