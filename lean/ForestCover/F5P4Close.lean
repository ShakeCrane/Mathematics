-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

set_option maxHeartbeats 4000000
set_option linter.all false

namespace F5P4Close

namespace ForestCoverBipartiteF5P4

def p4Opp (u v : Fin 8) : Bool := (u.val % 2) != (v.val % 2)

def p4Adj (u v : Fin 8) : Bool :=
  p4Opp u v &&
  !((u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 2 && v == 1) ||
    (u == 2 && v == 3) || (u == 3 && v == 2))

def c8 (i : Fin 8) : Fin 8 :=
  match i.val with
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 6 | 5 => 5 | 6 => 2 | _ => 7

theorem c8_is_cycle : ∀ i : Fin 8, p4Adj (c8 i) (c8 (i + 1)) = true := by decide

theorem c8_injective : Function.Injective c8 := by decide

def hasBit (m : Nat) (x : Fin 8) : Bool := ((m >>> x.val) &&& 1) == 1

def pop8 (m : Nat) : Nat :=
  (if hasBit m 0 then 1 else 0) + (if hasBit m 1 then 1 else 0) +
  (if hasBit m 2 then 1 else 0) + (if hasBit m 3 then 1 else 0) +
  (if hasBit m 4 then 1 else 0) + (if hasBit m 5 then 1 else 0) +
  (if hasBit m 6 then 1 else 0) + (if hasBit m 7 then 1 else 0)

def p4GoodEdge (m1 m2 : Nat) (i : Fin 8) : Bool :=
  (hasBit m1 (c8 i) && hasBit m2 (c8 (i + 1))) ||
  (hasBit m1 (c8 (i + 1)) && hasBit m2 (c8 i))

def p4GoodMask (m1 m2 : Nat) : Nat :=
  (if p4GoodEdge m1 m2 0 then 1 else 0) + (if p4GoodEdge m1 m2 1 then 2 else 0) +
  (if p4GoodEdge m1 m2 2 then 4 else 0) + (if p4GoodEdge m1 m2 3 then 8 else 0) +
  (if p4GoodEdge m1 m2 4 then 16 else 0) + (if p4GoodEdge m1 m2 5 then 32 else 0) +
  (if p4GoodEdge m1 m2 6 then 64 else 0) + (if p4GoodEdge m1 m2 7 then 128 else 0)

def maskSub (g e : Nat) : Bool := (g &&& e) == g

private lemma hasBit_eq_testBit (m : Nat) (i : Fin 8) : hasBit m i = m.testBit i.val := by
  simp only [hasBit, Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> i.val) % 2 == 1 <;> simp_all

private lemma hasBit_of_maskSub {g e : Nat} {i : Fin 8}
    (hsub : maskSub g e = true) (hg : hasBit g i = true) : hasBit e i = true := by
  simp only [maskSub, beq_iff_eq] at hsub
  rw [hasBit_eq_testBit] at hg ⊢
  have ht : (g &&& e).testBit i.val = true := by rw [hsub]; exact hg
  rw [Nat.testBit_and] at ht
  exact (Bool.and_eq_true _ _ |>.mp ht).2

private lemma pop8_mono {g e : Nat} (hsub : maskSub g e = true) : pop8 g ≤ pop8 e := by
  have hle : ∀ i : Fin 8, (if hasBit g i then 1 else 0) ≤ (if hasBit e i then 1 else 0) := fun i => by
    by_cases hg : hasBit g i = true
    · simp [hg, hasBit_of_maskSub hsub hg]
    · simp [hg]
  unfold pop8
  have := hle 0; have := hle 1; have := hle 2; have := hle 3
  have := hle 4; have := hle 5; have := hle 6; have := hle 7
  omega

private lemma p4GoodMask_lt (a b : Nat) : p4GoodMask a b < 256 := by
  unfold p4GoodMask
  split_ifs <;> omega

private lemma eq_of_sub_eq_pop2 {g1 g2 e : Nat}
    (hg1_lt : g1 < 256) (hg2_lt : g2 < 256)
    (h1 : 2 ≤ pop8 g1) (h2 : 2 ≤ pop8 g2) (he : pop8 e ≤ 2)
    (hs1 : maskSub g1 e = true) (hs2 : maskSub g2 e = true) : g1 = g2 := by
  have hg_eq_e : ∀ g : Nat, 2 ≤ pop8 g → maskSub g e = true → ∀ i : Fin 8, hasBit g i = hasBit e i := by
    intro g hg hsub i
    have hle : ∀ j : Fin 8, (if hasBit g j then 1 else 0) ≤ (if hasBit e j then 1 else 0) := fun j => by
      by_cases hj : hasBit g j = true
      · simp [hj, hasBit_of_maskSub hsub hj]
      · simp [hj]
    have h0 := hle 0; have h1' := hle 1; have h2' := hle 2; have h3' := hle 3
    have h4' := hle 4; have h5' := hle 5; have h6' := hle 6; have h7' := hle 7
    have heq_ite : (if hasBit g i then 1 else 0) = (if hasBit e i then 1 else 0) := by
      unfold pop8 at hg he
      fin_cases i
      · change (if hasBit g 0 then 1 else 0) = (if hasBit e 0 then 1 else 0); omega
      · change (if hasBit g 1 then 1 else 0) = (if hasBit e 1 then 1 else 0); omega
      · change (if hasBit g 2 then 1 else 0) = (if hasBit e 2 then 1 else 0); omega
      · change (if hasBit g 3 then 1 else 0) = (if hasBit e 3 then 1 else 0); omega
      · change (if hasBit g 4 then 1 else 0) = (if hasBit e 4 then 1 else 0); omega
      · change (if hasBit g 5 then 1 else 0) = (if hasBit e 5 then 1 else 0); omega
      · change (if hasBit g 6 then 1 else 0) = (if hasBit e 6 then 1 else 0); omega
      · change (if hasBit g 7 then 1 else 0) = (if hasBit e 7 then 1 else 0); omega
    cases hgi : hasBit g i <;> cases hei : hasBit e i <;> simp [hgi, hei] at heq_ite ⊢
  have hg1_e := hg_eq_e g1 h1 hs1
  have hg2_e := hg_eq_e g2 h2 hs2
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 8
  · rw [← hasBit_eq_testBit g1 ⟨k, hk⟩, ← hasBit_eq_testBit g2 ⟨k, hk⟩]
    exact (hg1_e ⟨k, hk⟩).trans (hg2_e ⟨k, hk⟩).symm
  · have hpow : 256 ≤ 2 ^ k := by
      calc 256 = 2 ^ 8 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hg1_lt hpow),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hg2_lt hpow)]

def p4Masks49 : List Nat :=
  [55, 62, 63, 103, 110, 111, 117, 119, 124, 125, 126, 127,
   151, 158, 159, 179, 183, 186, 187, 190, 191, 199, 206, 207,
   213, 215, 220, 221, 222, 223, 227, 231, 234, 235, 238, 239,
   241, 243, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]

def p4Masks10 : List Nat := [55, 117, 179, 186, 206, 213, 220, 234, 241, 248]

def p4Masks18 : List Nat :=
  [55, 62, 103, 110, 117, 124, 151, 158, 179, 186, 199, 206, 213, 220, 227, 234, 241, 248]

def p4Exc4 : List Nat := [103, 110, 117, 234]

private def p4Le3Check (m1 : Nat) : Bool :=
  p4Masks49.all fun m2 =>
    !(pop8 (p4GoodMask m1 m2) ≤ 3) || (m1 == m2 && pop8 m1 == 5 && m1 ∈ p4Masks18)

private lemma p4_all_le3_check : p4Masks49.all p4Le3Check = true := by decide

private def p4Ge2Check (m1 : Nat) : Bool :=
  p4Masks49.all fun m2 => 2 ≤ pop8 (p4GoodMask m1 m2)

private lemma p4_all_ge2_check : p4Masks49.all p4Ge2Check = true := by decide

theorem p4_good_edges_ge_two {m1 m2 : Nat} (h1 : m1 ∈ p4Masks49) (h2 : m2 ∈ p4Masks49) :
    2 ≤ pop8 (p4GoodMask m1 m2) := by
  have hc := List.all_eq_true.mp p4_all_ge2_check m1 h1
  simpa using List.all_eq_true.mp hc m2 h2

theorem p4_le_three_forces_five_and_eq {m1 m2 : Nat}
    (h1 : m1 ∈ p4Masks49) (h2 : m2 ∈ p4Masks49)
    (hle : pop8 (p4GoodMask m1 m2) ≤ 3) :
    m1 = m2 ∧ pop8 m1 = 5 ∧ m1 ∈ p4Masks18 := by
  have hc := List.all_eq_true.mp p4_all_le3_check m1 h1
  have h := List.all_eq_true.mp hc m2 h2
  simp only [hle, decide_true, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def p4Le2UniqueCheck : Bool :=
  p4Masks18.all fun m1 =>
    !(pop8 (p4GoodMask m1 m1) ≤ 2) ||
    (m1 ∈ p4Masks10 &&
      p4Masks18.all fun m2 =>
        !(pop8 (p4GoodMask m2 m2) ≤ 2) ||
        (p4GoodMask m1 m1 != p4GoodMask m2 m2) ||
        (m1 == m2))

private lemma p4_le2_unique_check : p4Le2UniqueCheck = true := by decide

private def p4MissTwoCheck (m : Nat) : Bool :=
  let verts : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
  verts.any fun x => verts.any fun y =>
    (x != y) && !p4Adj x y && !hasBit m x && !hasBit m y

private lemma p4_all10_miss_two : p4Masks10.all p4MissTwoCheck = true := by decide

theorem p4_hall3_common_two_misses {m1 n1 m2 n2 m3 n3 e : Nat}
    (hm1 : m1 ∈ p4Masks49) (hn1 : n1 ∈ p4Masks49)
    (hm2 : m2 ∈ p4Masks49) (hn2 : n2 ∈ p4Masks49)
    (hm3 : m3 ∈ p4Masks49) (hn3 : n3 ∈ p4Masks49)
    (he : pop8 e ≤ 2)
    (hs1 : maskSub (p4GoodMask m1 n1) e = true)
    (hs2 : maskSub (p4GoodMask m2 n2) e = true)
    (hs3 : maskSub (p4GoodMask m3 n3) e = true) :
    m1 = m2 ∧ m1 = m3 ∧ m1 = n1 ∧ m2 = n2 ∧ m3 = n3 ∧
    ∃ x y : Fin 8, x ≠ y ∧ p4Adj x y = false ∧ hasBit m1 x = false ∧ hasBit m1 y = false := by
  have hc1 := p4_le_three_forces_five_and_eq hm1 hn1 (le_trans (pop8_mono hs1) (by omega))
  have hc2 := p4_le_three_forces_five_and_eq hm2 hn2 (le_trans (pop8_mono hs2) (by omega))
  have hc3 := p4_le_three_forces_five_and_eq hm3 hn3 (le_trans (pop8_mono hs3) (by omega))
  have hs1' : maskSub (p4GoodMask m1 m1) e = true := by rw [← hc1.1] at hs1; exact hs1
  have hs2' : maskSub (p4GoodMask m2 m2) e = true := by rw [← hc2.1] at hs2; exact hs2
  have hs3' : maskSub (p4GoodMask m3 m3) e = true := by rw [← hc3.1] at hs3; exact hs3
  have hg1_le2 : pop8 (p4GoodMask m1 m1) ≤ 2 := le_trans (pop8_mono hs1') he
  have hg2_le2 : pop8 (p4GoodMask m2 m2) ≤ 2 := le_trans (pop8_mono hs2') he
  have hg3_le2 : pop8 (p4GoodMask m3 m3) ≤ 2 := le_trans (pop8_mono hs3') he
  have h1_eq : m1 = m2 := by
    have hchk := List.all_eq_true.mp p4_le2_unique_check m1 hc1.2.2
    simp only [hg1_le2, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchk
    have h2 := List.all_eq_true.mp hchk.2 m2 hc2.2.2
    simp only [hg2_le2, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
    rcases h2 with hne | heq
    · exfalso; exact hne (eq_of_sub_eq_pop2 (p4GoodMask_lt _ _) (p4GoodMask_lt _ _)
        (p4_good_edges_ge_two hm1 hm1) (p4_good_edges_ge_two hm2 hm2) he hs1' hs2')
    · exact heq
  have h13_eq : m1 = m3 := by
    have hchk := List.all_eq_true.mp p4_le2_unique_check m1 hc1.2.2
    simp only [hg1_le2, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hchk
    have h2 := List.all_eq_true.mp hchk.2 m3 hc3.2.2
    simp only [hg3_le2, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h2
    rcases h2 with hne | heq
    · exfalso; exact hne (eq_of_sub_eq_pop2 (p4GoodMask_lt _ _) (p4GoodMask_lt _ _)
        (p4_good_edges_ge_two hm1 hm1) (p4_good_edges_ge_two hm3 hm3) he hs1' hs3')
    · exact heq
  have hm1_10 : m1 ∈ p4Masks10 := by
    have hchk := List.all_eq_true.mp p4_le2_unique_check m1 hc1.2.2
    simp only [hg1_le2, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact hchk.1
  have hmiss := List.all_eq_true.mp p4_all10_miss_two m1 hm1_10
  simp only [p4MissTwoCheck, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hmiss
  obtain ⟨x, _, y, _, ⟨⟨⟨hxy, hadj⟩, hmx⟩, hmy⟩⟩ := hmiss
  exact ⟨h1_eq, h13_eq, hc1.1, hc2.1, hc3.1, x, y, hxy, hadj, hmx, hmy⟩

theorem p4_exc4_double_star :
    p4Adj 4 7 = true ∧
    ∀ m ∈ p4Exc4, !(hasBit m 4 && hasBit m 7) = true := by decide

private def p4Hall4CheckFor (e : Nat) : Bool :=
  let hits := p4Masks18.filter fun m => maskSub (p4GoodMask m m) e
  let verts : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
  (verts.any fun x => hits.all fun m => !hasBit m x) ||
  (hits.all fun m => m ∈ p4Exc4)

private lemma p4_hall4_pair (i j : Fin 8) :
    ∀ k : Fin 8, i.val < j.val → j.val < k.val →
    p4Hall4CheckFor ((1 <<< i.val) + (1 <<< j.val) + (1 <<< k.val)) = true := by
  revert i j
  decide

private lemma p4_triple_exists {e : Nat} (he_lt : e < 256) (hpop : pop8 e = 3) :
    ∃ i j k : Fin 8, i.val < j.val ∧ j.val < k.val ∧
    e = (1 <<< i.val) + (1 <<< j.val) + (1 <<< k.val) := by
  have hb_eq : ∀ n : Fin 8, (if hasBit e n then 1 else 0) = (e / 2 ^ n.val) % 2 := fun n => by
    simp only [hasBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hm : (e / 2 ^ n.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (e / 2 ^ n.val) % 2 = 1 <;> simp_all
  have he_sum : e =
      (if hasBit e 0 then 1 else 0) + (if hasBit e 1 then 2 else 0) +
      (if hasBit e 2 then 4 else 0) + (if hasBit e 3 then 8 else 0) +
      (if hasBit e 4 then 16 else 0) + (if hasBit e 5 then 32 else 0) +
      (if hasBit e 6 then 64 else 0) + (if hasBit e 7 then 128 else 0) := by
    have h0 : (if hasBit e 0 then 1 else 0) = e % 2 := by simpa using hb_eq 0
    have h1 : (if hasBit e 1 then 1 else 0) = (e / 2) % 2 := by simpa using hb_eq 1
    have h2 : (if hasBit e 2 then 1 else 0) = (e / 4) % 2 := by simpa using hb_eq 2
    have h3 : (if hasBit e 3 then 1 else 0) = (e / 8) % 2 := by simpa using hb_eq 3
    have h4 : (if hasBit e 4 then 1 else 0) = (e / 16) % 2 := by simpa using hb_eq 4
    have h5 : (if hasBit e 5 then 1 else 0) = (e / 32) % 2 := by simpa using hb_eq 5
    have h6 : (if hasBit e 6 then 1 else 0) = (e / 64) % 2 := by simpa using hb_eq 6
    have h7 : (if hasBit e 7 then 1 else 0) = (e / 128) % 2 := by simpa using hb_eq 7
    have hm : ∀ (c : Bool) (w : Nat), (if c = true then w else 0) = w * (if c = true then 1 else 0) :=
      fun c w => by cases c <;> simp
    rw [hm (hasBit e 1) 2, hm (hasBit e 2) 4, hm (hasBit e 3) 8, hm (hasBit e 4) 16,
        hm (hasBit e 5) 32, hm (hasBit e 6) 64, hm (hasBit e 7) 128,
        h0, h1, h2, h3, h4, h5, h6, h7]
    omega
  let l : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7].filter (hasBit e)
  have hlen : l.length = 3 := by
    have : ∀ (f : Fin 8 → Bool),
        ([0, 1, 2, 3, 4, 5, 6, 7].filter f).length =
        (if f 0 then 1 else 0) + (if f 1 then 1 else 0) +
        (if f 2 then 1 else 0) + (if f 3 then 1 else 0) +
        (if f 4 then 1 else 0) + (if f 5 then 1 else 0) +
        (if f 6 then 1 else 0) + (if f 7 then 1 else 0) := fun f => by
      simp only [List.filter_cons, List.filter_nil]
      cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;>
      cases f 4 <;> cases f 5 <;> cases f 6 <;> cases f 7 <;> rfl
    exact (this (hasBit e)).trans hpop
  have hsum_l : ∀ (f : Fin 8 → Bool),
      (([0, 1, 2, 3, 4, 5, 6, 7].filter f).map fun x => 1 <<< x.val).sum =
      (if f 0 then 1 else 0) + (if f 1 then 2 else 0) +
      (if f 2 then 4 else 0) + (if f 3 then 8 else 0) +
      (if f 4 then 16 else 0) + (if f 5 then 32 else 0) +
      (if f 6 then 64 else 0) + (if f 7 then 128 else 0) := fun f => by
    simp only [List.filter_cons, List.filter_nil]
    cases f 0 <;> cases f 1 <;> cases f 2 <;> cases f 3 <;>
    cases f 4 <;> cases f 5 <;> cases f 6 <;> cases f 7 <;> rfl
  have hsorted : l.Pairwise (fun a b => a.val < b.val) := by
    have hbase : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Pairwise (fun a b => a.val < b.val) := by decide
    exact hbase.filter (hasBit e)
  rcases hl : l with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | _⟩⟩⟩
  · simp [hl] at hlen
  · simp [hl] at hlen
  · simp [hl] at hlen
  · rw [hl] at hsorted
    have hpair := List.pairwise_cons.mp hsorted
    have hpair2 := List.pairwise_cons.mp hpair.2
    have hij : i.val < j.val := hpair.1 j (by simp)
    have hjk : j.val < k.val := hpair2.1 k (by simp)
    refine ⟨i, j, k, hij, hjk, ?_⟩
    have hs := hsum_l (hasBit e)
    change (l.map fun x => 1 <<< x.val).sum = _ at hs
    rw [hl] at hs
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
    omega
  · simp [hl] at hlen

theorem p4_hall4_miss_or_double_star {m1 n1 m2 n2 m3 n3 m4 n4 e : Nat}
    (hm1 : m1 ∈ p4Masks49) (hn1 : n1 ∈ p4Masks49)
    (hm2 : m2 ∈ p4Masks49) (hn2 : n2 ∈ p4Masks49)
    (hm3 : m3 ∈ p4Masks49) (hn3 : n3 ∈ p4Masks49)
    (hm4 : m4 ∈ p4Masks49) (hn4 : n4 ∈ p4Masks49)
    (he_lt : e < 256) (he : pop8 e ≤ 3)
    (hs1 : maskSub (p4GoodMask m1 n1) e = true)
    (hs2 : maskSub (p4GoodMask m2 n2) e = true)
    (hs3 : maskSub (p4GoodMask m3 n3) e = true)
    (hs4 : maskSub (p4GoodMask m4 n4) e = true) :
    m1 = n1 ∧ m2 = n2 ∧ m3 = n3 ∧ m4 = n4 ∧
    ((∃ x : Fin 8, hasBit m1 x = false ∧ hasBit m2 x = false ∧
        hasBit m3 x = false ∧ hasBit m4 x = false) ∨
     (m1 ∈ p4Exc4 ∧ m2 ∈ p4Exc4 ∧ m3 ∈ p4Exc4 ∧ m4 ∈ p4Exc4)) := by
  have hc1 := p4_le_three_forces_five_and_eq hm1 hn1 (le_trans (pop8_mono hs1) he)
  have hc2 := p4_le_three_forces_five_and_eq hm2 hn2 (le_trans (pop8_mono hs2) he)
  have hc3 := p4_le_three_forces_five_and_eq hm3 hn3 (le_trans (pop8_mono hs3) he)
  have hc4 := p4_le_three_forces_five_and_eq hm4 hn4 (le_trans (pop8_mono hs4) he)
  have he_ge2 : 2 ≤ pop8 e := le_trans (p4_good_edges_ge_two hm1 hn1) (pop8_mono hs1)
  have hexpand : ∃ e' : Nat, e' < 256 ∧ pop8 e' = 3 ∧ ∀ g : Nat, maskSub g e = true → maskSub g e' = true := by
    by_cases h3 : pop8 e = 3
    · exact ⟨e, he_lt, h3, fun _ h => h⟩
    · have h2 : pop8 e = 2 := by omega
      have hmiss : ∃ i : Fin 8, hasBit e i = false := by
        by_contra hall; push Not at hall
        have hb : ∀ i : Fin 8, hasBit e i = true := fun i => by cases h : hasBit e i <;> simp_all
        unfold pop8 at h2
        simp [hb 0, hb 1, hb 2, hb 3, hb 4, hb 5, hb 6, hb 7] at h2
      obtain ⟨i, hbi⟩ := hmiss
      let e' := e ||| (1 <<< i.val)
      have hlt' : e' < 256 := by
        have hpow : 1 <<< i.val < 256 := by fin_cases i <;> decide
        have := Nat.or_lt_two_pow (n := 8) he_lt hpow
        simpa using this
      have hbit_e' : ∀ j : Fin 8, hasBit e' j = (hasBit e j || (j == i)) := fun j => by
        rw [hasBit_eq_testBit, hasBit_eq_testBit]
        show (e ||| (1 <<< i.val)).testBit j.val = (e.testBit j.val || (j == i))
        rw [Nat.testBit_or, Nat.testBit_shiftLeft]
        by_cases hj : j = i
        · subst hj; simp
        · have hfalse : (decide (j.val ≥ i.val) && (1 : Nat).testBit (j.val - i.val)) = false := by
            fin_cases i <;> fin_cases j <;> simp_all <;> decide
          rw [hfalse, beq_false_of_ne hj]
      have hp3 : pop8 e' = 3 := by
        unfold pop8 at h2 ⊢
        simp only [hbit_e']
        fin_cases i <;> simp_all <;> omega
      refine ⟨e', hlt', hp3, fun g hg => ?_⟩
      simp only [maskSub, beq_iff_eq] at hg ⊢
      have hsub_or : g &&& e' = (g &&& e) ||| (g &&& (1 <<< i.val)) := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [e', Nat.testBit_and, Nat.testBit_or, Bool.and_or_distrib_left]
      rw [hsub_or, hg]
      have hgi : hasBit g i = false := by
        cases hg' : hasBit g i
        · rfl
        · exfalso
          have hsub_g : maskSub g e = true := by simp [maskSub, hg]
          have := hasBit_of_maskSub hsub_g hg'
          rw [hbi] at this; cases this
      have hzero : g &&& (1 <<< i.val) = 0 := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.testBit_shiftLeft]
        simp only [Nat.zero_testBit]
        by_cases hk : k = i.val
        · subst hk; rw [← hasBit_eq_testBit g i, hgi]; simp
        · have hfalse : (decide (k ≥ i.val) && (1 : Nat).testBit (k - i.val)) = false := by
            by_cases hle : i.val ≤ k
            · have hpos : 0 < k - i.val := by omega
              have hlt1 : 1 < 2 ^ (k - i.val) := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
                calc 1 < 2 ^ 1 := by decide
                  _ ≤ 2 ^ (k - i.val) := this
              simp [hle, Nat.testBit_eq_false_of_lt hlt1]
            · simp [hle]
          rw [hfalse, Bool.and_false]
      rw [hzero, Nat.or_zero]
  obtain ⟨e', he'_lt, he'_3, hmono⟩ := hexpand
  obtain ⟨i, j, k, hij, hjk, he'_eq⟩ := p4_triple_exists he'_lt he'_3
  have hchk := p4_hall4_pair i j k hij hjk
  rw [← he'_eq] at hchk
  simp only [p4Hall4CheckFor, Bool.or_eq_true, List.any_eq_true, List.all_eq_true,
    List.mem_filter, Bool.not_eq_true', decide_eq_true_eq] at hchk
  refine ⟨hc1.1, hc2.1, hc3.1, hc4.1, ?_⟩
  have hs1' : maskSub (p4GoodMask m1 m1) e = true := by rw [← hc1.1] at hs1; exact hs1
  have hs2' : maskSub (p4GoodMask m2 m2) e = true := by rw [← hc2.1] at hs2; exact hs2
  have hs3' : maskSub (p4GoodMask m3 m3) e = true := by rw [← hc3.1] at hs3; exact hs3
  have hs4' : maskSub (p4GoodMask m4 m4) e = true := by rw [← hc4.1] at hs4; exact hs4
  rcases hchk with ⟨x, _, hx⟩ | hexc
  · left
    exact ⟨x,
      hx m1 ⟨hc1.2.2, hmono _ hs1'⟩,
      hx m2 ⟨hc2.2.2, hmono _ hs2'⟩,
      hx m3 ⟨hc3.2.2, hmono _ hs3'⟩,
      hx m4 ⟨hc4.2.2, hmono _ hs4'⟩⟩
  · right
    exact ⟨hexc m1 ⟨hc1.2.2, hmono _ hs1'⟩,
      hexc m2 ⟨hc2.2.2, hmono _ hs2'⟩,
      hexc m3 ⟨hc3.2.2, hmono _ hs3'⟩,
      hexc m4 ⟨hc4.2.2, hmono _ hs4'⟩⟩

def p4Witness6 : List (List (Fin 8)) :=
  [[0, 1, 2, 4, 6], [1, 2, 3, 5, 7],
   [0, 1, 2, 3, 4], [0, 1, 2, 3, 5], [0, 1, 2, 3, 6], [0, 1, 2, 3, 7]]

def p4WitnessProp (m : Nat) : Bool :=
  let b : Fin 8 → Bool := hasBit m
  let bt (i : Fin 8) : Nat := if b i then 1 else 0

  let w1 := (!b 1 && !(b 4 && b 6)) || (b 1 && !b 4 && !b 6)

  let w2 := (!b 2 && !(b 5 && b 7)) || (b 2 && !b 5 && !b 7)

  let w3 := (bt 0 + bt 3 + bt 4 + bt 1) ≤ 1

  let w4 := (bt 3 + bt 0 + bt 5 + bt 2) ≤ 1

  let w5 := (bt 0 + bt 3 + bt 6 + bt 1) ≤ 1

  let w6 := (bt 3 + bt 0 + bt 7 + bt 2) ≤ 1
  w1 || w2 || w3 || w4 || w5 || w6

private lemma p4_mem49_block (base : Fin 4) : ∀ r : Fin 64,
    let m := base.val * 64 + r.val
    (!(5 ≤ pop8 m) || ((decide (m ∈ p4Masks49)) == !(p4WitnessProp m))) = true := by
  revert base; decide

theorem p4_mask_mem_49_iff_no_witness {m : Nat} (hm_lt : m < 256) (hdeg : 5 ≤ pop8 m) :
    m ∈ p4Masks49 ↔ p4WitnessProp m = false := by
  have h := p4_mem49_block ⟨m / 64, by omega⟩ ⟨m % 64, Nat.mod_lt _ (by omega)⟩
  have heq : (m / 64) * 64 + m % 64 = m := by omega
  dsimp only at h
  rw [heq] at h
  simp only [hdeg, decide_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
  cases hw : p4WitnessProp m <;> simp_all

end ForestCoverBipartiteF5P4

namespace ForestCoverBipartiteF5P4Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in

private theorem isAcyclic_induce_of_eq {S T : Finset V} (h : S = T)
    (hS : (G.induce (S : Set V)).IsAcyclic) :
    (G.induce (T : Set V)).IsAcyclic := by
  subst h; exact hS

omit [Fintype V] in

theorem isAcyclic_induce_insert_deg_le_one {S : Finset V} {x : V}
    (_hx : x ∉ S)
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
        have h1 : c'.edges.map (Sym2.map Subtype.val) =
            (c'.support.map Subtype.val).zipWith (fun a b => s(a, b)) (c'.support.map Subtype.val).tail :=
          hwalk_e c'
        have h2 : c.edges.map (Sym2.map Subtype.val) =
            (c.support.map Subtype.val).zipWith (fun a b => s(a, b)) (c.support.map Subtype.val).tail :=
          hwalk_e c
        rw [h1, h2, hedges_eq hc']
      have hc_nd_e : (c.edges.map (Sym2.map Subtype.val)).Nodup :=
        hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
      rw [← hmap_e] at hc_nd_e
      exact List.Nodup.of_map _ hc_nd_e
    exact ⟨⟨⟨hnd_edges⟩, hne_nil⟩, hnd_tail⟩
  exact hS c' hc'_cyc

omit [Fintype V] [DecidableEq V] in

theorem isAcyclic_induce_card_le_two {S : Finset V} (hcard : S.card ≤ 2) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.support.tail.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]
    have := hc.three_le_length; omega
  have hle : c.support.tail.length ≤ Fintype.card (S : Set V) :=
    hc.support_nodup.length_le_card
  have hfc : Fintype.card (S : Set V) = S.card := by simp
  omega

omit [Fintype V] [DecidableEq V] in

theorem isAcyclic_induce_of_indep {S : Finset V}
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) :
    (G.induce (S : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 0 < c.length := by have := hc.three_le_length; omega
  have hadj := c.adj_getVert_succ (i := 0) hlen
  exact hind _ (c.getVert 0).2 _ (c.getVert 1).2 hadj

omit [Fintype V] in

theorem isAcyclic_double_star_six {s0 s1 s2 s3 u w : V}
    (hi : ∀ x ∈ ({s0, s1, s2, s3} : Finset V), ∀ y ∈ ({s0, s1, s2, s3} : Finset V), ¬ G.Adj x y)
    (hno : ∀ x ∈ ({s0, s1, s2, s3} : Finset V), ¬ (G.Adj x u ∧ G.Adj x w)) :
    (G.induce (({s0, s1, s2, s3, u, w} : Finset V) : Set V)).IsAcyclic := by
  have step : ∀ (S : Finset V) (x : V),
      x ∈ ({s0, s1, s2, s3} : Finset V) →
      S ⊆ ({s0, s1, s2, s3, u, w} : Finset V) →
      (G.induce (S : Set V)).IsAcyclic →
      (G.induce ((insert x S : Finset V) : Set V)).IsAcyclic := by
    intro S x hxI hsub hS
    by_cases hmem : x ∈ S
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hmem).symm hS
    · refine isAcyclic_induce_insert_deg_le_one hmem ?_ hS
      intro a ha b hb hxa hxb
      have h_or : ∀ t ∈ ({s0, s1, s2, s3, u, w} : Finset V), G.Adj x t → t = u ∨ t = w := by
        intro t ht hxt
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxt (hi x hxI _ (by simp))
        · exact absurd hxt (hi x hxI _ (by simp))
        · exact absurd hxt (hi x hxI _ (by simp))
        · exact absurd hxt (hi x hxI _ (by simp))
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases h_or a (hsub ha) hxa with rfl | rfl <;> rcases h_or b (hsub hb) hxb with rfl | rfl
      · rfl
      · exact absurd ⟨hxa, hxb⟩ (hno x hxI)
      · exact absurd ⟨hxb, hxa⟩ (hno x hxI)
      · rfl
  have hbase : (G.induce (({u, w} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_card_le_two Finset.card_le_two
  have h1 := step {u, w} s3 (by simp) (by intro t ht; simp_all) hbase
  have h2 := step (insert s3 {u, w}) s2 (by simp) (by intro t ht; simp_all) h1
  have h3 := step (insert s2 (insert s3 {u, w})) s1 (by simp) (by intro t ht; simp_all) h2
  have h4 := step (insert s1 (insert s2 (insert s3 {u, w}))) s0 (by simp) (by intro t ht; simp_all) h3
  exact isAcyclic_induce_of_eq (by ext t; simp) h4

omit [Fintype V] in

private theorem isAcyclic_p3 {b d e : V} (h_de : ¬ G.Adj d e) :
    (G.induce (({b, d, e} : Finset V) : Set V)).IsAcyclic := by
  have hbe : (G.induce (({b, e} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_card_le_two Finset.card_le_two
  have h1 : (G.induce ((insert d {b, e} : Finset V) : Set V)).IsAcyclic := by
    by_cases hd : d ∈ ({b, e} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hd).symm hbe
    · refine isAcyclic_induce_insert_deg_le_one hd ?_ hbe
      intro t ht s hs hdt hds
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht hs
      rcases ht with rfl | rfl <;> rcases hs with rfl | rfl
      · rfl
      · exact absurd hds h_de
      · exact absurd hdt h_de
      · rfl
  exact isAcyclic_induce_of_eq (by ext t; simp [or_left_comm]) h1

theorem isAcyclic_induce_of_p3_ext {v a b c d e : V}
    (h_ad : ¬ G.Adj a d) (h_ae : ¬ G.Adj a e) (h_ab : ¬ G.Adj a b) (h_ac : ¬ G.Adj a c)
    (h_cd : ¬ G.Adj c d) (h_ce : ¬ G.Adj c e) (h_cb : ¬ G.Adj c b)
    (h_de : ¬ G.Adj d e)
    (hv : (¬ G.Adj v b ∧ ¬ (G.Adj v d ∧ G.Adj v e)) ∨
          (G.Adj v b ∧ ¬ G.Adj v d ∧ ¬ G.Adj v e)) :
    (G.induce (({v, a, b, c, d, e} : Finset V) : Set V)).IsAcyclic := by
  have hbde : (G.induce (({b, d, e} : Finset V) : Set V)).IsAcyclic := isAcyclic_p3 h_de
  have hcore : (G.induce ((insert v {b, d, e} : Finset V) : Set V)).IsAcyclic := by
    by_cases hvmem : v ∈ ({b, d, e} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hvmem).symm hbde
    · refine isAcyclic_induce_insert_deg_le_one hvmem ?_ hbde
      intro x hx y hy hvx hvy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hv with ⟨hvb, hvde⟩ | ⟨_, hvd, hve⟩
      · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hvx hvb
        · exact absurd hvx hvb
        · exact absurd hvy hvb
        · rfl
        · exact absurd ⟨hvx, hvy⟩ hvde
        · exact absurd hvy hvb
        · exact absurd ⟨hvy, hvx⟩ hvde
        · rfl
      · rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · rfl
        · exact absurd hvy hvd
        · exact absurd hvy hve
        · exact absurd hvx hvd
        · exact absurd hvx hvd
        · exact absurd hvx hvd
        · exact absurd hvx hve
        · exact absurd hvx hve
        · exact absurd hvx hve
  have hadd_c : (G.induce ((insert c (insert v {b, d, e}) : Finset V) : Set V)).IsAcyclic := by
    by_cases hcm : c ∈ insert v ({b, d, e} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hcm).symm hcore
    · refine isAcyclic_induce_insert_deg_le_one hcm ?_ hcore
      intro x hx y hy hcx hcy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hcy h_cb
      · exact absurd hcy h_cd
      · exact absurd hcy h_ce
      · exact absurd hcx h_cb
      · exact absurd hcx h_cb
      · exact absurd hcx h_cb
      · exact absurd hcx h_cb
      · exact absurd hcx h_cd
      · exact absurd hcx h_cd
      · exact absurd hcx h_cd
      · exact absurd hcx h_cd
      · exact absurd hcx h_ce
      · exact absurd hcx h_ce
      · exact absurd hcx h_ce
      · exact absurd hcx h_ce
  have hadd_a : (G.induce ((insert a (insert c (insert v {b, d, e})) : Finset V) : Set V)).IsAcyclic := by
    by_cases ham : a ∈ insert c (insert v ({b, d, e} : Finset V))
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem ham).symm hadd_c
    · refine isAcyclic_induce_insert_deg_le_one ham ?_ hadd_c
      intro x hx y hy hax hay
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact absurd hax h_ac
      · exact absurd hax h_ac
      · exact absurd hax h_ac
      · exact absurd hax h_ac
      · exact absurd hax h_ac
      · exact absurd hay h_ac
      · rfl
      · exact absurd hay h_ab
      · exact absurd hay h_ad
      · exact absurd hay h_ae
      · exact absurd hax h_ab
      · exact absurd hax h_ab
      · exact absurd hax h_ab
      · exact absurd hax h_ab
      · exact absurd hax h_ab
      · exact absurd hax h_ad
      · exact absurd hax h_ad
      · exact absurd hax h_ad
      · exact absurd hax h_ad
      · exact absurd hax h_ad
      · exact absurd hax h_ae
      · exact absurd hax h_ae
      · exact absurd hax h_ae
      · exact absurd hax h_ae
      · exact absurd hax h_ae
  exact isAcyclic_induce_of_eq (by ext t; simp [or_left_comm]) hadd_a

theorem isAcyclic_induce_of_p4_ext {v a b c d e : V}
    (h_ac : ¬ G.Adj a c) (h_ad : ¬ G.Adj a d) (h_bd : ¬ G.Adj b d)
    (h_ea : ¬ G.Adj e a) (h_eb : ¬ G.Adj e b) (h_ec : ¬ G.Adj e c) (h_ed : ¬ G.Adj e d)
    (hv_deg : ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V),
      G.Adj v x → G.Adj v y → x = y) :
    (G.induce (({v, a, b, c, d, e} : Finset V) : Set V)).IsAcyclic := by
  have hbcd : (G.induce (({b, c, d} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_of_eq (by ext t; simp [or_left_comm]) (isAcyclic_p3 (b := c) h_bd)
  have habcd : (G.induce ((insert a {b, c, d} : Finset V) : Set V)).IsAcyclic := by
    by_cases hm : a ∈ ({b, c, d} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hm).symm hbcd
    · refine isAcyclic_induce_insert_deg_le_one hm ?_ hbcd
      intro x hx y hy hax hay
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rfl
      · exact absurd hay h_ac
      · exact absurd hay h_ad
      · exact absurd hax h_ac
      · rfl
      · exact absurd hax h_ac
      · exact absurd hax h_ad
      · exact absurd hax h_ad
      · rfl
  have habcd' : (G.induce (({a, b, c, d} : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_of_eq (by ext t; simp) habcd
  have hvp4 : (G.induce ((insert v {a, b, c, d} : Finset V) : Set V)).IsAcyclic := by
    by_cases hm : v ∈ ({a, b, c, d} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hm).symm habcd'
    · exact isAcyclic_induce_insert_deg_le_one hm hv_deg habcd'
  have hadd_e : (G.induce ((insert e (insert v {a, b, c, d}) : Finset V) : Set V)).IsAcyclic := by
    by_cases hm : e ∈ insert v ({a, b, c, d} : Finset V)
    · exact isAcyclic_induce_of_eq (Finset.insert_eq_of_mem hm).symm hvp4
    · refine isAcyclic_induce_insert_deg_le_one hm ?_ hvp4
      intro x hx y hy hex hey
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact absurd hey h_ea
      · exact absurd hey h_eb
      · exact absurd hey h_ec
      · exact absurd hey h_ed
      · exact absurd hex h_ea
      · exact absurd hex h_ea
      · exact absurd hex h_ea
      · exact absurd hex h_ea
      · exact absurd hex h_ea
      · exact absurd hex h_eb
      · exact absurd hex h_eb
      · exact absurd hex h_eb
      · exact absurd hex h_eb
      · exact absurd hex h_eb
      · exact absurd hex h_ec
      · exact absurd hex h_ec
      · exact absurd hex h_ec
      · exact absurd hex h_ec
      · exact absurd hex h_ec
      · exact absurd hex h_ed
      · exact absurd hex h_ed
      · exact absurd hex h_ed
      · exact absurd hex h_ed
      · exact absurd hex h_ed
  exact isAcyclic_induce_of_eq (by ext t; simp [or_comm, or_left_comm]) hadd_e

end ForestCoverBipartiteF5P4Graph

namespace ForestCoverBipartiteF5P4Close

open ForestCoverBipartiteF5P4 ForestCoverBipartiteF5P4Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def p4Mask (f : Fin 8 → V) (v : V) : Nat :=
  (if G.Adj v (f 0) then 1 else 0) + (if G.Adj v (f 1) then 2 else 0) +
  (if G.Adj v (f 2) then 4 else 0) + (if G.Adj v (f 3) then 8 else 0) +
  (if G.Adj v (f 4) then 16 else 0) + (if G.Adj v (f 5) then 32 else 0) +
  (if G.Adj v (f 6) then 64 else 0) + (if G.Adj v (f 7) then 128 else 0)

omit [DecidableEq V] in
lemma p4Mask_lt (f : Fin 8 → V) (v : V) : p4Mask G f v < 256 := by
  unfold p4Mask
  split_ifs <;> omega

omit [DecidableEq V] in
lemma hasBit_p4Mask (f : Fin 8 → V) (v : V) (i : Fin 8) :
    hasBit (p4Mask G f v) i = decide (G.Adj v (f i)) := by
  have hbit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ j : Fin 8,
      hasBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
              (if b2 then 4 else 0) + (if b3 then 8 else 0) +
              (if b4 then 16 else 0) + (if b5 then 32 else 0) +
              (if b6 then 64 else 0) + (if b7 then 128 else 0)) j =
      match j.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 j
    have hm : ∀ (m : Nat) (k : Nat), (((m >>> k) &&& 1) == 1) = decide ((m / 2 ^ k) % 2 = 1) := by
      intro m k
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases h : m / 2 ^ k % 2 = 1 <;> simp [h]
    unfold hasBit
    rw [hm]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    fin_cases j <;> rfl
  unfold p4Mask
  have hif : ∀ (p : Prop) [Decidable p] (n : Nat),
      (if p then n else 0) = (if decide p then n else 0) := fun p _ n => by
    by_cases h : p <;> simp [h]
  simp only [hif (G.Adj v (f 0)), hif (G.Adj v (f 1)), hif (G.Adj v (f 2)), hif (G.Adj v (f 3)),
    hif (G.Adj v (f 4)), hif (G.Adj v (f 5)), hif (G.Adj v (f 6)), hif (G.Adj v (f 7))]
  rw [hbit]
  fin_cases i <;> rfl

omit [DecidableEq V] in
lemma hasBit_p4Mask_eq_true (f : Fin 8 → V) (v : V) (i : Fin 8) :
    hasBit (p4Mask G f v) i = true ↔ G.Adj v (f i) := by
  rw [hasBit_p4Mask, decide_eq_true_iff]

omit [DecidableEq V] in
lemma hasBit_p4Mask_eq_false (f : Fin 8 → V) (v : V) (i : Fin 8) :
    hasBit (p4Mask G f v) i = false ↔ ¬ G.Adj v (f i) := by
  rw [hasBit_p4Mask, decide_eq_false_iff_not]

lemma pop8_p4Mask (f : Fin 8 → V) (hf : Function.Injective f) (v : V) :
    pop8 (p4Mask G f v) = ((Finset.univ.image f).filter (fun x => G.Adj v x)).card := by
  have heq : (Finset.univ.image f).filter (fun x => G.Adj v x) =
      (Finset.univ.filter (fun i : Fin 8 => G.Adj v (f i))).image f := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a, rfl⟩, hadj⟩; exact ⟨a, hadj, rfl⟩
    · rintro ⟨a, hadj, rfl⟩; exact ⟨⟨a, rfl⟩, hadj⟩
  rw [heq, Finset.card_image_of_injective _ hf]
  unfold pop8
  simp only [hasBit_p4Mask_eq_true]
  have : (Finset.univ.filter (fun i : Fin 8 => G.Adj v (f i))).card =
      ∑ i : Fin 8, if G.Adj v (f i) then 1 else 0 := by
    rw [Finset.card_filter]
  rw [this, Fin.sum_univ_eight]

def IsP4Copy (f : Fin 8 → V) : Prop :=
  Function.Injective f ∧
  (∀ i j : Fin 8, p4Opp i j = false → ¬ G.Adj (f i) (f j)) ∧
  ¬ G.Adj (f 0) (f 1) ∧ ¬ G.Adj (f 1) (f 2) ∧ ¬ G.Adj (f 2) (f 3)

private lemma card_six_of_distinct {v a b c d e : V}
    (hv : v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ d ∧ v ≠ e)
    (hab : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e)
    (hbc : b ≠ c ∧ b ≠ d ∧ b ≠ e)
    (hcd : c ≠ d ∧ c ≠ e)
    (hde : d ≠ e) :
    ({v, a, b, c, d, e} : Finset V).card = 6 := by
  simp [Finset.card_insert_of_notMem, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2,
    hab.1, hab.2.1, hab.2.2.1, hab.2.2.2,
    hbc.1, hbc.2.1, hbc.2.2, hcd.1, hcd.2, hde]

private lemma deg_le_one_of_sum_le_one {v a b c d : V}
    (hsum : (if G.Adj v a then 1 else 0) + (if G.Adj v b then 1 else 0) +
            (if G.Adj v c then 1 else 0) + (if G.Adj v d then 1 else 0) ≤ 1) :
    ∀ x ∈ ({a, b, c, d} : Finset V), ∀ y ∈ ({a, b, c, d} : Finset V),
      G.Adj v x → G.Adj v y → x = y := by
  intro x hx y hy hvx hvy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    try rfl
  all_goals
    simp only [hvx, hvy, ite_true] at hsum
    split_ifs at hsum <;> omega

theorem p4_witness_gives_six_forest {f : Fin 8 → V} (hf : IsP4Copy G f) {v : V}
    (hv_out : ∀ i : Fin 8, v ≠ f i)
    (hw : p4WitnessProp (p4Mask G f v) = true) :
    ∃ F : Finset V, F.card = 6 ∧ (G.induce (F : Set V)).IsAcyclic := by
  rcases hf with ⟨hinj, hopp, h01, h12, h23⟩
  have hne : ∀ i j : Fin 8, i ≠ j → f i ≠ f j := fun i j h => fun heq => h (hinj heq)
  unfold p4WitnessProp at hw
  simp only [Bool.or_eq_true] at hw
  rcases hw with (((((hw1 | hw2) | hw3) | hw4) | hw5) | hw6)
  ·
    refine ⟨{v, f 0, f 1, f 2, f 4, f 6}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 0, hv_out 1, hv_out 2, hv_out 4, hv_out 6⟩
        ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 4 (by decide), hne 0 6 (by decide)⟩
        ⟨hne 1 2 (by decide), hne 1 4 (by decide), hne 1 6 (by decide)⟩
        ⟨hne 2 4 (by decide), hne 2 6 (by decide)⟩
        (hne 4 6 (by decide))
    · refine isAcyclic_induce_of_p3_ext
        (hopp 0 4 (by decide)) (hopp 0 6 (by decide)) h01 (hopp 0 2 (by decide))
        (hopp 2 4 (by decide)) (hopp 2 6 (by decide)) (fun h => h12 h.symm)
        (hopp 4 6 (by decide)) ?_
      simp only [hasBit_p4Mask, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hw1
      rcases hw1 with ⟨h1, h46⟩ | ⟨⟨h1, h4⟩, h6⟩
      · exact Or.inl ⟨h1, fun ⟨h4, h6⟩ => h46.elim (fun hn => hn h4) (fun hn => hn h6)⟩
      · exact Or.inr ⟨h1, h4, h6⟩
  ·
    refine ⟨{v, f 1, f 2, f 3, f 5, f 7}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 1, hv_out 2, hv_out 3, hv_out 5, hv_out 7⟩
        ⟨hne 1 2 (by decide), hne 1 3 (by decide), hne 1 5 (by decide), hne 1 7 (by decide)⟩
        ⟨hne 2 3 (by decide), hne 2 5 (by decide), hne 2 7 (by decide)⟩
        ⟨hne 3 5 (by decide), hne 3 7 (by decide)⟩
        (hne 5 7 (by decide))
    · refine isAcyclic_induce_of_p3_ext
        (hopp 1 5 (by decide)) (hopp 1 7 (by decide)) h12 (hopp 1 3 (by decide))
        (hopp 3 5 (by decide)) (hopp 3 7 (by decide)) (fun h => h23 h.symm)
        (hopp 5 7 (by decide)) ?_
      simp only [hasBit_p4Mask, Bool.and_eq_true, Bool.and_eq_false_iff, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq] at hw2
      rcases hw2 with ⟨h2, h57⟩ | ⟨⟨h2, h5⟩, h7⟩
      · exact Or.inl ⟨h2, fun ⟨h5, h7⟩ => h57.elim (fun hn => hn h5) (fun hn => hn h7)⟩
      · exact Or.inr ⟨h2, h5, h7⟩
  ·
    refine ⟨{v, f 0, f 3, f 4, f 1, f 2}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 0, hv_out 3, hv_out 4, hv_out 1, hv_out 2⟩
        ⟨hne 0 3 (by decide), hne 0 4 (by decide), hne 0 1 (by decide), hne 0 2 (by decide)⟩
        ⟨hne 3 4 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)⟩
        ⟨hne 4 1 (by decide), hne 4 2 (by decide)⟩
        (hne 1 2 (by decide))
    · refine isAcyclic_induce_of_p4_ext
        (hopp 0 4 (by decide)) h01 (hopp 3 1 (by decide))
        (hopp 2 0 (by decide)) h23 (hopp 2 4 (by decide)) (fun h => h12 h.symm) ?_
      simp only [decide_eq_true_eq, hasBit_p4Mask] at hw3
      exact deg_le_one_of_sum_le_one G (by simpa only [decide_eq_true_eq] using hw3)
  ·
    refine ⟨{v, f 3, f 0, f 5, f 2, f 1}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 3, hv_out 0, hv_out 5, hv_out 2, hv_out 1⟩
        ⟨hne 3 0 (by decide), hne 3 5 (by decide), hne 3 2 (by decide), hne 3 1 (by decide)⟩
        ⟨hne 0 5 (by decide), hne 0 2 (by decide), hne 0 1 (by decide)⟩
        ⟨hne 5 2 (by decide), hne 5 1 (by decide)⟩
        (hne 2 1 (by decide))
    · refine isAcyclic_induce_of_p4_ext
        (hopp 3 5 (by decide)) (fun h => h23 h.symm) (hopp 0 2 (by decide))
        (hopp 1 3 (by decide)) (fun h => h01 h.symm) (hopp 1 5 (by decide)) h12 ?_
      simp only [decide_eq_true_eq, hasBit_p4Mask] at hw4
      exact deg_le_one_of_sum_le_one G (by simpa only [decide_eq_true_eq] using hw4)
  ·
    refine ⟨{v, f 0, f 3, f 6, f 1, f 2}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 0, hv_out 3, hv_out 6, hv_out 1, hv_out 2⟩
        ⟨hne 0 3 (by decide), hne 0 6 (by decide), hne 0 1 (by decide), hne 0 2 (by decide)⟩
        ⟨hne 3 6 (by decide), hne 3 1 (by decide), hne 3 2 (by decide)⟩
        ⟨hne 6 1 (by decide), hne 6 2 (by decide)⟩
        (hne 1 2 (by decide))
    · refine isAcyclic_induce_of_p4_ext
        (hopp 0 6 (by decide)) h01 (hopp 3 1 (by decide))
        (hopp 2 0 (by decide)) h23 (hopp 2 6 (by decide)) (fun h => h12 h.symm) ?_
      simp only [decide_eq_true_eq, hasBit_p4Mask] at hw5
      exact deg_le_one_of_sum_le_one G (by simpa only [decide_eq_true_eq] using hw5)
  ·
    refine ⟨{v, f 3, f 0, f 7, f 2, f 1}, ?_, ?_⟩
    · exact card_six_of_distinct
        ⟨hv_out 3, hv_out 0, hv_out 7, hv_out 2, hv_out 1⟩
        ⟨hne 3 0 (by decide), hne 3 7 (by decide), hne 3 2 (by decide), hne 3 1 (by decide)⟩
        ⟨hne 0 7 (by decide), hne 0 2 (by decide), hne 0 1 (by decide)⟩
        ⟨hne 7 2 (by decide), hne 7 1 (by decide)⟩
        (hne 2 1 (by decide))
    · refine isAcyclic_induce_of_p4_ext
        (hopp 3 7 (by decide)) (fun h => h23 h.symm) (hopp 0 2 (by decide))
        (hopp 1 3 (by decide)) (fun h => h01 h.symm) (hopp 1 7 (by decide)) h12 ?_
      simp only [decide_eq_true_eq, hasBit_p4Mask] at hw6
      exact deg_le_one_of_sum_le_one G (by simpa only [decide_eq_true_eq] using hw6)

theorem p4_ext_mask_mem_49 {f : Fin 8 → V} (hf : IsP4Copy G f)
    (hno6 : ∀ F : Finset V, F.card = 6 → ¬ (G.induce (F : Set V)).IsAcyclic)
    {v : V} (hv_out : ∀ i : Fin 8, v ≠ f i)
    (hdeg : 5 ≤ ((Finset.univ.image f).filter (fun x => G.Adj v x)).card) :
    p4Mask G f v ∈ p4Masks49 := by
  have hpop : 5 ≤ pop8 (p4Mask G f v) := by
    rw [pop8_p4Mask G f hf.1 v]; exact hdeg
  rw [p4_mask_mem_49_iff_no_witness (p4Mask_lt G f v) hpop]
  cases hw : p4WitnessProp (p4Mask G f v)
  · rfl
  · obtain ⟨F, hF6, hFa⟩ := p4_witness_gives_six_forest G hf hv_out hw
    exact absurd hFa (hno6 F hF6)

omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma p4_not_adj_of_false {f : Fin 8 → V} (hf : IsP4Copy G f)
    {x y : Fin 8} (h : p4Adj x y = false) : ¬ G.Adj (f x) (f y) := by
  rcases hf with ⟨_, hopp, h01, h12, h23⟩
  unfold p4Adj at h
  by_cases ho : p4Opp x y = false
  · exact hopp x y ho
  · simp only [ho, Bool.not_eq_false', Bool.true_and, Bool.not_eq_false'] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩)
    · exact h01
    · exact fun h' => h01 h'.symm
    · exact h12
    · exact fun h' => h12 h'.symm
    · exact h23
    · exact fun h' => h23 h'.symm

theorem p4_no_three_bad_pairs {f : Fin 8 → V} (hf : IsP4Copy G f)
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    {u1 w1 u2 w2 u3 w3 : V}
    (hdisj_u : u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3)
    (hind_u : ¬ G.Adj u1 u2 ∧ ¬ G.Adj u1 u3 ∧ ¬ G.Adj u2 u3)
    (hu_out : ∀ i : Fin 8, u1 ≠ f i ∧ u2 ≠ f i ∧ u3 ≠ f i)
    (hm1 : p4Mask G f u1 ∈ p4Masks49) (hn1 : p4Mask G f w1 ∈ p4Masks49)
    (hm2 : p4Mask G f u2 ∈ p4Masks49) (hn2 : p4Mask G f w2 ∈ p4Masks49)
    (hm3 : p4Mask G f u3 ∈ p4Masks49) (hn3 : p4Mask G f w3 ∈ p4Masks49)
    {e : Nat} (he : pop8 e ≤ 2)
    (hs1 : maskSub (p4GoodMask (p4Mask G f u1) (p4Mask G f w1)) e = true)
    (hs2 : maskSub (p4GoodMask (p4Mask G f u2) (p4Mask G f w2)) e = true)
    (hs3 : maskSub (p4GoodMask (p4Mask G f u3) (p4Mask G f w3)) e = true) :
    False := by
  have ⟨he12, he13, _, _, _, x, y, hxy, hadj_xy, hmiss1x, hmiss1y⟩ :=
    p4_hall3_common_two_misses hm1 hn1 hm2 hn2 hm3 hn3 he hs1 hs2 hs3
  have h1x : ¬ G.Adj u1 (f x) := (hasBit_p4Mask_eq_false G f u1 x).mp hmiss1x
  have h1y : ¬ G.Adj u1 (f y) := (hasBit_p4Mask_eq_false G f u1 y).mp hmiss1y
  have h2x : ¬ G.Adj u2 (f x) := (hasBit_p4Mask_eq_false G f u2 x).mp (he12 ▸ hmiss1x)
  have h2y : ¬ G.Adj u2 (f y) := (hasBit_p4Mask_eq_false G f u2 y).mp (he12 ▸ hmiss1y)
  have h3x : ¬ G.Adj u3 (f x) := (hasBit_p4Mask_eq_false G f u3 x).mp (he13 ▸ hmiss1x)
  have h3y : ¬ G.Adj u3 (f y) := (hasBit_p4Mask_eq_false G f u3 y).mp (he13 ▸ hmiss1y)
  have hfxy_ne : f x ≠ f y := fun h => hxy (hf.1 h)
  have hfxy_nadj : ¬ G.Adj (f x) (f y) := p4_not_adj_of_false G hf hadj_xy
  refine hno5_ind {u1, u2, u3, f x, f y} ?_ ?_
  · simp [Finset.card_insert_of_notMem, hdisj_u.1, hdisj_u.2.1, hdisj_u.2.2,
      (hu_out x).1, (hu_out x).2.1, (hu_out x).2.2,
      (hu_out y).1, (hu_out y).2.1, (hu_out y).2.2, hfxy_ne]
  · intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
    · exact G.loopless.irrefl _ hab
    · exact hind_u.1 hab
    · exact hind_u.2.1 hab
    · exact h1x hab
    · exact h1y hab
    · exact hind_u.1 hab.symm
    · exact G.loopless.irrefl _ hab
    · exact hind_u.2.2 hab
    · exact h2x hab
    · exact h2y hab
    · exact hind_u.2.1 hab.symm
    · exact hind_u.2.2 hab.symm
    · exact G.loopless.irrefl _ hab
    · exact h3x hab
    · exact h3y hab
    · exact h1x hab.symm
    · exact h2x hab.symm
    · exact h3x hab.symm
    · exact G.loopless.irrefl _ hab
    · exact hfxy_nadj hab
    · exact h1y hab.symm
    · exact h2y hab.symm
    · exact h3y hab.symm
    · exact hfxy_nadj hab.symm
    · exact G.loopless.irrefl _ hab

theorem p4_no_four_bad_pairs {f : Fin 8 → V} (hf : IsP4Copy G f)
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hno6 : ∀ F : Finset V, F.card = 6 → ¬ (G.induce (F : Set V)).IsAcyclic)
    {u1 w1 u2 w2 u3 w3 u4 w4 : V}
    (hdisj_u : u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4)
    (hind_u : ¬ G.Adj u1 u2 ∧ ¬ G.Adj u1 u3 ∧ ¬ G.Adj u1 u4 ∧
              ¬ G.Adj u2 u3 ∧ ¬ G.Adj u2 u4 ∧ ¬ G.Adj u3 u4)
    (hu_out : ∀ i : Fin 8, u1 ≠ f i ∧ u2 ≠ f i ∧ u3 ≠ f i ∧ u4 ≠ f i)
    (hm1 : p4Mask G f u1 ∈ p4Masks49) (hn1 : p4Mask G f w1 ∈ p4Masks49)
    (hm2 : p4Mask G f u2 ∈ p4Masks49) (hn2 : p4Mask G f w2 ∈ p4Masks49)
    (hm3 : p4Mask G f u3 ∈ p4Masks49) (hn3 : p4Mask G f w3 ∈ p4Masks49)
    (hm4 : p4Mask G f u4 ∈ p4Masks49) (hn4 : p4Mask G f w4 ∈ p4Masks49)
    {e : Nat} (he_lt : e < 256) (he : pop8 e ≤ 3)
    (hs1 : maskSub (p4GoodMask (p4Mask G f u1) (p4Mask G f w1)) e = true)
    (hs2 : maskSub (p4GoodMask (p4Mask G f u2) (p4Mask G f w2)) e = true)
    (hs3 : maskSub (p4GoodMask (p4Mask G f u3) (p4Mask G f w3)) e = true)
    (hs4 : maskSub (p4GoodMask (p4Mask G f u4) (p4Mask G f w4)) e = true) :
    False := by
  have ⟨_, _, _, _, hcase⟩ :=
    p4_hall4_miss_or_double_star hm1 hn1 hm2 hn2 hm3 hn3 hm4 hn4 he_lt he hs1 hs2 hs3 hs4
  rcases hcase with ⟨x, h1, h2, h3, h4⟩ | ⟨he1, he2, he3, he4⟩
  · have h1x : ¬ G.Adj u1 (f x) := (hasBit_p4Mask_eq_false G f u1 x).mp h1
    have h2x : ¬ G.Adj u2 (f x) := (hasBit_p4Mask_eq_false G f u2 x).mp h2
    have h3x : ¬ G.Adj u3 (f x) := (hasBit_p4Mask_eq_false G f u3 x).mp h3
    have h4x : ¬ G.Adj u4 (f x) := (hasBit_p4Mask_eq_false G f u4 x).mp h4
    refine hno5_ind {u1, u2, u3, u4, f x} ?_ ?_
    · simp [Finset.card_insert_of_notMem, hdisj_u.1, hdisj_u.2.1, hdisj_u.2.2.1,
        hdisj_u.2.2.2.1, hdisj_u.2.2.2.2.1, hdisj_u.2.2.2.2.2,
        (hu_out x).1, (hu_out x).2.1, (hu_out x).2.2.1, (hu_out x).2.2.2]
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl
      · exact G.loopless.irrefl _ hab
      · exact hind_u.1 hab
      · exact hind_u.2.1 hab
      · exact hind_u.2.2.1 hab
      · exact h1x hab
      · exact hind_u.1 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hind_u.2.2.2.1 hab
      · exact hind_u.2.2.2.2.1 hab
      · exact h2x hab
      · exact hind_u.2.1 hab.symm
      · exact hind_u.2.2.2.1 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact hind_u.2.2.2.2.2 hab
      · exact h3x hab
      · exact hind_u.2.2.1 hab.symm
      · exact hind_u.2.2.2.2.1 hab.symm
      · exact hind_u.2.2.2.2.2 hab.symm
      · exact G.loopless.irrefl _ hab
      · exact h4x hab
      · exact h1x hab.symm
      · exact h2x hab.symm
      · exact h3x hab.symm
      · exact h4x hab.symm
      · exact G.loopless.irrefl _ hab
  · have hds := p4_exc4_double_star.2
    have hno_both : ∀ v : V, p4Mask G f v ∈ p4Exc4 → ¬ (G.Adj v (f 4) ∧ G.Adj v (f 7)) := by
      intro v hv ⟨h4, h7⟩
      have hb := hds (p4Mask G f v) hv
      have b4 : hasBit (p4Mask G f v) 4 = true := (hasBit_p4Mask_eq_true G f v 4).mpr h4
      have b7 : hasBit (p4Mask G f v) 7 = true := (hasBit_p4Mask_eq_true G f v 7).mpr h7
      simp [b4, b7] at hb
    refine hno6 {u1, u2, u3, u4, f 4, f 7} ?_ ?_
    · exact card_six_of_distinct
        ⟨hdisj_u.1, hdisj_u.2.1, hdisj_u.2.2.1, (hu_out 4).1, (hu_out 7).1⟩
        ⟨hdisj_u.2.2.2.1, hdisj_u.2.2.2.2.1, (hu_out 4).2.1, (hu_out 7).2.1⟩
        ⟨hdisj_u.2.2.2.2.2, (hu_out 4).2.2.1, (hu_out 7).2.2.1⟩
        ⟨(hu_out 4).2.2.2, (hu_out 7).2.2.2⟩
        (fun h => (by decide : (4 : Fin 8) ≠ 7) (hf.1 h))
    · refine isAcyclic_double_star_six ?_ ?_
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl
        · exact G.loopless.irrefl _ hab
        · exact hind_u.1 hab
        · exact hind_u.2.1 hab
        · exact hind_u.2.2.1 hab
        · exact hind_u.1 hab.symm
        · exact G.loopless.irrefl _ hab
        · exact hind_u.2.2.2.1 hab
        · exact hind_u.2.2.2.2.1 hab
        · exact hind_u.2.1 hab.symm
        · exact hind_u.2.2.2.1 hab.symm
        · exact G.loopless.irrefl _ hab
        · exact hind_u.2.2.2.2.2 hab
        · exact hind_u.2.2.1 hab.symm
        · exact hind_u.2.2.2.2.1 hab.symm
        · exact hind_u.2.2.2.2.2 hab.symm
        · exact G.loopless.irrefl _ hab
      · intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hno_both v he1
        · exact hno_both v he2
        · exact hno_both v he3
        · exact hno_both v he4

end ForestCoverBipartiteF5P4Close

namespace ForestCoverBipartiteF5B8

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

end ForestCoverBipartiteF5B8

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

namespace ForestCoverBipartiteF5P4Ham

open ForestCoverBipartiteF5P4 ForestCoverBipartiteF5P4Graph
open ForestCoverBipartiteF5P4Close ForestCoverBipartiteF5B8

def finsetToMask (S : Finset (Fin 8)) : Nat :=
  (if (0 : Fin 8) ∈ S then 1 else 0) + (if (1 : Fin 8) ∈ S then 2 else 0) +
  (if (2 : Fin 8) ∈ S then 4 else 0) + (if (3 : Fin 8) ∈ S then 8 else 0) +
  (if (4 : Fin 8) ∈ S then 16 else 0) + (if (5 : Fin 8) ∈ S then 32 else 0) +
  (if (6 : Fin 8) ∈ S then 64 else 0) + (if (7 : Fin 8) ∈ S then 128 else 0)

lemma finsetToMask_lt (S : Finset (Fin 8)) : finsetToMask S < 256 := by
  unfold finsetToMask; split_ifs <;> omega

lemma hasBit_finsetToMask (S : Finset (Fin 8)) (i : Fin 8) :
    hasBit (finsetToMask S) i = decide (i ∈ S) := by
  have hbit : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool, ∀ j : Fin 8,
      hasBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) +
              (if b2 then 4 else 0) + (if b3 then 8 else 0) +
              (if b4 then 16 else 0) + (if b5 then 32 else 0) +
              (if b6 then 64 else 0) + (if b7 then 128 else 0)) j =
      match j.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
      | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7 j
    have hm : ∀ (m : Nat) (k : Nat), (((m >>> k) &&& 1) == 1) = decide ((m / 2 ^ k) % 2 = 1) := by
      intro m k
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      by_cases h : m / 2 ^ k % 2 = 1 <;> simp [h]
    unfold hasBit; rw [hm]
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;>
    fin_cases j <;> rfl
  unfold finsetToMask
  have hif : ∀ (p : Prop) [Decidable p] (n : Nat),
      (if p then n else 0) = (if decide p then n else 0) := fun p _ n => by
    by_cases h : p <;> simp [h]
  simp only [hif ((0 : Fin 8) ∈ S), hif ((1 : Fin 8) ∈ S), hif ((2 : Fin 8) ∈ S),
    hif ((3 : Fin 8) ∈ S), hif ((4 : Fin 8) ∈ S), hif ((5 : Fin 8) ∈ S),
    hif ((6 : Fin 8) ∈ S), hif ((7 : Fin 8) ∈ S)]
  rw [hbit]
  fin_cases i <;> rfl

lemma pop8_finsetToMask (S : Finset (Fin 8)) : pop8 (finsetToMask S) = S.card := by
  unfold pop8
  simp only [hasBit_finsetToMask, decide_eq_true_eq]
  have : S.card = ∑ i : Fin 8, if i ∈ S then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext i; simp
  rw [this, Fin.sum_univ_eight]

lemma p4GoodMask_eq_finsetToMask (m1 m2 : Nat) :
    p4GoodMask m1 m2 =
      finsetToMask (Finset.univ.filter (fun i : Fin 8 => p4GoodEdge m1 m2 i = true)) := by
  unfold p4GoodMask finsetToMask
  simp

lemma maskSub_finsetToMask_of_subset {A B : Finset (Fin 8)} (h : A ⊆ B) :
    maskSub (finsetToMask A) (finsetToMask B) = true := by
  have htb : ∀ (S : Finset (Fin 8)) (i : Fin 8),
      (finsetToMask S).testBit i.val = decide (i ∈ S) := fun S i => by
    rw [← hasBit_finsetToMask S i]
    unfold hasBit
    rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm, Nat.and_one_is_mod]
    have hmod : (finsetToMask S >>> i.val) % 2 < 2 := Nat.mod_lt _ (by omega)
    interval_cases ((finsetToMask S >>> i.val) % 2) <;> rfl
  unfold maskSub
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 8
  · let i : Fin 8 := ⟨k, hk⟩
    rw [show k = i.val from rfl, htb A i, htb B i]
    by_cases hiA : i ∈ A
    · simp [hiA, h hiA]
    · simp [hiA]
  · have h256 : 256 ≤ 2 ^ k := by
      have hle : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 8 ≤ k)
      omega
    have hA0 : (finsetToMask A).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (finsetToMask_lt A) h256)
    simp [hA0]

lemma c8_surjective : Function.Surjective c8 :=
  Finite.injective_iff_surjective.mp c8_injective

theorem p4_hamiltonian_path_of_ext_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : Fin 8 → V} (hf : IsP4Copy G f)
    (hc8_adj : ∀ i : Fin 8, G.Adj (f (c8 i)) (f (c8 (i + 1))))
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hno6 : ∀ F : Finset V, F.card = 6 → ¬ (G.induce (F : Set V)).IsAcyclic)
    (hdeg5 : ∀ v : V, (∀ i : Fin 8, v ≠ f i) →
      5 ≤ ((Finset.univ.image f).filter (fun x => G.Adj v x)).card)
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
  have hm : ∀ j : Fin k, p4Mask G f (u j) ∈ p4Masks49 := fun j =>
    p4_ext_mask_mem_49 G hf hno6 (hu_out j) (hdeg5 (u j) (hu_out j))
  have hn : ∀ j : Fin k, p4Mask G f (w j) ∈ p4Masks49 := fun j =>
    p4_ext_mask_mem_49 G hf hno6 (hw_out j) (hdeg5 (w j) (hw_out j))
  let E : Fin k → Finset (Fin 8) := fun j =>
    Finset.univ.filter (fun i : Fin 8 => p4GoodEdge (p4Mask G f (u j)) (p4Mask G f (w j)) i = true)
  have hE2 : ∀ j : Fin k, 2 ≤ (E j).card := fun j => by
    have hpop := p4_good_edges_ge_two (hm j) (hn j)
    rw [p4GoodMask_eq_finsetToMask, pop8_finsetToMask] at hpop
    exact hpop
  have hE3 : ∀ j1 j2 j3 : Fin k, j1 ≠ j2 → j1 ≠ j3 → j2 ≠ j3 →
      3 ≤ (E j1 ∪ E j2 ∪ E j3).card := by
    intro j1 j2 j3 h12 h13 h23
    by_contra hlt
    have hle2 : (E j1 ∪ E j2 ∪ E j3).card ≤ 2 := by omega
    let S := E j1 ∪ E j2 ∪ E j3
    have hsub1 : maskSub (p4GoodMask (p4Mask G f (u j1)) (p4Mask G f (w j1))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx))
    have hsub2 : maskSub (p4GoodMask (p4Mask G f (u j2)) (p4Mask G f (w j2))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hsub3 : maskSub (p4GoodMask (p4Mask G f (u j3)) (p4Mask G f (w j3))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_right _ hx)
    exact p4_no_three_bad_pairs G hf hno5_ind
      ⟨hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j2 j3 h23⟩
      ⟨hind_u j1 j2 h12, hind_u j1 j3 h13, hind_u j2 j3 h23⟩
      (fun i => ⟨hu_out j1 i, hu_out j2 i, hu_out j3 i⟩)
      (hm j1) (hn j1) (hm j2) (hn j2) (hm j3) (hn j3)
      (by rw [pop8_finsetToMask]; exact hle2) hsub1 hsub2 hsub3
  have hE4 : ∀ j1 j2 j3 j4 : Fin k,
      j1 ≠ j2 → j1 ≠ j3 → j1 ≠ j4 → j2 ≠ j3 → j2 ≠ j4 → j3 ≠ j4 →
      4 ≤ (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card := by
    intro j1 j2 j3 j4 h12 h13 h14 h23 h24 h34
    by_contra hlt
    have hle3 : (E j1 ∪ E j2 ∪ E j3 ∪ E j4).card ≤ 3 := by omega
    let S := E j1 ∪ E j2 ∪ E j3 ∪ E j4
    have hsub1 : maskSub (p4GoodMask (p4Mask G f (u j1)) (p4Mask G f (w j1))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
    have hsub2 : maskSub (p4GoodMask (p4Mask G f (u j2)) (p4Mask G f (w j2))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hx)))
    have hsub3 : maskSub (p4GoodMask (p4Mask G f (u j3)) (p4Mask G f (w j3))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx))
    have hsub4 : maskSub (p4GoodMask (p4Mask G f (u j4)) (p4Mask G f (w j4))) (finsetToMask S) = true := by
      rw [p4GoodMask_eq_finsetToMask]
      exact maskSub_finsetToMask_of_subset (by intro x hx; exact Finset.mem_union_right _ hx)
    exact p4_no_four_bad_pairs G hf hno5_ind hno6
      ⟨hu_ne j1 j2 h12, hu_ne j1 j3 h13, hu_ne j1 j4 h14, hu_ne j2 j3 h23, hu_ne j2 j4 h24, hu_ne j3 j4 h34⟩
      ⟨hind_u j1 j2 h12, hind_u j1 j3 h13, hind_u j1 j4 h14, hind_u j2 j3 h23, hind_u j2 j4 h24, hind_u j3 j4 h34⟩
      (fun i => ⟨hu_out j1 i, hu_out j2 i, hu_out j3 i, hu_out j4 i⟩)
      (hm j1) (hn j1) (hm j2) (hn j2) (hm j3) (hn j3) (hm j4) (hn j4)
      (finsetToMask_lt S) (by rw [pop8_finsetToMask]; exact hle3) hsub1 hsub2 hsub3 hsub4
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
      have hgood : p4GoodEdge (p4Mask G f (u j)) (p4Mask G f (w j)) i = true := by
        have := hσ_mem j
        rw [hj] at this
        exact (Finset.mem_filter.mp this).2
      unfold p4GoodEdge at hgood
      simp only [Bool.or_eq_true, Bool.and_eq_true, hasBit_p4Mask_eq_true] at hgood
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

end ForestCoverBipartiteF5P4Ham

end F5P4Close
