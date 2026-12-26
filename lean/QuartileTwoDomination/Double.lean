module
public import QuartileTwoDomination.M2B34Closed
public import QuartileTwoDomination.Reciprocal

@[expose] public section
open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination
open Core Hypergeom SumBridge PrefixSat M2B34Closed
namespace WrittenOnTheWall.QuartileTwoDomination.Double

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Test the smallest admissible degree list, with two copies per slot. -/
lemma packed (a h k B : ℕ) (hm : maxDegMult G = 2) (ha : lowDegCount G = a)
    (hn : Fintype.card V = a + h) (hk : 2 ≤ k) (hkh : k ≤ h)
    (hdec : (a+k) * h.choose k +
      (List.range h).foldl (fun acc i => acc + gH h k (3+i/2)) 0 < B * h.choose k) :
    gamma2 G < B := by
  let H := Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))
  have hc : H.card = h := by
    have hx := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)))
    rw [Finset.card_univ, hn] at hx
    change H.card + lowDegCount G = a + h at hx
    omega
  apply universal_hypergeom_gamma2_lt G h k a B (by omega) hkh ha hn
  have hf := sum_gH_le_range_foldl G H h k 2 3 hk (by decide) hm.le (by
    intro v hv
    have hl := (Finset.mem_sdiff.mp hv).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hl
    omega)
  rw [hc] at hf
  exact lt_of_le_of_lt (Nat.add_le_add_left hf _) hdec

/-- The nondivisible order 115, one below the saturated endpoint. -/
theorem near1 (hn : Fintype.card V = 115) (hm : maxDegMult G = 2) (ha : lowDegCount G = 1) :
    gamma2 G < 34 := by
  rcases gamma2_lt_or_prefix_sat G 114 20 2 1 7 34 (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hm.le (by omega) (by decide) with h | h
  · exact h
  · exact gamma2_lt_34_of_checkM2B34 G 1 114 19 (by decide) (by decide) (by decide)
      (by omega) ha hm.le (fun t ht => h t (Finset.mem_Ico.mpr (by
        rw [Finset.mem_Icc] at ht
        omega))) (by decide)

/-- The nondivisible order 111, one below the saturated endpoint. -/
theorem near2 (hn : Fintype.card V = 111) (hm : maxDegMult G = 2) (ha : lowDegCount G = 2) :
    gamma2 G < 34 := by
  rcases gamma2_lt_or_prefix_sat G 109 19 2 2 7 34 (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hm.le (by omega) (by decide) with h | h
  · exact h
  · exact gamma2_lt_34_of_checkM2B34 G 2 109 18 (by decide) (by decide) (by decide)
      (by omega) ha hm.le (fun t ht => h t (Finset.mem_Ico.mpr (by
        rw [Finset.mem_Icc] at ht
        omega))) (by decide)

/-- The nondivisible order 107, one below the saturated endpoint. -/
theorem near3 (hn : Fintype.card V = 107) (hm : maxDegMult G = 2) (ha : lowDegCount G = 3) :
    gamma2 G < 34 := by
  rcases gamma2_lt_or_prefix_sat G 104 19 2 3 7 34 (by decide) (by decide) (by decide)
      (by decide) (by decide) ha hm.le (by omega) (by decide) with h | h
  · exact h
  · exact gamma2_lt_34_of_checkM2B34 G 3 104 18 (by decide) (by decide) (by decide)
      (by omega) ha hm.le (fun t ht => h t (Finset.mem_Ico.mpr (by
        rw [Finset.mem_Icc] at ht
        omega))) (by decide)

theorem bound34_0 (hn : Fintype.card V ≤ 120) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 0) : gamma2 G < 34 := by
  by_cases hs : Fintype.card V < 114
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  by_cases he : Fintype.card V = 120
  · exact q17_m2_a0_n120_unconditional G he ha hm.le
  have hcert : ∀ h : ℕ, 114 ≤ h → h ≤ 119 →
      (0+20) * h.choose 20 +
        (List.range h).foldl (fun acc i => acc + gH h 20 (3+i/2)) 0 < 34 * h.choose 20 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 0 (Fintype.card V - 0) 20 34 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound34_1 (hn : Fintype.card V ≤ 116) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 1) : gamma2 G < 34 := by
  by_cases hs : Fintype.card V < 109
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  by_cases he : Fintype.card V = 116
  · exact q16_m2_a1_n116_unconditional G he ha hm.le
  by_cases he' : Fintype.card V = 115
  · exact near1 G he' hm ha
  have hcert : ∀ h : ℕ, 108 ≤ h → h ≤ 113 →
      (1+20) * h.choose 20 +
        (List.range h).foldl (fun acc i => acc + gH h 20 (3+i/2)) 0 < 34 * h.choose 20 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 1 (Fintype.card V - 1) 20 34 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound34_2 (hn : Fintype.card V ≤ 112) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 2) : gamma2 G < 34 := by
  by_cases hs : Fintype.card V < 104
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  by_cases he : Fintype.card V = 112
  · exact q15_m2_a2_n112_unconditional G he ha hm.le
  by_cases he' : Fintype.card V = 111
  · exact near2 G he' hm ha
  have hcert : ∀ h : ℕ, 102 ≤ h → h ≤ 108 →
      (2+19) * h.choose 19 +
        (List.range h).foldl (fun acc i => acc + gH h 19 (3+i/2)) 0 < 34 * h.choose 19 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 2 (Fintype.card V - 2) 19 34 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound34_3 (hn : Fintype.card V ≤ 108) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 3) : gamma2 G < 34 := by
  by_cases hs : Fintype.card V < 99
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  by_cases he : Fintype.card V = 108
  · exact q14_m2_a3_n108_unconditional G he ha hm.le
  by_cases he' : Fintype.card V = 107
  · exact near3 G he' hm ha
  have hcert : ∀ h : ℕ, 96 ≤ h → h ≤ 103 →
      (3+19) * h.choose 19 +
        (List.range h).foldl (fun acc i => acc + gH h 19 (3+i/2)) 0 < 34 * h.choose 19 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 3 (Fintype.card V - 3) 19 34 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound36_2 (hn : Fintype.card V ≤ 120) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 2) : gamma2 G < 36 := by
  by_cases hs : Fintype.card V < 116
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  have hcert : ∀ h : ℕ, 114 ≤ h → h ≤ 118 →
      (2+20) * h.choose 20 +
        (List.range h).foldl (fun acc i => acc + gH h 20 (3+i/2)) 0 < 36 * h.choose 20 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 2 (Fintype.card V - 2) 20 36 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound36_3 (hn : Fintype.card V ≤ 116) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 3) : gamma2 G < 36 := by
  by_cases hs : Fintype.card V < 111
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  have hcert : ∀ h : ℕ, 108 ≤ h → h ≤ 113 →
      (3+20) * h.choose 20 +
        (List.range h).foldl (fun acc i => acc + gH h 20 (3+i/2)) 0 < 36 * h.choose 20 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 3 (Fintype.card V - 3) 20 36 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

theorem bound36_4 (hn : Fintype.card V ≤ 112) (hm : maxDegMult G = 2)
    (ha : lowDegCount G = 4) : gamma2 G < 36 := by
  by_cases hs : Fintype.card V < 106
  · have hp := Reciprocal.universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp
    omega
  have hcert : ∀ h : ℕ, 102 ≤ h → h ≤ 108 →
      (4+19) * h.choose 19 +
        (List.range h).foldl (fun acc i => acc + gH h 19 (3+i/2)) 0 < 36 * h.choose 19 := by
    intro h hl hu
    interval_cases h <;> decide
  exact packed G 4 (Fintype.card V - 4) 19 36 hm ha (by omega) (by decide)
    (by omega) (hcert _ (by omega) (by omega))

end WrittenOnTheWall.QuartileTwoDomination.Double
