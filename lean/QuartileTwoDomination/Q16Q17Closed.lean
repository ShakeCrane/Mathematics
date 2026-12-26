module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Reciprocal
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.HypergeomRat
public import QuartileTwoDomination.Q17Q18Closed
public import QuartileTwoDomination.P16Band

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Q16Q17Closed

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Reciprocal
open WrittenOnTheWall.QuartileTwoDomination.Q17Q18Closed
open WrittenOnTheWall.QuartileTwoDomination.P16Band

private lemma upSumGo_183_31 :
    upSumGo 183 31 3 153 0 (ceilDiv (100000000 * 152) 183) (ceilDiv (100000000 * 31) 183) 0 <
    (54 - 1 - 31) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (153 : ℕ) = 15 + 138 from rfl, upStep_add]
  have h0 : upStep 183 31 3 15 (0, ceilDiv (100000000 * 152) 183, ceilDiv (100000000 * 31) 183, 0) = (15, 4449501, 1006824, 1723801014) := by decide
  rw [h0]
  rw [show (138 : ℕ) = 15 + 123 from rfl, upStep_add]
  have h1 : upStep 183 31 3 15 (15, 4449501, 1006824, 1723801014) = (30, 175421, 44576, 2084665638) := by decide
  rw [h1]
  rw [show (123 : ℕ) = 15 + 108 from rfl, upStep_add]
  have h2 : upStep 183 31 3 15 (30, 175421, 44576, 2084665638) = (45, 4738, 1374, 2108554608) := by decide
  rw [h2]
  rw [show (108 : ℕ) = 15 + 93 from rfl, upStep_add]
  have h3 : upStep 183 31 3 15 (45, 4738, 1374, 2108554608) = (60, 81, 28, 2109485856) := by decide
  rw [h3]
  rw [show (93 : ℕ) = 15 + 78 from rfl, upStep_add]
  have h4 : upStep 183 31 3 15 (60, 81, 28, 2109485856) = (75, 3, 3, 2109511887) := by decide
  rw [h4]
  rw [show (78 : ℕ) = 15 + 63 from rfl, upStep_add]
  have h5 : upStep 183 31 3 15 (75, 3, 3, 2109511887) = (90, 2, 3, 2109523092) := by decide
  rw [h5]
  rw [show (63 : ℕ) = 15 + 48 from rfl, upStep_add]
  have h6 : upStep 183 31 3 15 (90, 2, 3, 2109523092) = (105, 2, 2, 2109532731) := by decide
  rw [h6]
  rw [show (48 : ℕ) = 15 + 33 from rfl, upStep_add]
  have h7 : upStep 183 31 3 15 (105, 2, 2, 2109532731) = (120, 2, 2, 2109542901) := by decide
  rw [h7]
  rw [show (33 : ℕ) = 15 + 18 from rfl, upStep_add]
  have h8 : upStep 183 31 3 15 (120, 2, 2, 2109542901) = (135, 1, 1, 2109549753) := by decide
  rw [h8]
  rw [show (18 : ℕ) = 15 + 3 from rfl, upStep_add]
  have h9 : upStep 183 31 3 15 (135, 1, 1, 2109549753) = (150, 1, 1, 2109556188) := by decide
  rw [h9]
  have h10 : upStep 183 31 3 3 (150, 1, 1, 2109556188) = (153, 0, 0, 2109557553) := by decide
  rw [h10]
  norm_num

private lemma upSumGo_118_20 :
    upSumGo 118 20 2 99 0 (ceilDiv (100000000 * 98) 118) (ceilDiv (100000000 * 20) 118) 0 <
    (36 - 2 - 20) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (99 : ℕ) = 15 + 84 from rfl, upStep_add]
  have h0 : upStep 118 20 2 15 (0, ceilDiv (100000000 * 98) 118, ceilDiv (100000000 * 20) 118, 0) = (15, 4070068, 980742, 1141637916) := by decide
  rw [h0]
  rw [show (84 : ℕ) = 15 + 69 from rfl, upStep_add]
  have h1 : upStep 118 20 2 15 (15, 4070068, 980742, 1141637916) = (30, 116301, 34207, 1362034742) := by decide
  rw [h1]
  rw [show (69 : ℕ) = 15 + 54 from rfl, upStep_add]
  have h2 : upStep 118 20 2 15 (30, 116301, 34207, 1362034742) = (45, 1530, 579, 1372805726) := by decide
  rw [h2]
  rw [show (54 : ℕ) = 15 + 39 from rfl, upStep_add]
  have h3 : upStep 118 20 2 15 (45, 1530, 579, 1372805726) = (60, 7, 5, 1373018118) := by decide
  rw [h3]
  rw [show (39 : ℕ) = 15 + 24 from rfl, upStep_add]
  have h4 : upStep 118 20 2 15 (60, 7, 5, 1373018118) = (75, 2, 2, 1373022948) := by decide
  rw [h4]
  rw [show (24 : ℕ) = 15 + 9 from rfl, upStep_add]
  have h5 : upStep 118 20 2 15 (75, 2, 2, 1373022948) = (90, 1, 1, 1373026214) := by decide
  rw [h5]
  have h6 : upStep 118 20 2 9 (90, 1, 1, 1373026214) = (99, 0, 0, 1373027922) := by decide
  rw [h6]
  norm_num

private lemma upSumGo_121_21 :
    upSumGo 121 21 2 101 0 (ceilDiv (100000000 * 100) 121) (ceilDiv (100000000 * 21) 121) 0 <
    (38 - 3 - 21) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (101 : ℕ) = 15 + 86 from rfl, upStep_add]
  have h0 : upStep 121 21 2 15 (0, ceilDiv (100000000 * 100) 121, ceilDiv (100000000 * 21) 121, 0) = (15, 3762061, 929452, 1113925624) := by decide
  rw [h0]
  rw [show (86 : ℕ) = 15 + 71 from rfl, upStep_add]
  have h1 : upStep 121 21 2 15 (15, 3762061, 929452, 1113925624) = (30, 100107, 30033, 1317713180) := by decide
  rw [h1]
  rw [show (71 : ℕ) = 15 + 56 from rfl, upStep_add]
  have h2 : upStep 121 21 2 15 (30, 100107, 30033, 1317713180) = (45, 1241, 475, 1327008180) := by decide
  rw [h2]
  rw [show (56 : ℕ) = 15 + 41 from rfl, upStep_add]
  have h3 : upStep 121 21 2 15 (45, 1241, 475, 1327008180) = (60, 6, 4, 1327181542) := by decide
  rw [h3]
  rw [show (41 : ℕ) = 15 + 26 from rfl, upStep_add]
  have h4 : upStep 121 21 2 15 (60, 6, 4, 1327181542) = (75, 2, 2, 1327185998) := by decide
  rw [h4]
  rw [show (26 : ℕ) = 15 + 11 from rfl, upStep_add]
  have h5 : upStep 121 21 2 15 (75, 2, 2, 1327185998) = (90, 1, 1, 1327189426) := by decide
  rw [h5]
  have h6 : upStep 121 21 2 11 (90, 1, 1, 1327189426) = (101, 0, 0, 1327191536) := by decide
  rw [h6]
  norm_num

private lemma upSumGo_114_19 :
    upSumGo 114 19 2 96 0 (ceilDiv (100000000 * 95) 114) (ceilDiv (100000000 * 19) 114) 0 <
    (36 - 2 - 19) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (96 : ℕ) = 15 + 81 from rfl, upStep_add]
  have h0 : upStep 114 19 2 15 (0, ceilDiv (100000000 * 95) 114, ceilDiv (100000000 * 19) 114, 0) = (15, 4279456, 1016372, 1160896398) := by decide
  rw [h0]
  rw [show (81 : ℕ) = 15 + 66 from rfl, upStep_add]
  have h1 : upStep 114 19 2 15 (15, 4279456, 1016372, 1160896398) = (30, 126285, 36916, 1392592498) := by decide
  rw [h1]
  rw [show (66 : ℕ) = 15 + 51 from rfl, upStep_add]
  have h2 : upStep 114 19 2 15 (30, 126285, 36916, 1392592498) = (45, 1658, 631, 1404279924) := by decide
  rw [h2]
  rw [show (51 : ℕ) = 15 + 36 from rfl, upStep_add]
  have h3 : upStep 114 19 2 15 (45, 1658, 631, 1404279924) = (60, 7, 4, 1404509368) := by decide
  rw [h3]
  rw [show (36 : ℕ) = 15 + 21 from rfl, upStep_add]
  have h4 : upStep 114 19 2 15 (60, 7, 4, 1404509368) = (75, 2, 2, 1404513832) := by decide
  rw [h4]
  rw [show (21 : ℕ) = 15 + 6 from rfl, upStep_add]
  have h5 : upStep 114 19 2 15 (75, 2, 2, 1404513832) = (90, 1, 1, 1404516780) := by decide
  rw [h5]
  have h6 : upStep 114 19 2 6 (90, 1, 1, 1404516780) = (96, 0, 0, 1404517900) := by decide
  rw [h6]
  norm_num

/-- Unconditional closure of `(q = 17, m = 3, a = 1)` for all `n ≤ 184` (`4 ∣ n`). -/
theorem q17_m3_a1_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 184)
    (hm : maxDegMult G = 3) (ha : lowDegCount G = 1) :
    gamma2 G < 54 := by
  by_cases hle : Fintype.card V ≤ 180
  · have hp := universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp; omega
  · have h184 : Fintype.card V = 184 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 183 31 1 3 54
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_183_31

/-- Unconditional closure of `(q = 16, m = 2, a = 2)` for all `n ≤ 120` (`4 ∣ n`). -/
theorem q16_m2_a2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 120)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = 2) :
    gamma2 G < 36 := by
  by_cases hle : Fintype.card V ≤ 112
  · have hp := universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp; omega
  · by_cases h116 : Fintype.card V = 116
    · exact hypergeom_nat_gamma2_lt G 100000000 114 19 2 2 36
        (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_114_19
    · have h120 : Fintype.card V = 120 := by obtain ⟨t, ht⟩ := h4; omega
      exact hypergeom_nat_gamma2_lt G 100000000 118 20 2 2 36
        (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_118_20

/-- Unconditional closure of `(q = 16, m = 2, a = 3)` for all `n ≤ 124` (`4 ∣ n`). -/
theorem q16_m2_a3_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 124)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = 3) :
    gamma2 G < 38 := by
  by_cases hle : Fintype.card V ≤ 120
  · have hp := universal_p1k_gamma2_bound G 6 (by decide)
    rw [hm, ha] at hp; omega
  · have h124 : Fintype.card V = 124 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 121 21 3 2 38
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_121_21

/-- **Unconditional closure of ALL `q ≥ 17, m ≥ 2, a ≥ 1`** (`4 ∣ n`, `n ≤ 4 * (m * (q - 2) + a)`). -/
theorem q17_all_a_ge1_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (h4 : 4 ∣ Fintype.card V) (hq : 17 ≤ q) (hm2 : 2 ≤ m) (ha1 : 1 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) := by
  by_cases hq18 : 18 ≤ q
  · exact q18_ge_a1_closed G q m a hq18 hm2 ha1 hm ha hn
  · have hq17 : q = 17 := by omega
    subst hq17
    by_cases ha3 : 3 ≤ a
    · exact q17_m_ge2_a_ge3_closed G 17 m a (by omega) hm2 ha3 hm ha hn
    · by_cases ha2 : a = 2
      · subst ha2
        by_cases hm3 : 3 ≤ m
        · exact q17_m_ge3_a_ge2_closed G 17 m 2 (by omega) hm3 (by omega) hm ha hn
        · have hm_eq2 : m = 2 := by omega
          subst hm_eq2
          exact q17_m2_a2_closed G h4 (by omega) hm ha
      · have ha_eq1 : a = 1 := by omega
        subst ha_eq1
        by_cases hm4 : 4 ≤ m
        · exact q17_m_ge4_a_ge1_closed G 17 m 1 (by omega) hm4 (by omega) hm ha hn
        · by_cases hm3 : m = 3
          · subst hm3
            exact q17_m3_a1_closed G h4 (by omega) hm ha
          · have hm_eq2 : m = 2 := by omega
            subst hm_eq2
            exact q17_m2_a1_closed G h4 (by omega) hm ha

/-- **Unconditional closure of ALL `q ≥ 16, m ≥ 2, a ≥ 2`** (`4 ∣ n`, `n ≤ 4 * (m * (q - 2) + a)`). -/
theorem q16_all_a_ge2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (h4 : 4 ∣ Fintype.card V) (hq : 16 ≤ q) (hm2 : 2 ≤ m) (ha2 : 2 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) := by
  by_cases hq17 : 17 ≤ q
  · exact q17_all_a_ge1_closed G q m a h4 hq17 hm2 (by omega) hm ha hn
  · have hq16 : q = 16 := by omega
    subst hq16
    by_cases hm3 : 3 ≤ m
    · exact q16_m_ge3_a_ge2_closed G 16 m a (by omega) hm3 ha2 hm ha hn
    · have hm_eq2 : m = 2 := by omega
      subst hm_eq2
      by_cases ha4 : 4 ≤ a
      · exact q16_m_ge2_a_ge4_closed G 16 2 a (by omega) (by omega) ha4 hm ha hn
      · by_cases ha3 : a = 3
        · subst ha3
          exact q16_m2_a3_closed G h4 (by omega) hm ha
        · have ha_eq2 : a = 2 := by omega
          subst ha_eq2
          exact q16_m2_a2_closed G h4 (by omega) hm ha

end WrittenOnTheWall.QuartileTwoDomination.Q16Q17Closed
