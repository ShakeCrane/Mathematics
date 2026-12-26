module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Q18A0InfClosed
public import QuartileTwoDomination.HubMisParamClosed

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HubMisMid

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf
open WrittenOnTheWall.QuartileTwoDomination.HubMisParam

section MidRangeBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Mid-range Config A: `(p = 6/25, D = 5, M = 9/25)`. Constant `≤ 392042 / 100000`. -/
theorem hub_mis_p24_D5_bound :
    (gamma2 G : ℚ) ≤ (6 / 25 : ℚ) * (Fintype.card V : ℚ) + (19 / 25 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (392042 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (6 / 25) (by norm_num) (by norm_num) 5 (by omega) (9 / 25)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd5 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd5 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd5 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd6 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (6 / 25 : ℚ)) ^ d = (19 / 25 : ℚ) * (19 / 25 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (6 / 25 : ℚ)) ^ (d - e) = (19 / 25 : ℚ) * (19 / 25 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (6 / 25 : ℚ)) = 19 / 25 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (19 / 25 : ℚ) ^ (d - 1) = (19 / 25 : ℚ) ^ e * (19 / 25 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (19 / 25 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (6 / 25 : ℚ)) = 19 / 25 by norm_num, hpow_rel, hsub_cast]
      have hlin : (19 / 25 : ℚ) * (19 / 25 : ℚ) * c1CoefP (6 / 25) 5 e +
          (19 / 25 : ℚ) * (6 / 25 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (6 / 25) 4 + 9 / 25) ≤
          (19 / 25 : ℚ) * ((19 / 25 : ℚ) * (19 / 25 : ℚ) ^ e + (d : ℚ) * (6 / 25 : ℚ) * (19 / 25 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd6 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (6 / 25 : ℚ)) ^ d = (19 / 25 : ℚ) * (19 / 25 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (6 / 25 : ℚ)) = 19 / 25 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (19 / 25 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (19 / 25 : ℚ) ^ (d - 1) = (19 / 25 : ℚ) ^ e * (19 / 25 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (19 / 25 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
        have he1 : 1 ≤ e := by omega
        have hlin : (19 / 25 : ℚ) * pGe2P (6 / 25) 4 ≤
            (19 / 25 : ℚ) * ((19 / 25 : ℚ) * (19 / 25 : ℚ) ^ e + (d : ℚ) * (6 / 25 : ℚ) * (19 / 25 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 5, (gOutP (6 / 25) d - 6 / 25)) + tailTP (6 / 25) 6 ≤
      (392042 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 5 = {3, 4, 5} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Mid-range Config B: `(p = 11/50, D = 6, M = 9/20)`. Constant `≤ 456120 / 100000`. -/
theorem hub_mis_p22_D6_bound :
    (gamma2 G : ℚ) ≤ (11 / 50 : ℚ) * (Fintype.card V : ℚ) + (39 / 50 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (456120 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (11 / 50) (by norm_num) (by norm_num) 6 (by omega) (9 / 20)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd6 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd6 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd6 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd7 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (11 / 50 : ℚ)) ^ d = (39 / 50 : ℚ) * (39 / 50 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (11 / 50 : ℚ)) ^ (d - e) = (39 / 50 : ℚ) * (39 / 50 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (11 / 50 : ℚ)) = 39 / 50 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (39 / 50 : ℚ) ^ (d - 1) = (39 / 50 : ℚ) ^ e * (39 / 50 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (39 / 50 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (11 / 50 : ℚ)) = 39 / 50 by norm_num, hpow_rel, hsub_cast]
      have hlin : (39 / 50 : ℚ) * (39 / 50 : ℚ) * c1CoefP (11 / 50) 6 e +
          (39 / 50 : ℚ) * (11 / 50 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (11 / 50) 5 + 9 / 20) ≤
          (39 / 50 : ℚ) * ((39 / 50 : ℚ) * (39 / 50 : ℚ) ^ e + (d : ℚ) * (11 / 50 : ℚ) * (39 / 50 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd7 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (11 / 50 : ℚ)) ^ d = (39 / 50 : ℚ) * (39 / 50 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (11 / 50 : ℚ)) = 39 / 50 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (39 / 50 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (39 / 50 : ℚ) ^ (d - 1) = (39 / 50 : ℚ) ^ e * (39 / 50 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (39 / 50 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
        have he1 : 1 ≤ e := by omega
        have hlin : (39 / 50 : ℚ) * pGe2P (11 / 50) 5 ≤
            (39 / 50 : ℚ) * ((39 / 50 : ℚ) * (39 / 50 : ℚ) ^ e + (d : ℚ) * (11 / 50 : ℚ) * (39 / 50 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 6, (gOutP (11 / 50) d - 11 / 50)) + tailTP (11 / 50) 7 ≤
      (456120 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 6 = {3, 4, 5, 6} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- High-mid Config C (with single-degree slack at `d = 8`):
    `(p = 19/100, D = 8, M = 522/1000, s = 1301/100000)`. Constant `≤ 581838 / 100000`. -/
theorem hub_mis_p19_D8_bound :
    (gamma2 G : ℚ) ≤ (19 / 100 : ℚ) * (Fintype.card V : ℚ) + (81 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (581838 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound_slack G (19 / 100) (by norm_num) (by norm_num) 8 (by omega)
    (522 / 1000) (1301 / 100000) (by norm_num)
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
      have hpow_d : (1 - (19 / 100 : ℚ)) ^ d = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (19 / 100 : ℚ)) ^ (d - e) = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (81 / 100 : ℚ) ^ (d - 1) = (81 / 100 : ℚ) ^ e * (81 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num, hpow_rel, hsub_cast]
      have hlin : (81 / 100 : ℚ) * (81 / 100 : ℚ) * c1CoefP (19 / 100) 8 e +
          (81 / 100 : ℚ) * (19 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (19 / 100) 7 + 522 / 1000) ≤
          (81 / 100 : ℚ) * ((81 / 100 : ℚ) * (81 / 100 : ℚ) ^ e + (d : ℚ) * (19 / 100 : ℚ) * (81 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd9 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (19 / 100 : ℚ)) ^ d = (81 / 100 : ℚ) * (81 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (19 / 100 : ℚ)) = 81 / 100 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (81 / 100 : ℚ) ^ (d - 1) = (81 / 100 : ℚ) ^ e * (81 / 100 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (81 / 100 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (9 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd9
        have he1 : 1 ≤ e := by omega
        have hlin : (81 / 100 : ℚ) * pGe2P (19 / 100) 7 ≤
            (81 / 100 : ℚ) * ((81 / 100 : ℚ) * (81 / 100 : ℚ) ^ e + (d : ℚ) * (19 / 100 : ℚ) * (81 / 100 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 8, (gOutP (19 / 100) d - 19 / 100)) + (1301 / 100000 : ℚ) +
      tailTP (19 / 100) 9 ≤ (581838 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 8 = {3, 4, 5, 6, 7, 8} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Mid-range infinite families closed without `4 ∣ n`. -/
def inHubMisMidInf (q m a : ℕ) : Prop :=
  (q = 8 ∧ 11 ≤ m ∧ 2 ≤ a) ∨
  (q = 8 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 9 ∧ 10 ≤ m ∧ 2 ≤ a) ∨
  (q = 9 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 10 ∧ 9 ≤ m ∧ 2 ≤ a) ∨
  (q = 10 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 11 ∧ 7 ≤ m ∧ 2 ≤ a) ∨
  (q = 11 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 12 ∧ 6 ≤ m ∧ 2 ≤ a) ∨
  (q = 12 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (q = 13 ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (q = 13 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (q = 14 ∧ 26 ≤ m ∧ 1 ≤ a) ∨
  (q = 14 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (q = 15 ∧ 6 ≤ m ∧ 1 ≤ a) ∨
  (q = 15 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (q = 16 ∧ 2 ≤ m ∧ 3 ≤ a) ∨
  (q = 17 ∧ 2 ≤ m ∧ 2 ≤ a)

theorem hub_mis_mid_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inHubMisMidInf q m a) :
    gamma2 G < m * (q + a) := by
  have hnQ : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q : ℚ) - 2) + (a : ℚ)) := by
    have hq2 : 2 ≤ q := by
      unfold inHubMisMidInf at hinf
      rcases hinf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsub : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub hq2
    have hcast : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
      exact_mod_cast hn
    rwa [hsub] at hcast
  suffices hlt : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) by exact_mod_cast hlt
  unfold inHubMisMidInf at hinf
  rcases hinf with
    ⟨rfl, hm11, ha2⟩ | ⟨rfl, hm4, ha3⟩ | ⟨rfl, hm10, ha2⟩ | ⟨rfl, hm4, ha3⟩ |
    ⟨rfl, hm9, ha2⟩ | ⟨rfl, hm4, ha3⟩ | ⟨rfl, hm7, ha2⟩ | ⟨rfl, hm4, ha3⟩ |
    ⟨rfl, hm6, ha2⟩ | ⟨rfl, hm3, ha3⟩ | ⟨rfl, hm4, ha2⟩ | ⟨rfl, hm3, ha3⟩ |
    ⟨rfl, hm26, ha1⟩ | ⟨rfl, hm3, ha2⟩ | ⟨rfl, hm6, ha1⟩ | ⟨rfl, hm3, ha2⟩ |
    ⟨rfl, hm2, ha3⟩ | ⟨rfl, hm2, ha2⟩
  · have h := hub_mis_p24_D5_bound G; rw [hm, ha] at h
    have hmQ : (11 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm11
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p24_D5_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p24_D5_bound G; rw [hm, ha] at h
    have hmQ : (10 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm10
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p24_D5_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p24_D5_bound G; rw [hm, ha] at h
    have hmQ : (9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm9
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p22_D6_bound G; rw [hm, ha] at h
    have hmQ : (7 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm7
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p22_D6_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p22_D6_bound G; rw [hm, ha] at h
    have hmQ : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (26 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm26
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (6 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm6
    have haQ : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p19_D8_bound G; rw [hm, ha] at h
    have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith

end MidRangeBounds

end WrittenOnTheWall.QuartileTwoDomination.HubMisMid
