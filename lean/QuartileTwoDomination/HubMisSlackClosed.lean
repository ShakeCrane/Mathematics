module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Q18A0InfClosed
public import QuartileTwoDomination.HubMisParamClosed

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HubMisSlack

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Q18A0Inf
open WrittenOnTheWall.QuartileTwoDomination.HubMisParam

section SlackBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hub_mis_p34_D3_bound :
    (gamma2 G : ℚ) ≤ (17 / 50 : ℚ) * (Fintype.card V : ℚ) + (33 / 50 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (191547 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound_slack G (17 / 50) (by norm_num) (by norm_num) 3 (by omega)
    (225 / 1000) (280 / 10000) (by norm_num)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd3' => by interval_cases d; unfold gOutP; norm_num)
    (fun d e hd3 hd3' he1 he4 hed => by
      interval_cases d; interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd3' he4 hed => by
      interval_cases d; interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd4 he1 he4 => by
      by_cases h44 : d = 4 ∧ e = 4
      · rcases h44 with ⟨rfl, rfl⟩
        unfold ubS0P c1CoefP pGe2P gOutP; norm_num
      · unfold ubS0P gOutP
        have hr1 : 1 ≤ d - e := by omega
        simp only [hr1, ↓reduceIte]
        have hpow_d : (1 - (17 / 50 : ℚ)) ^ d = (33 / 50 : ℚ) * (33 / 50 : ℚ) ^ (d - 1) := by
          cases d with | zero => omega | succ k => norm_num [pow_succ']
        have hpow_r : (1 - (17 / 50 : ℚ)) ^ (d - e) = (33 / 50 : ℚ) * (33 / 50 : ℚ) ^ (d - e - 1) := by
          have hsub : (d - e - 1) + 1 = d - e := by omega
          conv_lhs => rw [show (1 - (17 / 50 : ℚ)) = 33 / 50 by norm_num, ← hsub, pow_succ']
        have hpow_rel : (33 / 50 : ℚ) ^ (d - 1) = (33 / 50 : ℚ) ^ e * (33 / 50 : ℚ) ^ (d - e - 1) := by
          rw [← pow_add]; congr 1; omega
        have hpos : (0 : ℚ) ≤ (33 / 50 : ℚ) ^ (d - e - 1) := by positivity
        have hd_cast : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
        have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
        rw [hpow_d, hpow_r, show (1 - (17 / 50 : ℚ)) = 33 / 50 by norm_num, hpow_rel, hsub_cast]
        have hlin : (33 / 50 : ℚ) * (33 / 50 : ℚ) * c1CoefP (17 / 50) 3 e +
            (33 / 50 : ℚ) * (17 / 50 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (17 / 50) 2 + 225 / 1000) ≤
            (33 / 50 : ℚ) * ((33 / 50 : ℚ) * (33 / 50 : ℚ) ^ e + (d : ℚ) * (17 / 50 : ℚ) * (33 / 50 : ℚ) ^ e) := by
          interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
    (fun d e hd4 he4 => by
      by_cases h44 : d = 4 ∧ e = 4
      · rcases h44 with ⟨rfl, rfl⟩
        unfold ubS1P pGe2P gOutP; norm_num
      · unfold ubS1P gOutP
        have hpow_d : (1 - (17 / 50 : ℚ)) ^ d = (33 / 50 : ℚ) * (33 / 50 : ℚ) ^ (d - 1) := by
          cases d with | zero => omega | succ k => norm_num [pow_succ']
        rw [hpow_d, show (1 - (17 / 50 : ℚ)) = 33 / 50 by norm_num]
        by_cases he0 : e = 0
        · subst he0; simp only [↓reduceIte]
          have hpos : (0 : ℚ) ≤ (33 / 50 : ℚ) ^ (d - 1) := by positivity
          have hd_cast : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
          nlinarith
        · simp only [he0, ↓reduceIte]
          have hpow_rel : (33 / 50 : ℚ) ^ (d - 1) = (33 / 50 : ℚ) ^ e * (33 / 50 : ℚ) ^ (d - 1 - e) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow_rel]
          have hpos : (0 : ℚ) ≤ (33 / 50 : ℚ) ^ (d - 1 - e) := by positivity
          have hd_cast : (4 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd4
          have he1 : 1 ≤ e := by omega
          have hlin : (33 / 50 : ℚ) * pGe2P (17 / 50) 2 ≤
              (33 / 50 : ℚ) * ((33 / 50 : ℚ) * (33 / 50 : ℚ) ^ e + (d : ℚ) * (17 / 50 : ℚ) * (33 / 50 : ℚ) ^ e) := by
            interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
          have hmul := mul_le_mul_of_nonneg_right hlin hpos
          linarith)
  have hC : (∑ d ∈ Finset.Icc 3 3, (gOutP (17 / 50) d - 17 / 50)) + (280 / 10000 : ℚ) +
      tailTP (17 / 50) 4 ≤ (191547 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 3 = {3} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

theorem hub_mis_p27_D4_bound :
    (gamma2 G : ℚ) ≤ (27 / 100 : ℚ) * (Fintype.card V : ℚ) + (73 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (314232 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound G (27 / 100) (by norm_num) (by norm_num) 4 (by omega) (288 / 1000)
    (fun t ht => by interval_cases t <;> unfold pGe1P pGe2P <;> norm_num)
    (fun d hd3 hd4 => by interval_cases d <;> unfold gOutP <;> norm_num)
    (fun d e hd3 hd4 he1 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS0P c1CoefP pGe2P gOutP; norm_num))
    (fun d e hd3 hd4 he4 hed => by
      interval_cases d <;> interval_cases e <;>
        first | omega | (unfold ubS1P pGe2P gOutP; norm_num))
    (fun d e hd5 he1 he4 => by
      unfold ubS0P gOutP
      have hr1 : 1 ≤ d - e := by omega
      simp only [hr1, ↓reduceIte]
      have hpow_d : (1 - (27 / 100 : ℚ)) ^ d = (73 / 100 : ℚ) * (73 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (27 / 100 : ℚ)) ^ (d - e) = (73 / 100 : ℚ) * (73 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (27 / 100 : ℚ)) = 73 / 100 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (73 / 100 : ℚ) ^ (d - 1) = (73 / 100 : ℚ) ^ e * (73 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (73 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd5
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (27 / 100 : ℚ)) = 73 / 100 by norm_num, hpow_rel, hsub_cast]
      have hlin : (73 / 100 : ℚ) * (73 / 100 : ℚ) * c1CoefP (27 / 100) 4 e +
          (73 / 100 : ℚ) * (27 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (27 / 100) 3 + 288 / 1000) ≤
          (73 / 100 : ℚ) * ((73 / 100 : ℚ) * (73 / 100 : ℚ) ^ e + (d : ℚ) * (27 / 100 : ℚ) * (73 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd5 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (27 / 100 : ℚ)) ^ d = (73 / 100 : ℚ) * (73 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (27 / 100 : ℚ)) = 73 / 100 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (73 / 100 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd5
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (73 / 100 : ℚ) ^ (d - 1) = (73 / 100 : ℚ) ^ e * (73 / 100 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (73 / 100 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (5 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd5
        have he1 : 1 ≤ e := by omega
        have hlin : (73 / 100 : ℚ) * pGe2P (27 / 100) 3 ≤
            (73 / 100 : ℚ) * ((73 / 100 : ℚ) * (73 / 100 : ℚ) ^ e + (d : ℚ) * (27 / 100 : ℚ) * (73 / 100 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 4, (gOutP (27 / 100) d - 27 / 100)) + tailTP (27 / 100) 5 ≤
      (314232 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 4 = {3, 4} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

theorem hub_mis_p25_D5_bound :
    (gamma2 G : ℚ) ≤ (1 / 4 : ℚ) * (Fintype.card V : ℚ) + (3 / 4 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (360519 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound_slack G (1 / 4) (by norm_num) (by norm_num) 5 (by omega)
    (352 / 1000) (46 / 10000) (by norm_num)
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
      have hpow_d : (1 - (1 / 4 : ℚ)) ^ d = (3 / 4 : ℚ) * (3 / 4 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (1 / 4 : ℚ)) ^ (d - e) = (3 / 4 : ℚ) * (3 / 4 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (1 / 4 : ℚ)) = 3 / 4 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (3 / 4 : ℚ) ^ (d - 1) = (3 / 4 : ℚ) ^ e * (3 / 4 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (1 / 4 : ℚ)) = 3 / 4 by norm_num, hpow_rel, hsub_cast]
      have hlin : (3 / 4 : ℚ) * (3 / 4 : ℚ) * c1CoefP (1 / 4) 5 e +
          (3 / 4 : ℚ) * (1 / 4 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (1 / 4) 4 + 352 / 1000) ≤
          (3 / 4 : ℚ) * ((3 / 4 : ℚ) * (3 / 4 : ℚ) ^ e + (d : ℚ) * (1 / 4 : ℚ) * (3 / 4 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd6 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (1 / 4 : ℚ)) ^ d = (3 / 4 : ℚ) * (3 / 4 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (1 / 4 : ℚ)) = 3 / 4 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (3 / 4 : ℚ) ^ (d - 1) = (3 / 4 : ℚ) ^ e * (3 / 4 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (3 / 4 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (6 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd6
        have he1 : 1 ≤ e := by omega
        have hlin : (3 / 4 : ℚ) * pGe2P (1 / 4) 4 ≤
            (3 / 4 : ℚ) * ((3 / 4 : ℚ) * (3 / 4 : ℚ) ^ e + (d : ℚ) * (1 / 4 : ℚ) * (3 / 4 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 5, (gOutP (1 / 4) d - 1 / 4)) + (46 / 10000 : ℚ) +
      tailTP (1 / 4) 6 ≤ (360519 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 5 = {3, 4, 5} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

theorem hub_mis_p23_D6_bound :
    (gamma2 G : ℚ) ≤ (23 / 100 : ℚ) * (Fintype.card V : ℚ) + (77 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (418263 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound_slack G (23 / 100) (by norm_num) (by norm_num) 6 (by omega)
    (437 / 1000) (106 / 10000) (by norm_num)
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
      have hpow_d : (1 - (23 / 100 : ℚ)) ^ d = (77 / 100 : ℚ) * (77 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (23 / 100 : ℚ)) ^ (d - e) = (77 / 100 : ℚ) * (77 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (23 / 100 : ℚ)) = 77 / 100 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (77 / 100 : ℚ) ^ (d - 1) = (77 / 100 : ℚ) ^ e * (77 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (77 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (23 / 100 : ℚ)) = 77 / 100 by norm_num, hpow_rel, hsub_cast]
      have hlin : (77 / 100 : ℚ) * (77 / 100 : ℚ) * c1CoefP (23 / 100) 6 e +
          (77 / 100 : ℚ) * (23 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (23 / 100) 5 + 437 / 1000) ≤
          (77 / 100 : ℚ) * ((77 / 100 : ℚ) * (77 / 100 : ℚ) ^ e + (d : ℚ) * (23 / 100 : ℚ) * (77 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd7 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (23 / 100 : ℚ)) ^ d = (77 / 100 : ℚ) * (77 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (23 / 100 : ℚ)) = 77 / 100 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (77 / 100 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (77 / 100 : ℚ) ^ (d - 1) = (77 / 100 : ℚ) ^ e * (77 / 100 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (77 / 100 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (7 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd7
        have he1 : 1 ≤ e := by omega
        have hlin : (77 / 100 : ℚ) * pGe2P (23 / 100) 5 ≤
            (77 / 100 : ℚ) * ((77 / 100 : ℚ) * (77 / 100 : ℚ) ^ e + (d : ℚ) * (23 / 100 : ℚ) * (77 / 100 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 6, (gOutP (23 / 100) d - 23 / 100)) + (106 / 10000 : ℚ) +
      tailTP (23 / 100) 7 ≤ (418263 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 6 = {3, 4, 5, 6} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

theorem hub_mis_p21_D7_bound :
    (gamma2 G : ℚ) ≤ (21 / 100 : ℚ) * (Fintype.card V : ℚ) + (79 / 100 : ℚ) * (lowDegCount G : ℚ) +
      (maxDegMult G : ℚ) * (490907 / 100000 : ℚ) := by
  have h := hub_mis_param_universal_bound_slack G (21 / 100) (by norm_num) (by norm_num) 7 (by omega)
    (483 / 1000) (172 / 10000) (by norm_num)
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
      have hpow_d : (1 - (21 / 100 : ℚ)) ^ d = (79 / 100 : ℚ) * (79 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      have hpow_r : (1 - (21 / 100 : ℚ)) ^ (d - e) = (79 / 100 : ℚ) * (79 / 100 : ℚ) ^ (d - e - 1) := by
        have hsub : (d - e - 1) + 1 = d - e := by omega
        conv_lhs => rw [show (1 - (21 / 100 : ℚ)) = 79 / 100 by norm_num, ← hsub, pow_succ']
      have hpow_rel : (79 / 100 : ℚ) ^ (d - 1) = (79 / 100 : ℚ) ^ e * (79 / 100 : ℚ) ^ (d - e - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpos : (0 : ℚ) ≤ (79 / 100 : ℚ) ^ (d - e - 1) := by positivity
      have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
      have hsub_cast : ((d - e : ℕ) : ℚ) = (d : ℚ) - (e : ℚ) := Nat.cast_sub (by omega)
      rw [hpow_d, hpow_r, show (1 - (21 / 100 : ℚ)) = 79 / 100 by norm_num, hpow_rel, hsub_cast]
      have hlin : (79 / 100 : ℚ) * (79 / 100 : ℚ) * c1CoefP (21 / 100) 7 e +
          (79 / 100 : ℚ) * (21 / 100 : ℚ) * (((d : ℚ) - (e : ℚ)) * pGe2P (21 / 100) 6 + 483 / 1000) ≤
          (79 / 100 : ℚ) * ((79 / 100 : ℚ) * (79 / 100 : ℚ) ^ e + (d : ℚ) * (21 / 100 : ℚ) * (79 / 100 : ℚ) ^ e) := by
        interval_cases e <;> unfold c1CoefP pGe2P <;> norm_num <;> linarith
      have hmul := mul_le_mul_of_nonneg_right hlin hpos
      linarith)
    (fun d e hd8 he4 => by
      unfold ubS1P gOutP
      have hpow_d : (1 - (21 / 100 : ℚ)) ^ d = (79 / 100 : ℚ) * (79 / 100 : ℚ) ^ (d - 1) := by
        cases d with | zero => omega | succ k => norm_num [pow_succ']
      rw [hpow_d, show (1 - (21 / 100 : ℚ)) = 79 / 100 by norm_num]
      by_cases he0 : e = 0
      · subst he0; simp only [↓reduceIte]
        have hpos : (0 : ℚ) ≤ (79 / 100 : ℚ) ^ (d - 1) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        nlinarith
      · simp only [he0, ↓reduceIte]
        have hpow_rel : (79 / 100 : ℚ) ^ (d - 1) = (79 / 100 : ℚ) ^ e * (79 / 100 : ℚ) ^ (d - 1 - e) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow_rel]
        have hpos : (0 : ℚ) ≤ (79 / 100 : ℚ) ^ (d - 1 - e) := by positivity
        have hd_cast : (8 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd8
        have he1 : 1 ≤ e := by omega
        have hlin : (79 / 100 : ℚ) * pGe2P (21 / 100) 6 ≤
            (79 / 100 : ℚ) * ((79 / 100 : ℚ) * (79 / 100 : ℚ) ^ e + (d : ℚ) * (21 / 100 : ℚ) * (79 / 100 : ℚ) ^ e) := by
          interval_cases e <;> unfold pGe2P <;> norm_num <;> linarith
        have hmul := mul_le_mul_of_nonneg_right hlin hpos
        linarith)
  have hC : (∑ d ∈ Finset.Icc 3 7, (gOutP (21 / 100) d - 21 / 100)) + (172 / 10000 : ℚ) +
      tailTP (21 / 100) 8 ≤ (490907 / 100000 : ℚ) := by
    have hIcc : Finset.Icc 3 7 = {3, 4, 5, 6, 7} := by decide
    rw [hIcc]; norm_num [gOutP, tailTP]
  have hm_nn : (0 : ℚ) ≤ (maxDegMult G : ℚ) := Nat.cast_nonneg _
  nlinarith

/-- Infinite families closed by `QuartileHubMisSlackClosed` (without `4 ∣ n`). -/
def inHubMisSlackInf (q m a : ℕ) : Prop :=
  (q = 4 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (4 ≤ q ∧ 3 ≤ m ∧ 4 ≤ a) ∨
  (4 ≤ q ∧ 2 ≤ m ∧ 13 ≤ a) ∨
  (4 ≤ q ∧ 2 ≤ m ∧ 19 ≤ q + a) ∨
  (q = 6 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 7 ∧ 8 ≤ m ∧ 2 ≤ a) ∨
  (q = 7 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 8 ∧ 9 ≤ m ∧ 2 ≤ a) ∨
  (q = 9 ∧ 9 ≤ m ∧ 2 ≤ a) ∨
  (q = 10 ∧ 8 ≤ m ∧ 2 ≤ a) ∨
  (q = 12 ∧ 5 ≤ m ∧ 2 ≤ a)

theorem hub_mis_slack_inf_closed
    (q m a : ℕ) (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hinf : inHubMisSlackInf q m a) :
    gamma2 G < m * (q + a) := by
  have hnQ : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q : ℚ) - 2) + (a : ℚ)) := by
    have hq2 : 2 ≤ q := by
      unfold inHubMisSlackInf at hinf
      rcases hinf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hsub : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := Nat.cast_sub hq2
    have hcast : (Fintype.card V : ℚ) ≤ 4 * ((m : ℚ) * ((q - 2 : ℕ) : ℚ) + (a : ℚ)) := by
      exact_mod_cast hn
    rwa [hsub] at hcast
  suffices hlt : (gamma2 G : ℚ) < (m : ℚ) * ((q : ℚ) + (a : ℚ)) by exact_mod_cast hlt
  unfold inHubMisSlackInf at hinf
  rcases hinf with
    ⟨rfl, hm3, ha2⟩ | ⟨hq4, hm3, ha4⟩ | ⟨hq4, hm2, ha13⟩ | ⟨hq4, hm2, hqa19⟩ |
    ⟨rfl, hm4, ha3⟩ | ⟨rfl, hm8, ha2⟩ | ⟨rfl, hm4, ha3⟩ | ⟨rfl, hm9, ha2⟩ |
    ⟨rfl, hm9, ha2⟩ | ⟨rfl, hm8, ha2⟩ | ⟨rfl, hm5, ha2⟩
  · have h := hub_mis_p34_D3_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p25_D5_bound G; rw [hm, ha] at h
    have hmQ : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm3
    have haQ : (4 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha4
    nlinarith
  · have h := hub_mis_p25_D5_bound G; rw [hm, ha] at h
    have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have haQ : (13 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha13
    nlinarith
  · have h := hub_mis_p20_D7_bound G; rw [hm, ha] at h
    have hmQ : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    have haQ : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
    have hqaQ : (19 : ℚ) ≤ (q : ℚ) + (a : ℚ) := by exact_mod_cast hqa19
    nlinarith
  · have h := hub_mis_p27_D4_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p27_D4_bound G; rw [hm, ha] at h
    have hmQ : (8 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm8
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p27_D4_bound G; rw [hm, ha] at h
    have hmQ : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm4
    have haQ : (3 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha3
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p25_D5_bound G; rw [hm, ha] at h
    have hmQ : (9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm9
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p25_D5_bound G; rw [hm, ha] at h
    have hmQ : (9 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm9
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p23_D6_bound G; rw [hm, ha] at h
    have hmQ : (8 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm8
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith
  · have h := hub_mis_p21_D7_bound G; rw [hm, ha] at h
    have hmQ : (5 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm5
    have haQ : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha2
    norm_num at hnQ ⊢; nlinarith

end SlackBounds

end WrittenOnTheWall.QuartileTwoDomination.HubMisSlack
