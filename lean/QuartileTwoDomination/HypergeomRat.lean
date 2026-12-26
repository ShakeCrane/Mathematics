module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Reciprocal
public import QuartileTwoDomination.Hypergeom

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.HypergeomRat

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Reciprocal
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom

/-- Exact ratio `C(nH - 1 - d, k) / C(nH, k)` as a simple `ℚ` recurrence. -/
def pRec (nH k : ℕ) : ℕ → ℚ
  | 0 => ((nH - k : ℕ) : ℚ) / (nH : ℚ)
  | d + 1 => pRec nH k d * (((nH - k - (d + 1) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ))

/-- Exact ratio `C(nH - 1 - d, k - 1) / C(nH, k)` as a simple `ℚ` recurrence. -/
def qRec (nH k : ℕ) : ℕ → ℚ
  | 0 => (k : ℚ) / (nH : ℚ)
  | d + 1 => qRec nH k d * (((nH - k - d : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ))

lemma choose_sub_one_eq_mul_div (n k : ℕ) (hn : 1 ≤ n) :
    (Nat.choose (n - 1) k : ℚ) = (Nat.choose n k : ℚ) * (((n - k : ℕ) : ℚ) / (n : ℚ)) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← mul_div_assoc, eq_div_iff hn0]
  have hnat : Nat.choose (n - 1) k * n = Nat.choose n k * (n - k) := by
    have h := Nat.choose_mul_succ_eq (n - 1) k
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at h
    exact h
  exact_mod_cast hnat

lemma choose_sub_one_k_sub_one_eq_mul_div (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (Nat.choose (n - 1) (k - 1) : ℚ) = (Nat.choose n k : ℚ) * ((k : ℚ) / (n : ℚ)) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  rw [← mul_div_assoc, eq_div_iff hn0]
  have hnat : Nat.choose (n - 1) (k - 1) * n = Nat.choose n k * k := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
    have heq1 : n - 1 + 1 = n := by omega
    have heq2 : k - 1 + 1 = k := by omega
    rw [heq1, heq2] at h
    linarith
  exact_mod_cast hnat

lemma pRec_eq_div_choose (nH k : ℕ) (hk : 1 ≤ k) (hk_le : k ≤ nH) :
    ∀ d : ℕ, d < nH →
      pRec nH k d = (Nat.choose (nH - 1 - d) k : ℚ) / (Nat.choose nH k : ℚ)
  | 0, hd => by
    have hcpos : (Nat.choose nH k : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos hk_le).ne'
    simp only [pRec, Nat.sub_zero]
    rw [eq_div_iff hcpos, mul_comm, ← choose_sub_one_eq_mul_div nH k (by omega)]
  | d + 1, hd => by
    have hcpos : (Nat.choose nH k : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos hk_le).ne'
    have ih := pRec_eq_div_choose nH k hk hk_le d (by omega)
    simp only [pRec]
    rw [ih, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff hcpos]
    have hstep := choose_sub_one_eq_mul_div (nH - (d + 1)) k (by omega)
    have heq1 : nH - (d + 1) - 1 = nH - 1 - (d + 1) := by omega
    have heq2 : nH - (d + 1) = nH - 1 - d := by omega
    rw [heq1, heq2] at hstep
    have hsub : nH - k - (d + 1) = nH - 1 - d - k := by omega
    rw [hsub, heq2, div_mul_cancel₀ _ hcpos, mul_div_assoc, ← hstep]

lemma qRec_eq_div_choose (nH k : ℕ) (hk : 1 ≤ k) (hk_le : k ≤ nH) :
    ∀ d : ℕ, d < nH →
      qRec nH k d = (Nat.choose (nH - 1 - d) (k - 1) : ℚ) / (Nat.choose nH k : ℚ)
  | 0, hd => by
    have hcpos : (Nat.choose nH k : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos hk_le).ne'
    simp only [qRec, Nat.sub_zero]
    rw [eq_div_iff hcpos, mul_comm, ← choose_sub_one_k_sub_one_eq_mul_div nH k (by omega) hk]
  | d + 1, hd => by
    have hcpos : (Nat.choose nH k : ℚ) ≠ 0 :=
      by exact_mod_cast (Nat.choose_pos hk_le).ne'
    have ih := qRec_eq_div_choose nH k hk hk_le d (by omega)
    simp only [qRec]
    rw [ih, div_mul_eq_mul_div, ← mul_div_assoc, eq_div_iff hcpos]
    have hstep := choose_sub_one_eq_mul_div (nH - 1 - d) (k - 1) (by omega)
    have heq1 : nH - 1 - d - 1 = nH - 1 - (d + 1) := by omega
    have heq2 : nH - 1 - d - (k - 1) = nH - k - d := by omega
    have heq3 : nH - 1 - d = nH - (d + 1) := by omega
    rw [heq1, heq2, heq3] at hstep
    rw [heq3, div_mul_cancel₀ _ hcpos, mul_div_assoc, ← hstep]

/-- Rational criterion for `gamma2 G < B` via `pRec` and `qRec`. -/
theorem hypergeom_rat_gamma2_lt
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nH k a m B : ℕ) (hk : 2 ≤ k) (hk_le : k ≤ nH)
    (ha : lowDegCount G = a) (hnH : Fintype.card V = a + nH) (hm : maxDegMult G ≤ m)
    (hrat : ((a + k : ℕ) : ℚ) +
      ∑ d ∈ Finset.Ico 3 (nH - k + 1), (m : ℚ) * (pRec nH k d + (d : ℚ) * qRec nH k d) < (B : ℚ)) :
    gamma2 G < B := by
  refine universal_hypergeom_gamma2_lt G nH k a B (by omega) hk_le ha hnH ?_
  have hsum_le := sum_gH_le_mult_sum G nH k m hk hm
  have hpos : (0 : ℚ) < (Nat.choose nH k : ℚ) := by exact_mod_cast Nat.choose_pos hk_le
  have hq :
      ((a + k : ℕ) : ℚ) * (Nat.choose nH k : ℚ) +
        (∑ d ∈ Finset.Ico 3 (nH - k + 1), (m * gH nH k d : ℕ) : ℚ) <
      (B : ℚ) * (Nat.choose nH k : ℚ) := by
    have hdiv :
        ((a + k : ℕ) : ℚ) +
          (∑ d ∈ Finset.Ico 3 (nH - k + 1), ((m * gH nH k d : ℕ) : ℚ) / (Nat.choose nH k : ℚ)) <
        (B : ℚ) := by
      have heq_sum :
          ∑ d ∈ Finset.Ico 3 (nH - k + 1), ((m * gH nH k d : ℕ) : ℚ) / (Nat.choose nH k : ℚ) =
          ∑ d ∈ Finset.Ico 3 (nH - k + 1), (m : ℚ) * (pRec nH k d + (d : ℚ) * qRec nH k d) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_lt : d < nH := by
          have := (Finset.mem_Ico.mp hd).2; omega
        rw [pRec_eq_div_choose nH k (by omega) hk_le d hd_lt,
            qRec_eq_div_choose nH k (by omega) hk_le d hd_lt]
        simp only [gH, Nat.cast_mul, Nat.cast_add]
        ring
      rw [heq_sum]
      exact hrat
    have hmul := mul_lt_mul_of_pos_right hdiv hpos
    rw [add_mul, Finset.sum_mul] at hmul
    have hcancel :
        ∑ d ∈ Finset.Ico 3 (nH - k + 1), ((m * gH nH k d : ℕ) : ℚ) / (Nat.choose nH k : ℚ) *
          (Nat.choose nH k : ℚ) =
        ∑ d ∈ Finset.Ico 3 (nH - k + 1), ((m * gH nH k d : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      exact div_mul_cancel₀ _ hpos.ne'
    rw [hcancel] at hmul
    exact_mod_cast hmul
  have hnat_lt : (a + k) * Nat.choose nH k + ∑ d ∈ Finset.Ico 3 (nH - k + 1), m * gH nH k d <
      B * Nat.choose nH k := by
    exact_mod_cast hq
  omega

/-- Fast verified `ℚ` evaluation of `∑_{d ∈ Ico 3 (nH - k + 1)} (pRec + d * qRec)` via tail recursion. -/
def gRecSum (nH k : ℕ) : ℕ → ℚ → ℚ → ℚ → ℚ
  | 0, _, _, acc => acc
  | n + 1, p, q, acc =>
    let d := nH - k - n
    let term := p + (d : ℚ) * q
    let np := p * (((nH - k - (d + 1) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ))
    let nq := q * (((nH - k - d : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ))
    gRecSum nH k n np nq (acc + term)

/-- Unconditional `p = 1/6` closure for `(q = 18, m = 2, a = 0)` whenever `n ≤ 124`. -/
theorem q18_m2_a0_of_le_124
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 124) (hm : maxDegMult G = 2) (ha : lowDegCount G = 0) :
    gamma2 G < 36 := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  omega

/-- Unconditional `p = 1/6` closure for `(q = 18, m = 3, a = 0)` whenever `n ≤ 188`. -/
theorem q18_m3_a0_of_le_188
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 188) (hm : maxDegMult G = 3) (ha : lowDegCount G = 0) :
    gamma2 G < 54 := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  omega

/-- Unconditional `p = 1/6` closure for `(q = 18, m = 4, a = 0)` whenever `n ≤ 248`. -/
theorem q18_m4_a0_of_le_248
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 248) (hm : maxDegMult G = 4) (ha : lowDegCount G = 0) :
    gamma2 G < 72 := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  omega

/-- Unconditional `p = 1/6` closure for `(q = 17, m = 2, a = 1)` whenever `n ≤ 120`. -/
theorem q17_m2_a1_of_le_120
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 120) (hm : maxDegMult G = 2) (ha : lowDegCount G = 1) :
    gamma2 G < 36 := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  omega

/-- Unconditional `p = 1/6` closure for `(q = 17, m = 2, a = 2)` whenever `n ≤ 124`. -/
theorem q17_m2_a2_of_le_124
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : Fintype.card V ≤ 124) (hm : maxDegMult G = 2) (ha : lowDegCount G = 2) :
    gamma2 G < 38 := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  omega

end WrittenOnTheWall.QuartileTwoDomination.HypergeomRat
