module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Reciprocal

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.P16Band

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Reciprocal

/-- Master parametric `p = 1/6` closure theorem: if `1337 * m + 324 * a < 72 * m * q + 216 * m * a`
    and `n ≤ 4 * (m * (q - 2) + a)`, then `γ₂(G) < m * (q + a)`. -/
theorem p16_gamma2_lt_of_ineq
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 2 ≤ q)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a))
    (hineq : 1337 * m + 324 * a < 72 * m * q + 216 * m * a) :
    gamma2 G < m * (q + a) := by
  have hp := universal_p1k_gamma2_bound G 6 (by decide)
  rw [hm, ha] at hp
  norm_num at hp
  have hn_mul : 36 * Fintype.card V ≤ 144 * (m * (q - 2) + a) := by omega
  have hsub : m * (q - 2) + 2 * m = m * q := by
    have : (q - 2) + 2 = q := by omega
    calc m * (q - 2) + 2 * m = m * ((q - 2) + 2) := by ring
      _ = m * q := by rw [this]
  have hstep : 216 * gamma2 G < 216 * (m * (q + a)) := by
    nlinarith [hp, hn_mul, hsub, hineq]
  omega

/-- **Unconditional closure of ALL `q ≥ 18, m ≥ 2, a ≥ 1`** (all `n ≤ 4 * (m * (q - 2) + a)`). -/
theorem q18_ge_a1_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 18 ≤ q) (hm2 : 2 ≤ m) (ha1 : 1 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 17, m ≥ 4, a ≥ 1`**. -/
theorem q17_m_ge4_a_ge1_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 17 ≤ q) (hm4 : 4 ≤ m) (ha1 : 1 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 17, m ≥ 3, a ≥ 2`**. -/
theorem q17_m_ge3_a_ge2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 17 ≤ q) (hm3 : 3 ≤ m) (ha2 : 2 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 17, m ≥ 2, a ≥ 3`**. -/
theorem q17_m_ge2_a_ge3_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 17 ≤ q) (hm2 : 2 ≤ m) (ha3 : 3 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 16, m ≥ 3, a ≥ 2`**. -/
theorem q16_m_ge3_a_ge2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 16 ≤ q) (hm3 : 3 ≤ m) (ha2 : 2 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 16, m ≥ 2, a ≥ 4`**. -/
theorem q16_m_ge2_a_ge4_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 16 ≤ q) (hm2 : 2 ≤ m) (ha4 : 4 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 15, m ≥ 4, a ≥ 2`**. -/
theorem q15_m_ge4_a_ge2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 15 ≤ q) (hm4 : 4 ≤ m) (ha2 : 2 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 15, m ≥ 3, a ≥ 3`**. -/
theorem q15_m_ge3_a_ge3_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 15 ≤ q) (hm3 : 3 ≤ m) (ha3 : 3 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

/-- **Unconditional closure of ALL `q ≥ 15, m ≥ 2, a ≥ 5`**. -/
theorem q15_m_ge2_a_ge5_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q m a : ℕ) (hq : 15 ≤ q) (hm2 : 2 ≤ m) (ha5 : 5 ≤ a)
    (hm : maxDegMult G = m) (ha : lowDegCount G = a)
    (hn : Fintype.card V ≤ 4 * (m * (q - 2) + a)) :
    gamma2 G < m * (q + a) :=
  p16_gamma2_lt_of_ineq G q m a (by omega) hm ha hn (by nlinarith)

end WrittenOnTheWall.QuartileTwoDomination.P16Band
