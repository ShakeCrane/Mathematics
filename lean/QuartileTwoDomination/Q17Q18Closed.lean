module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.HypergeomRat

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Q17Q18Closed

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.HypergeomRat

def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

private lemma div_le_ceilDiv_rat (a b : ℕ) (hb : 0 < b) :
    (a : ℚ) / (b : ℚ) ≤ (ceilDiv a b : ℚ) := by
  have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb0]
  have hnat : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
    rw [mul_comm] at hdm
    omega
  exact_mod_cast hnat

/-- Pure-`ℕ` ceiling upper bound on `S * pRec nH k d`. -/
def pUp (S nH k : ℕ) : ℕ → ℕ
  | 0 => ceilDiv (S * (nH - k)) nH
  | d + 1 => ceilDiv (pUp S nH k d * (nH - k - (d + 1))) (nH - (d + 1))

/-- Pure-`ℕ` ceiling upper bound on `S * qRec nH k d`. -/
def qUp (S nH k : ℕ) : ℕ → ℕ
  | 0 => ceilDiv (S * k) nH
  | d + 1 => ceilDiv (qUp S nH k d * (nH - k - d)) (nH - (d + 1))

lemma pRec_le_pUp (S nH k : ℕ) (hS : 0 < S) (hnH : 0 < nH) :
    ∀ d : ℕ, d < nH →
      pRec nH k d ≤ (pUp S nH k d : ℚ) / (S : ℚ)
  | 0, _ => by
    have hS0 : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
    simp only [pRec, pUp]
    rw [le_div_iff₀ hS0]
    have h := div_le_ceilDiv_rat (S * (nH - k)) nH hnH
    have heq : ((nH - k : ℕ) : ℚ) / (nH : ℚ) * (S : ℚ) = ((S * (nH - k) : ℕ) : ℚ) / (nH : ℚ) := by
      push_cast; ring
    rw [heq]; exact h
  | d + 1, hd => by
    have hS0 : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
    have hden : 0 < nH - (d + 1) := by omega
    have ih := pRec_le_pUp S nH k hS hnH d (by omega)
    have hf_nn : (0 : ℚ) ≤ (((nH - k - (d + 1) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ)) := by positivity
    simp only [pRec, pUp]
    have hstep := mul_le_mul_of_nonneg_right ih hf_nn
    refine le_trans hstep ?_
    rw [le_div_iff₀ hS0]
    have h := div_le_ceilDiv_rat (pUp S nH k d * (nH - k - (d + 1))) (nH - (d + 1)) hden
    have heq : (pUp S nH k d : ℚ) / (S : ℚ) *
        (((nH - k - (d + 1) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ)) * (S : ℚ) =
        ((pUp S nH k d * (nH - k - (d + 1)) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ) := by
      push_cast; field_simp [hS0.ne']
    rw [heq]; exact h

lemma qRec_le_qUp (S nH k : ℕ) (hS : 0 < S) (hnH : 0 < nH) :
    ∀ d : ℕ, d < nH →
      qRec nH k d ≤ (qUp S nH k d : ℚ) / (S : ℚ)
  | 0, _ => by
    have hS0 : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
    simp only [qRec, qUp]
    rw [le_div_iff₀ hS0]
    have h := div_le_ceilDiv_rat (S * k) nH hnH
    have heq : (k : ℚ) / (nH : ℚ) * (S : ℚ) = ((S * k : ℕ) : ℚ) / (nH : ℚ) := by
      push_cast; ring
    rw [heq]; exact h
  | d + 1, hd => by
    have hS0 : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
    have hden : 0 < nH - (d + 1) := by omega
    have ih := qRec_le_qUp S nH k hS hnH d (by omega)
    have hf_nn : (0 : ℚ) ≤ (((nH - k - d : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ)) := by positivity
    simp only [qRec, qUp]
    have hstep := mul_le_mul_of_nonneg_right ih hf_nn
    refine le_trans hstep ?_
    rw [le_div_iff₀ hS0]
    have h := div_le_ceilDiv_rat (qUp S nH k d * (nH - k - d)) (nH - (d + 1)) hden
    have heq : (qUp S nH k d : ℚ) / (S : ℚ) *
        (((nH - k - d : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ)) * (S : ℚ) =
        ((qUp S nH k d * (nH - k - d) : ℕ) : ℚ) / ((nH - (d + 1) : ℕ) : ℚ) := by
      push_cast; field_simp [hS0.ne']
    rw [heq]; exact h

/-- Tail-recursive `ℕ` evaluator matching `∑ d ∈ Ico 3 (nH - k + 1), m * (pUp d + d * qUp d)`. -/
def upSumGo (nH k m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | rem + 1, d, p, q, acc =>
    let nacc := if 3 ≤ d then acc + m * (p + d * q) else acc
    let den := nH - (d + 1)
    let np := ceilDiv (p * (nH - k - (d + 1))) den
    let nq := ceilDiv (q * (nH - k - d)) den
    upSumGo nH k m rem (d + 1) np nq nacc

private lemma upSumGo_eq (S nH k m : ℕ) :
    ∀ rem d acc : ℕ,
      upSumGo nH k m rem d (pUp S nH k d) (qUp S nH k d) acc =
      acc + ∑ j ∈ Finset.Ico d (d + rem), (if 3 ≤ j then m * (pUp S nH k j + j * qUp S nH k j) else 0)
  | 0, d, acc => by simp [upSumGo]
  | rem + 1, d, acc => by
    simp only [upSumGo]
    have hstep_p : ceilDiv (pUp S nH k d * (nH - k - (d + 1))) (nH - (d + 1)) = pUp S nH k (d + 1) := rfl
    have hstep_q : ceilDiv (qUp S nH k d * (nH - k - d)) (nH - (d + 1)) = qUp S nH k (d + 1) := rfl
    rw [hstep_p, hstep_q, upSumGo_eq S nH k m rem (d + 1)]
    have hico : Finset.Ico d (d + (rem + 1)) = insert d (Finset.Ico (d + 1) (d + 1 + rem)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    split_ifs <;> omega

/-- Pure-`ℕ` hypergeometric criterion: if `upSumGo` strictly beats `(B - (a + k)) * S`, then `γ₂(G) < B`. -/
theorem hypergeom_nat_gamma2_lt
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S nH k a m B : ℕ) (hS : 0 < S) (hk : 2 ≤ k) (hk_le : k ≤ nH) (hB : a + k < B)
    (ha : lowDegCount G = a) (hnH : Fintype.card V = a + nH) (hm : maxDegMult G ≤ m)
    (hcheck : upSumGo nH k m (nH - k + 1) 0 (ceilDiv (S * (nH - k)) nH) (ceilDiv (S * k) nH) 0 <
      (B - (a + k)) * S) :
    gamma2 G < B := by
  have hnH_pos : 0 < nH := by omega
  have hsum_eq := upSumGo_eq S nH k m (nH - k + 1) 0 0
  simp only [pUp, qUp, zero_add] at hsum_eq
  rw [hsum_eq] at hcheck
  have hico_eq :
      ∑ j ∈ Finset.Ico 0 (nH - k + 1), (if 3 ≤ j then m * (pUp S nH k j + j * qUp S nH k j) else 0) =
      ∑ j ∈ Finset.Ico 3 (nH - k + 1), m * (pUp S nH k j + j * qUp S nH k j) := by
    rw [← Finset.sum_filter]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [hico_eq] at hcheck
  refine hypergeom_rat_gamma2_lt G nH k a m B hk hk_le ha hnH hm ?_
  have hS0 : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  have hsum_le :
      ∑ d ∈ Finset.Ico 3 (nH - k + 1), (m : ℚ) * (pRec nH k d + (d : ℚ) * qRec nH k d) ≤
      (∑ d ∈ Finset.Ico 3 (nH - k + 1), (m * (pUp S nH k d + d * qUp S nH k d) : ℕ) : ℚ) / (S : ℚ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_lt : d < nH := by have := (Finset.mem_Ico.mp hd).2; omega
    have hp := pRec_le_pUp S nH k hS hnH_pos d hd_lt
    have hq := qRec_le_qUp S nH k hS hnH_pos d hd_lt
    have hcomb : pRec nH k d + (d : ℚ) * qRec nH k d ≤
        (pUp S nH k d : ℚ) / (S : ℚ) + (d : ℚ) * ((qUp S nH k d : ℚ) / (S : ℚ)) :=
      add_le_add hp (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg d))
    have hmul := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg m)
    refine le_trans hmul (le_of_eq ?_)
    push_cast; field_simp [hS0.ne']
  have hlt_q :
      (∑ d ∈ Finset.Ico 3 (nH - k + 1), (m * (pUp S nH k d + d * qUp S nH k d) : ℕ) : ℚ) / (S : ℚ) <
      ((B - (a + k) : ℕ) : ℚ) := by
    rw [div_lt_iff₀ hS0]
    exact_mod_cast hcheck
  have hcast : ((a + k : ℕ) : ℚ) + ((B - (a + k) : ℕ) : ℚ) = (B : ℚ) := by
    exact_mod_cast Nat.add_sub_of_le (by omega : a + k ≤ B)
  linarith

/-- Split `upSumGo` into a step-limit-friendly tuple evaluator `(next_d, next_p, next_q, next_acc)`. -/
def upStep (nH k m : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | 0, s => s
  | rem + 1, (d, p, q, acc) =>
    let nacc := if 3 ≤ d then acc + m * (p + d * q) else acc
    let den := nH - (d + 1)
    let np := ceilDiv (p * (nH - k - (d + 1))) den
    let nq := ceilDiv (q * (nH - k - d)) den
    upStep nH k m rem (d + 1, np, nq, nacc)

lemma upStep_fst4 (nH k m : ℕ) :
    ∀ rem d p q acc, (upStep nH k m rem (d, p, q, acc)).2.2.2 = upSumGo nH k m rem d p q acc
  | 0, _, _, _, _ => rfl
  | rem + 1, _d, _p, _q, _acc => upStep_fst4 nH k m rem _ _ _ _

lemma upStep_add (nH k m r1 r2 : ℕ) :
    ∀ s, upStep nH k m (r1 + r2) s = upStep nH k m r2 (upStep nH k m r1 s) := by
  induction r1 with
  | zero => intro s; simp [upStep]
  | succ r1 ih =>
    intro ⟨d, p, q, acc⟩
    simp only [Nat.succ_add, upStep]
    exact ih _

private lemma upSumGo_128_19 :
    upSumGo 128 19 2 110 0 (ceilDiv (100000000 * 109) 128) (ceilDiv (100000000 * 19) 128) 0 <
    (36 - 19) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (110 : ℕ) = 15 + 95 from rfl, upStep_add]
  have h0 : upStep 128 19 2 15 (0, ceilDiv (100000000 * 109) 128, ceilDiv (100000000 * 19) 128, 0) = (15, 6391102, 1291821, 1297776612) := by decide
  rw [h0]
  rw [show (95 : ℕ) = 15 + 80 from rfl, upStep_add]
  have h1 : upStep 128 19 2 15 (15, 6391102, 1291821, 1297776612) = (30, 318054, 76497, 1642798768) := by decide
  rw [h1]
  rw [show (80 : ℕ) = 15 + 65 from rfl, upStep_add]
  have h2 : upStep 128 19 2 15 (30, 318054, 76497, 1642798768) = (45, 8980, 2668, 1671511982) := by decide
  rw [h2]
  rw [show (65 : ℕ) = 15 + 50 from rfl, upStep_add]
  have h3 : upStep 128 19 2 15 (45, 8980, 2668, 1671511982) = (60, 112, 45, 1672692458) := by decide
  rw [h3]
  rw [show (50 : ℕ) = 15 + 35 from rfl, upStep_add]
  have h4 : upStep 128 19 2 15 (60, 112, 45, 1672692458) = (75, 2, 2, 1672715996) := by decide
  rw [h4]
  rw [show (35 : ℕ) = 15 + 20 from rfl, upStep_add]
  have h5 : upStep 128 19 2 15 (75, 2, 2, 1672715996) = (90, 1, 2, 1672720976) := by decide
  rw [h5]
  rw [show (20 : ℕ) = 15 + 5 from rfl, upStep_add]
  have h6 : upStep 128 19 2 15 (90, 1, 2, 1672720976) = (105, 1, 1, 1672724278) := by decide
  rw [h6]
  have h7 : upStep 128 19 2 5 (105, 1, 1, 1672724278) = (110, 0, 0, 1672725356) := by decide
  rw [h7]
  norm_num

private lemma upSumGo_192_30 :
    upSumGo 192 30 3 163 0 (ceilDiv (100000000 * 162) 192) (ceilDiv (100000000 * 30) 192) 0 <
    (54 - 30) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (163 : ℕ) = 15 + 148 from rfl, upStep_add]
  have h0 : upStep 192 30 3 15 (0, ceilDiv (100000000 * 162) 192, ceilDiv (100000000 * 30) 192, 0) = (15, 5834299, 1190676, 1866182562) := by decide
  rw [h0]
  rw [show (148 : ℕ) = 15 + 133 from rfl, upStep_add]
  have h1 : upStep 192 30 3 15 (15, 5834299, 1190676, 1866182562) = (30, 310381, 70543, 2338166484) := by decide
  rw [h1]
  rw [show (133 : ℕ) = 15 + 118 from rfl, upStep_add]
  have h2 : upStep 192 30 3 15 (30, 310381, 70543, 2338166484) = (45, 11998, 3077, 2379808797) := by decide
  rw [h2]
  rw [show (118 : ℕ) = 15 + 103 from rfl, upStep_add]
  have h3 : upStep 192 30 3 15 (45, 11998, 3077, 2379808797) = (60, 313, 94, 2382109698) := by decide
  rw [h3]
  rw [show (103 : ℕ) = 15 + 88 from rfl, upStep_add]
  have h4 : upStep 192 30 3 15 (60, 313, 94, 2382109698) = (75, 6, 4, 2382195201) := by decide
  rw [h4]
  rw [show (88 : ℕ) = 15 + 73 from rfl, upStep_add]
  have h5 : upStep 192 30 3 15 (75, 6, 4, 2382195201) = (90, 3, 3, 2382206649) := by decide
  rw [h5]
  rw [show (73 : ℕ) = 15 + 58 from rfl, upStep_add]
  have h6 : upStep 192 30 3 15 (90, 3, 3, 2382206649) = (105, 2, 2, 2382219870) := by decide
  rw [h6]
  rw [show (58 : ℕ) = 15 + 43 from rfl, upStep_add]
  have h7 : upStep 192 30 3 15 (105, 2, 2, 2382219870) = (120, 2, 2, 2382230040) := by decide
  rw [h7]
  rw [show (43 : ℕ) = 15 + 28 from rfl, upStep_add]
  have h8 : upStep 192 30 3 15 (120, 2, 2, 2382230040) = (135, 1, 1, 2382241149) := by decide
  rw [h8]
  rw [show (28 : ℕ) = 15 + 13 from rfl, upStep_add]
  have h9 : upStep 192 30 3 15 (135, 1, 1, 2382241149) = (150, 1, 1, 2382247584) := by decide
  rw [h9]
  have h10 : upStep 192 30 3 13 (150, 1, 1, 2382247584) = (163, 0, 0, 2382253704) := by decide
  rw [h10]
  norm_num

private lemma upSumGo_252_40 :
    upSumGo 252 40 4 213 0 (ceilDiv (100000000 * 212) 252) (ceilDiv (100000000 * 40) 252) 0 <
    (72 - 40) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (213 : ℕ) = 15 + 198 from rfl, upStep_add]
  have h0 : upStep 252 40 4 15 (0, ceilDiv (100000000 * 212) 252, ceilDiv (100000000 * 40) 252, 0) = (15, 5729287, 1163309, 2456928436) := by decide
  rw [h0]
  rw [show (198 : ℕ) = 15 + 183 from rfl, upStep_add]
  have h1 : upStep 252 40 4 15 (15, 5729287, 1163309, 2456928436) = (30, 321333, 70624, 3074478904) := by decide
  rw [h1]
  rw [show (183 : ℕ) = 15 + 168 from rfl, upStep_add]
  have h2 : upStep 252 40 4 15 (30, 321333, 70624, 3074478904) = (45, 14400, 3451, 3131644008) := by decide
  rw [h2]
  rw [show (168 : ℕ) = 15 + 153 from rfl, upStep_add]
  have h3 : upStep 252 40 4 15 (45, 14400, 3451, 3131644008) = (60, 498, 133, 3135275500) := by decide
  rw [h3]
  rw [show (153 : ℕ) = 15 + 138 from rfl, upStep_add]
  have h4 : upStep 252 40 4 15 (60, 498, 133, 3135275500) = (75, 14, 6, 3135447768) := by decide
  rw [h4]
  rw [show (138 : ℕ) = 15 + 123 from rfl, upStep_add]
  have h5 : upStep 252 40 4 15 (75, 14, 6, 3135447768) = (90, 4, 4, 3135468704) := by decide
  rw [h5]
  rw [show (123 : ℕ) = 15 + 108 from rfl, upStep_add]
  have h6 : upStep 252 40 4 15 (90, 4, 4, 3135468704) = (105, 3, 3, 3135488572) := by decide
  rw [h6]
  rw [show (108 : ℕ) = 15 + 93 from rfl, upStep_add]
  have h7 : upStep 252 40 4 15 (105, 3, 3, 3135488572) = (120, 3, 3, 3135508912) := by decide
  rw [h7]
  rw [show (93 : ℕ) = 15 + 78 from rfl, upStep_add]
  have h8 : upStep 252 40 4 15 (120, 3, 3, 3135508912) = (135, 2, 2, 3135531940) := by decide
  rw [h8]
  rw [show (78 : ℕ) = 15 + 63 from rfl, upStep_add]
  have h9 : upStep 252 40 4 15 (135, 2, 2, 3135531940) = (150, 2, 2, 3135549100) := by decide
  rw [h9]
  rw [show (63 : ℕ) = 15 + 48 from rfl, upStep_add]
  have h10 : upStep 252 40 4 15 (150, 2, 2, 3135549100) = (165, 2, 2, 3135568060) := by decide
  rw [h10]
  rw [show (48 : ℕ) = 15 + 33 from rfl, upStep_add]
  have h11 : upStep 252 40 4 15 (165, 2, 2, 3135568060) = (180, 1, 1, 3135584552) := by decide
  rw [h11]
  rw [show (33 : ℕ) = 15 + 18 from rfl, upStep_add]
  have h12 : upStep 252 40 4 15 (180, 1, 1, 3135584552) = (195, 1, 1, 3135595832) := by decide
  rw [h12]
  rw [show (18 : ℕ) = 15 + 3 from rfl, upStep_add]
  have h13 : upStep 252 40 4 15 (195, 1, 1, 3135595832) = (210, 1, 1, 3135608012) := by decide
  rw [h13]
  have h14 : upStep 252 40 4 3 (210, 1, 1, 3135608012) = (213, 0, 0, 3135610552) := by decide
  rw [h14]
  norm_num

private lemma upSumGo_256_41 :
    upSumGo 256 41 4 216 0 (ceilDiv (100000000 * 215) 256) (ceilDiv (100000000 * 41) 256) 0 <
    (72 - 41) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (216 : ℕ) = 15 + 201 from rfl, upStep_add]
  have h0 : upStep 256 41 4 15 (0, ceilDiv (100000000 * 215) 256, ceilDiv (100000000 * 41) 256, 0) = (15, 5578893, 1143675, 2436481136) := by decide
  rw [h0]
  rw [show (201 : ℕ) = 15 + 186 from rfl, upStep_add]
  have h1 : upStep 256 41 4 15 (15, 5578893, 1143675, 2436481136) = (30, 305634, 67737, 3037976036) := by decide
  rw [h1]
  rw [show (186 : ℕ) = 15 + 171 from rfl, upStep_add]
  have h2 : upStep 256 41 4 15 (30, 305634, 67737, 3037976036) = (45, 13408, 3235, 3092407688) := by decide
  rw [h2]
  rw [show (171 : ℕ) = 15 + 156 from rfl, upStep_add]
  have h3 : upStep 256 41 4 15 (45, 13408, 3235, 3092407688) = (60, 456, 122, 3095792836) := by decide
  rw [h3]
  rw [show (156 : ℕ) = 15 + 141 from rfl, upStep_add]
  have h4 : upStep 256 41 4 15 (60, 456, 122, 3095792836) = (75, 14, 6, 3095951992) := by decide
  rw [h4]
  rw [show (141 : ℕ) = 15 + 126 from rfl, upStep_add]
  have h5 : upStep 256 41 4 15 (75, 14, 6, 3095951992) = (90, 4, 4, 3095972928) := by decide
  rw [h5]
  rw [show (126 : ℕ) = 15 + 111 from rfl, upStep_add]
  have h6 : upStep 256 41 4 15 (90, 4, 4, 3095972928) = (105, 3, 3, 3095992796) := by decide
  rw [h6]
  rw [show (111 : ℕ) = 15 + 96 from rfl, upStep_add]
  have h7 : upStep 256 41 4 15 (105, 3, 3, 3095992796) = (120, 3, 3, 3096013136) := by decide
  rw [h7]
  rw [show (96 : ℕ) = 15 + 81 from rfl, upStep_add]
  have h8 : upStep 256 41 4 15 (120, 3, 3, 3096013136) = (135, 2, 3, 3096036168) := by decide
  rw [h8]
  rw [show (81 : ℕ) = 15 + 66 from rfl, upStep_add]
  have h9 : upStep 256 41 4 15 (135, 2, 3, 3096036168) = (150, 2, 2, 3096053868) := by decide
  rw [h9]
  rw [show (66 : ℕ) = 15 + 51 from rfl, upStep_add]
  have h10 : upStep 256 41 4 15 (150, 2, 2, 3096053868) = (165, 2, 2, 3096072828) := by decide
  rw [h10]
  rw [show (51 : ℕ) = 15 + 36 from rfl, upStep_add]
  have h11 : upStep 256 41 4 15 (165, 2, 2, 3096072828) = (180, 1, 1, 3096090724) := by decide
  rw [h11]
  rw [show (36 : ℕ) = 15 + 21 from rfl, upStep_add]
  have h12 : upStep 256 41 4 15 (180, 1, 1, 3096090724) = (195, 1, 1, 3096102004) := by decide
  rw [h12]
  rw [show (21 : ℕ) = 15 + 6 from rfl, upStep_add]
  have h13 : upStep 256 41 4 15 (195, 1, 1, 3096102004) = (210, 1, 1, 3096114184) := by decide
  rw [h13]
  have h14 : upStep 256 41 4 6 (210, 1, 1, 3096114184) = (216, 0, 0, 3096119304) := by decide
  rw [h14]
  norm_num

private lemma upSumGo_123_19 :
    upSumGo 123 19 2 105 0 (ceilDiv (100000000 * 104) 123) (ceilDiv (100000000 * 19) 123) 0 <
    (36 - 20) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (105 : ℕ) = 15 + 90 from rfl, upStep_add]
  have h0 : upStep 123 19 2 15 (0, ceilDiv (100000000 * 104) 123, ceilDiv (100000000 * 19) 123, 0) = (15, 5606906, 1196982, 1251375716) := by decide
  rw [h0]
  rw [show (90 : ℕ) = 15 + 75 from rfl, upStep_add]
  have h1 : upStep 123 19 2 15 (15, 5606906, 1196982, 1251375716) = (30, 235940, 60581, 1554423808) := by decide
  rw [h1]
  rw [show (75 : ℕ) = 15 + 60 from rfl, upStep_add]
  have h2 : upStep 123 19 2 15 (30, 235940, 60581, 1554423808) = (45, 5239, 1689, 1575901142) := by decide
  rw [h2]
  rw [show (60 : ℕ) = 15 + 45 from rfl, upStep_add]
  have h3 : upStep 123 19 2 15 (45, 5239, 1689, 1575901142) = (60, 46, 21, 1576601892) := by decide
  rw [h3]
  rw [show (45 : ℕ) = 15 + 30 from rfl, upStep_add]
  have h4 : upStep 123 19 2 15 (60, 46, 21, 1576601892) = (75, 2, 2, 1576613408) := by decide
  rw [h4]
  rw [show (30 : ℕ) = 15 + 15 from rfl, upStep_add]
  have h5 : upStep 123 19 2 15 (75, 2, 2, 1576613408) = (90, 1, 1, 1576617850) := by decide
  rw [h5]
  have h6 : upStep 123 19 2 15 (90, 1, 1, 1576617850) = (105, 0, 0, 1576620788) := by decide
  rw [h6]
  norm_num

private lemma upSumGo_126_18 :
    upSumGo 126 18 2 109 0 (ceilDiv (100000000 * 108) 126) (ceilDiv (100000000 * 18) 126) 0 <
    (38 - 20) * 100000000 := by
  rw [← upStep_fst4]
  rw [show (109 : ℕ) = 15 + 94 from rfl, upStep_add]
  have h0 : upStep 126 18 2 15 (0, ceilDiv (100000000 * 108) 126, ceilDiv (100000000 * 18) 126, 0) = (15, 7130252, 1380051, 1340851772) := by decide
  rw [h0]
  rw [show (94 : ℕ) = 15 + 79 from rfl, upStep_add]
  have h1 : upStep 126 18 2 15 (15, 7130252, 1380051, 1340851772) = (30, 397318, 91692, 1725415102) := by decide
  rw [h1]
  rw [show (79 : ℕ) = 15 + 64 from rfl, upStep_add]
  have h2 : upStep 126 18 2 15 (30, 397318, 91692, 1725415102) = (45, 12702, 3631, 1761102380) := by decide
  rw [h2]
  rw [show (64 : ℕ) = 15 + 49 from rfl, upStep_add]
  have h3 : upStep 126 18 2 15 (45, 12702, 3631, 1761102380) = (60, 180, 69, 1762760388) := by decide
  rw [h3]
  rw [show (49 : ℕ) = 15 + 34 from rfl, upStep_add]
  have h4 : upStep 126 18 2 15 (60, 180, 69, 1762760388) = (75, 2, 2, 1762795918) := by decide
  rw [h4]
  rw [show (34 : ℕ) = 15 + 19 from rfl, upStep_add]
  have h5 : upStep 126 18 2 15 (75, 2, 2, 1762795918) = (90, 1, 2, 1762800898) := by decide
  rw [h5]
  rw [show (19 : ℕ) = 15 + 4 from rfl, upStep_add]
  have h6 : upStep 126 18 2 15 (90, 1, 2, 1762800898) = (105, 1, 1, 1762804200) := by decide
  rw [h6]
  have h7 : upStep 126 18 2 4 (105, 1, 1, 1762804200) = (109, 0, 0, 1762805058) := by decide
  rw [h7]
  norm_num

/-- Unconditional closure of `(q = 18, m = 2, a = 0)` for all `n ≤ 128` (`4 ∣ n`). -/
theorem q18_m2_a0_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 128)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = 0) :
    gamma2 G < 36 := by
  by_cases hle : Fintype.card V ≤ 124
  · exact q18_m2_a0_of_le_124 G hle hm ha
  · have h128 : Fintype.card V = 128 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 128 19 0 2 36
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_128_19

/-- Unconditional closure of `(q = 18, m = 3, a = 0)` for all `n ≤ 192` (`4 ∣ n`). -/
theorem q18_m3_a0_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 192)
    (hm : maxDegMult G = 3) (ha : lowDegCount G = 0) :
    gamma2 G < 54 := by
  by_cases hle : Fintype.card V ≤ 188
  · exact q18_m3_a0_of_le_188 G hle hm ha
  · have h192 : Fintype.card V = 192 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 192 30 0 3 54
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_192_30

/-- Unconditional closure of `(q = 18, m = 4, a = 0)` for all `n ≤ 256` (`4 ∣ n`). -/
theorem q18_m4_a0_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 256)
    (hm : maxDegMult G = 4) (ha : lowDegCount G = 0) :
    gamma2 G < 72 := by
  by_cases hle : Fintype.card V ≤ 248
  · exact q18_m4_a0_of_le_248 G hle hm ha
  · by_cases h252 : Fintype.card V = 252
    · exact hypergeom_nat_gamma2_lt G 100000000 252 40 0 4 72
        (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_252_40
    · have h256 : Fintype.card V = 256 := by obtain ⟨t, ht⟩ := h4; omega
      exact hypergeom_nat_gamma2_lt G 100000000 256 41 0 4 72
        (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_256_41

/-- Unconditional closure of `(q = 17, m = 2, a = 1)` for all `n ≤ 124` (`4 ∣ n`). -/
theorem q17_m2_a1_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 124)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = 1) :
    gamma2 G < 36 := by
  by_cases hle : Fintype.card V ≤ 120
  · exact q17_m2_a1_of_le_120 G hle hm ha
  · have h124 : Fintype.card V = 124 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 123 19 1 2 36
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_123_19

/-- Unconditional closure of `(q = 17, m = 2, a = 2)` for all `n ≤ 128` (`4 ∣ n`). -/
theorem q17_m2_a2_closed
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h4 : 4 ∣ Fintype.card V) (hn : Fintype.card V ≤ 128)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = 2) :
    gamma2 G < 38 := by
  by_cases hle : Fintype.card V ≤ 124
  · exact q17_m2_a2_of_le_124 G hle hm ha
  · have h128 : Fintype.card V = 128 := by obtain ⟨t, ht⟩ := h4; omega
    exact hypergeom_nat_gamma2_lt G 100000000 126 18 2 2 38
      (by decide) (by decide) (by decide) (by decide) ha (by omega) (by omega) upSumGo_126_18

end WrittenOnTheWall.QuartileTwoDomination.Q17Q18Closed
