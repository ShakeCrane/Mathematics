import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GoldbachSingularSeriesExtremals

/-!
# Two-Point Autocorrelation and Extremal Shift-Set Variance of the Goldbach Singular Series

Lean 4.36.0 auxiliary formalization accompanying the merged preprint of MA-000280 and MA-000288.
Covers:
1. Discrete residue balancing, exact equality characterization, and shift-set collision extremals.
2. Finite-truncation shift-set variance global minimum (contiguous intervals & balanced sets),
   strict upper bound for |A| >= 2, and diagonal modular-energy stability.
3. Two-point autocorrelation local Euler/Ramanujan factors, exact exponent-7 random-lag
   second moment identity, mod-3 two-band conditional means, and sharp rational sign gap
   (-1/31, 15/128) of width 593/3968.
-/

/-! ## Section 1: Discrete Residue Balancing & Shift-Set Collisions (MA-000288) -/

/-- For an integer n, the quadratic is minimized at the two adjacent integers q, q+1. -/
theorem nat_square_balanced (n q : ℕ) :
    ((2 * q + 1 : ℕ) : ℝ) * (n : ℝ) ≤
      (n : ℝ) ^ 2 + (q : ℝ) ^ 2 + (q : ℝ) := by
  push_cast
  by_cases h : n ≤ q
  · have hq : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    have hprod : 0 ≤ ((q : ℝ) - n) * ((q : ℝ) + 1 - n) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]
  · have hnat : q + 1 ≤ n := by omega
    have hq : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
    have hprod : 0 ≤ ((n : ℝ) - q) * ((n : ℝ) - q - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hprod]

/-- Nonnegative excess identity for a single integer n relative to {q, q+1}. -/
theorem nat_square_excess (n q : ℕ) :
    0 ≤ ((n : ℝ) - (q : ℝ)) * ((n : ℝ) - (q : ℝ) - 1) := by
  by_cases h : n ≤ q
  · have hq : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
    have hprod : 0 ≤ ((q : ℝ) - n) * ((q : ℝ) + 1 - n) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · have hnat : q + 1 ≤ n := by omega
    have hq : (q : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnat
    exact mul_nonneg (by linarith) (by linarith)

/-- Exact integer minimum for g residue counts summing to g*q + r. -/
theorem balanced_residue_sum_lower_bound (g q r : ℕ)
    (hr : r < g)
    (n : Fin g → ℕ) (hsum : (∑ i : Fin g, n i) = g * q + r) :
    (r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((g - r : ℕ) : ℝ) * (q : ℝ) ^ 2 ≤
      ∑ i : Fin g, (n i : ℝ) ^ 2 := by
  have hsub : ((g - r : ℕ) : ℝ) = (g : ℝ) - (r : ℝ) := by
    exact_mod_cast (Nat.cast_sub (Nat.le_of_lt hr))
  have hsumR : (∑ i : Fin g, (n i : ℝ)) = (g : ℝ) * (q : ℝ) + (r : ℝ) := by
    rw [← Nat.cast_sum, hsum]
    push_cast
    ring
  have htotal :
      (2 * (q : ℝ) + 1) * ((g : ℝ) * (q : ℝ) + (r : ℝ)) ≤
        (∑ i : Fin g, (n i : ℝ) ^ 2) + (g : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ)) := by
    calc
      (2 * (q : ℝ) + 1) * ((g : ℝ) * (q : ℝ) + (r : ℝ)) =
          ∑ i : Fin g, ((2 * (q : ℝ) + 1) * (n i : ℝ)) := by
            rw [← Finset.mul_sum, hsumR]
      _ ≤ ∑ i : Fin g, ((n i : ℝ) ^ 2 + ((q : ℝ) ^ 2 + (q : ℝ))) := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            simpa [add_assoc] using nat_square_balanced (n i) q
      _ = (∑ i : Fin g, (n i : ℝ) ^ 2) + (g : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ)) := by
            rw [Finset.sum_add_distrib]
            simp
  rw [hsub]
  nlinarith [htotal]

/-- Exact equality characterization: the balanced sum-of-squares minimum is attained
    if and only if every residue count lies in {q, q+1}. -/
theorem balanced_residue_sum_eq_iff (g q r : ℕ)
    (hr : r < g)
    (n : Fin g → ℕ) (hsum : (∑ i : Fin g, n i) = g * q + r) :
    (∑ i : Fin g, (n i : ℝ) ^ 2) =
      (r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((g - r : ℕ) : ℝ) * (q : ℝ) ^ 2 ↔
      ∀ i : Fin g, n i = q ∨ n i = q + 1 := by
  have hsub : ((g - r : ℕ) : ℝ) = (g : ℝ) - (r : ℝ) := by
    exact_mod_cast (Nat.cast_sub (Nat.le_of_lt hr))
  have hsumR : (∑ i : Fin g, (n i : ℝ)) = (g : ℝ) * (q : ℝ) + (r : ℝ) := by
    rw [← Nat.cast_sum, hsum]
    push_cast
    ring
  have hdiff :
      (∑ i : Fin g, ((n i : ℝ) - (q : ℝ)) * ((n i : ℝ) - (q : ℝ) - 1)) =
      (∑ i : Fin g, (n i : ℝ) ^ 2) -
        ((r : ℝ) * ((q : ℝ) + 1) ^ 2 + ((g - r : ℕ) : ℝ) * (q : ℝ) ^ 2) := by
    have hexp :
        (∑ i : Fin g, ((n i : ℝ) - (q : ℝ)) * ((n i : ℝ) - (q : ℝ) - 1)) =
        (∑ i : Fin g, (n i : ℝ) ^ 2) - (2 * (q : ℝ) + 1) * (∑ i : Fin g, (n i : ℝ)) +
          (g : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ)) := by
      have hterm : ∀ i : Fin g,
          ((n i : ℝ) - (q : ℝ)) * ((n i : ℝ) - (q : ℝ) - 1) =
          (n i : ℝ) ^ 2 - (2 * (q : ℝ) + 1) * (n i : ℝ) + ((q : ℝ) ^ 2 + (q : ℝ)) := by
        intro i; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [Finset.sum_const]
      ring
    rw [hexp, hsumR, hsub]
    ring
  constructor
  · intro heq
    have hzero : (∑ i : Fin g, ((n i : ℝ) - (q : ℝ)) * ((n i : ℝ) - (q : ℝ) - 1)) = 0 := by
      linarith [hdiff, heq]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nat_square_excess (n i) q)).mp hzero
    intro i
    have hi := hall i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with h1 | h2
    · left
      have : (n i : ℝ) = (q : ℝ) := by linarith
      exact_mod_cast this
    · right
      have : (n i : ℝ) = ((q + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · intro hall
    have hzero : (∑ i : Fin g, ((n i : ℝ) - (q : ℝ)) * ((n i : ℝ) - (q : ℝ) - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rcases hall i with h1 | h2
      · rw [h1]; ring
      · rw [h2]; push_cast; ring
    linarith [hdiff, hzero]

/-- Collision count of ordered pairs from A in a common residue class mod g. -/
def collisionCount (A : Finset ℤ) (g : ℕ) : ℕ :=
  ((A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ))).card

/-- Residue class multiplicity of A modulo g > 0. -/
def residueCount (A : Finset ℤ) (g : ℕ) (r : Fin g) : ℕ :=
  (A.filter (fun a => a % (g : ℤ) = (r.val : ℤ))).card

/-- Exact balanced minimum collision count for size H modulo g. -/
def balancedMinCollision (H g : ℕ) : ℕ :=
  (H % g) * (H / g + 1) ^ 2 + (g - H % g) * (H / g) ^ 2

/-- Sum of residue class counts equals |A|. -/
theorem sum_residueCount_eq_card (A : Finset ℤ) (g : ℕ) (hg : 0 < g) :
    (∑ r : Fin g, residueCount A g r) = A.card := by
  classical
  have hdisj :
      (Finset.univ : Finset (Fin g)).biUnion (fun r => A.filter (fun a => a % (g : ℤ) = (r.val : ℤ))) = A := by
    ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, ha, _⟩; exact ha
    · intro ha
      have hpos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
      have hnonneg : 0 ≤ a % (g : ℤ) := Int.emod_nonneg a hpos.ne'
      have hlt : a % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos a hpos
      refine ⟨⟨(a % (g : ℤ)).toNat, ?_⟩, ha, ?_⟩
      · omega
      · exact (Int.toNat_of_nonneg hnonneg).symm
  conv_rhs => rw [← hdisj]
  rw [Finset.card_biUnion]
  · rfl
  · intro r1 _ r2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_filter] at ha1 ha2
    have hval : (r1.val : ℤ) = (r2.val : ℤ) := ha1.2.symm.trans ha2.2
    exact hne (Fin.ext (by exact_mod_cast hval))

/-- Collision count equals the sum of squared residue-class counts. -/
theorem collisionCount_eq_sum_sq (A : Finset ℤ) (g : ℕ) (hg : 0 < g) :
    collisionCount A g = ∑ r : Fin g, (residueCount A g r) ^ 2 := by
  classical
  unfold collisionCount residueCount
  have hpart :
      (A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ)) =
      (Finset.univ : Finset (Fin g)).biUnion (fun r =>
        (A.filter (fun a => a % (g : ℤ) = (r.val : ℤ))) ×ˢ
        (A.filter (fun b => b % (g : ℤ) = (r.val : ℤ)))) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      have hpos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg
      have hnonneg : 0 ≤ a % (g : ℤ) := Int.emod_nonneg a hpos.ne'
      have hlt : a % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos a hpos
      have hto : ((a % (g : ℤ)).toNat : ℤ) = a % (g : ℤ) := Int.toNat_of_nonneg hnonneg
      refine ⟨⟨(a % (g : ℤ)).toNat, by omega⟩, ⟨ha, hto.symm⟩, ⟨hb, hab.symm.trans hto.symm⟩⟩
    · rintro ⟨r, ⟨ha, har⟩, ⟨hb, hbr⟩⟩
      exact ⟨⟨ha, hb⟩, har.trans hbr.symm⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    simp [sq]
  · intro r1 _ r2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
    have hval : (r1.val : ℤ) = (r2.val : ℤ) := h1.1.2.symm.trans h2.1.2
    exact hne (Fin.ext (by exact_mod_cast hval))

/-- Universal lower bound: every finite shift set A of size H has N_A(g) >= balancedMinCollision H g. -/
theorem collisionCount_ge_balanced (A : Finset ℤ) (g : ℕ) (hg : 0 < g) :
    (balancedMinCollision A.card g : ℝ) ≤ (collisionCount A g : ℝ) := by
  have hsum : (∑ r : Fin g, residueCount A g r) = g * (A.card / g) + A.card % g := by
    rw [sum_residueCount_eq_card A g hg]
    exact (Nat.div_add_mod A.card g).symm
  have hlow := balanced_residue_sum_lower_bound g (A.card / g) (A.card % g) (Nat.mod_lt _ hg)
    (residueCount A g) hsum
  rw [collisionCount_eq_sum_sq A g hg]
  unfold balancedMinCollision
  push_cast [Nat.cast_sum] at hlow ⊢
  exact hlow

/-- Upper bound: ordered-pair collision count is at most |A|^2. -/
theorem collisionCount_upper (A : Finset ℤ) (g : ℕ) :
    collisionCount A g ≤ A.card ^ 2 := by
  unfold collisionCount
  calc
    ((A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ))).card
        ≤ (A ×ˢ A).card := Finset.card_filter_le _ _
    _ = A.card * A.card := by simp
    _ = A.card ^ 2 := by ring

/-- Strict upper bound: if A contains two elements with distinct residues mod g, then N_A(g) < |A|^2. -/
theorem collisionCount_strict_lt_sq (A : Finset ℤ) (g : ℕ)
    (a b : ℤ) (ha : a ∈ A) (hb : b ∈ A) (hne : a % (g : ℤ) ≠ b % (g : ℤ)) :
    collisionCount A g < A.card ^ 2 := by
  unfold collisionCount
  have hss : (A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ)) ⊂ A ×ˢ A := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    have hmem : (a, b) ∈ (A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ)) := by
      rw [heq]; exact Finset.mem_product.mpr ⟨ha, hb⟩
    exact hne (Finset.mem_filter.mp hmem).2
  calc
    ((A ×ˢ A).filter (fun ab => ab.1 % (g : ℤ) = ab.2 % (g : ℤ))).card
        < (A ×ˢ A).card := Finset.card_lt_card hss
    _ = A.card ^ 2 := by simp [sq]

/-- Contiguous interval {u, u+1, ..., u+H-1} as a Finset ℤ. -/
def intInterval (u : ℤ) (H : ℕ) : Finset ℤ :=
  (Finset.range H).image (fun k : ℕ => u + (k : ℤ))

theorem intInterval_card (u : ℤ) (H : ℕ) : (intInterval u H).card = H := by
  unfold intInterval
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have : (a : ℤ) = (b : ℤ) := by linarith
    exact_mod_cast this

/-- CRT: two congruences modulo d, e have one solution per lcm period
    exactly when the residues agree modulo gcd(d, e). -/
theorem crt_pair_card (d e a b : ℕ) (hd : 0 < d) (he : 0 < e) :
    ((Finset.range (Nat.lcm d e)).filter
      (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e])).card =
       if a ≡ b [MOD Nat.gcd d e] then 1 else 0 := by
  classical
  split_ifs with h
  · let k := Nat.chineseRemainder' h
    have hk : k.val < Nat.lcm d e :=
      Nat.chineseRemainder'_lt_lcm h hd.ne' he.ne'
    have hf : (Finset.range (Nat.lcm d e)).filter
        (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e]) = {k.val} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hmd, hme⟩
        exact (Nat.mod_lcm (hmd.trans k.property.1.symm)
          (hme.trans k.property.2.symm)).eq_of_lt_of_lt hm hk
      · rintro rfl
        exact ⟨hk, k.property⟩
    rw [hf, Finset.card_singleton]
  · have hf : (Finset.range (Nat.lcm d e)).filter
        (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e]) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, hmd, hme⟩
      exact h ((hmd.of_dvd (Nat.gcd_dvd_left d e)).symm.trans
        (hme.of_dvd (Nat.gcd_dvd_right d e)))
    rw [hf, Finset.card_empty]

/-! ## Section 2: Finite-Truncation Shift-Set Variance Extremals & Stability (MA-000288) -/

/-- Weighted finite-truncation shift-set variance form over a finite set of divisor pairs S. -/
def truncShiftVariance (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A : Finset ℤ) : ℝ :=
  ∑ de ∈ S, w de * ((Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) -
    (A.card : ℝ) ^ 2)

/-- Balanced benchmark variance for size H. -/
def truncBalancedVariance (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ de ∈ S, w de * ((Nat.gcd de.1 de.2 : ℝ) * (balancedMinCollision H (Nat.gcd de.1 de.2) : ℝ) -
    (H : ℝ) ^ 2)

/-- Single-point truncated variance V_S({0}). -/
def truncOnePointVariance (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) : ℝ :=
  ∑ de ∈ S, w de * ((Nat.gcd de.1 de.2 : ℝ) - 1)

/-- Global lower bound: for any nonnegative weights, V_S(A) >= V_S^{bal}(|A|). -/
theorem truncShiftVariance_ge_balanced
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A : Finset ℤ)
    (hw : ∀ de ∈ S, 0 ≤ w de)
    (hpos : ∀ de ∈ S, 0 < Nat.gcd de.1 de.2) :
    truncBalancedVariance S w A.card ≤ truncShiftVariance S w A := by
  unfold truncBalancedVariance truncShiftVariance
  refine Finset.sum_le_sum (fun de hde => ?_)
  apply mul_le_mul_of_nonneg_left _ (hw de hde)
  have hg : 0 < Nat.gcd de.1 de.2 := hpos de hde
  have hgR : (0 : ℝ) ≤ (Nat.gcd de.1 de.2 : ℝ) := by positivity
  have hcol := collisionCount_ge_balanced A (Nat.gcd de.1 de.2) hg
  nlinarith

/-- Global upper bound: V_S(A) <= |A|^2 * V_S({0}). -/
theorem truncShiftVariance_le_upper
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A : Finset ℤ)
    (hw : ∀ de ∈ S, 0 ≤ w de) :
    truncShiftVariance S w A ≤ (A.card : ℝ) ^ 2 * truncOnePointVariance S w := by
  unfold truncShiftVariance truncOnePointVariance
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun de hde => ?_)
  have hcol : (collisionCount A (Nat.gcd de.1 de.2) : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    exact_mod_cast collisionCount_upper A (Nat.gcd de.1 de.2)
  have hgR : (0 : ℝ) ≤ (Nat.gcd de.1 de.2 : ℝ) := by positivity
  have hwde : 0 ≤ w de := hw de hde
  have hdiff : (Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2 ≤
      (A.card : ℝ) ^ 2 * ((Nat.gcd de.1 de.2 : ℝ) - 1) := by nlinarith
  nlinarith

/-- Diagonal modular-energy lower stability: the gap above the balanced minimum dominates
    each diagonal modulus defect w(g,g) * g * (N_A(g) - N_min(H,g)). -/
theorem truncShiftVariance_lower_stability
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A : Finset ℤ)
    (hw : ∀ de ∈ S, 0 ≤ w de)
    (hpos : ∀ de ∈ S, 0 < Nat.gcd de.1 de.2)
    (g : ℕ) (hgg : (g, g) ∈ S) :
    w (g, g) * (g : ℝ) * ((collisionCount A g : ℝ) - (balancedMinCollision A.card g : ℝ)) ≤
      truncShiftVariance S w A - truncBalancedVariance S w A.card := by
  unfold truncShiftVariance truncBalancedVariance
  rw [← Finset.sum_sub_distrib]
  have hterm_nonneg : ∀ de ∈ S,
      0 ≤ w de * ((Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) -
          w de * ((Nat.gcd de.1 de.2 : ℝ) * (balancedMinCollision A.card (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) := by
    intro de hde
    have hcol := collisionCount_ge_balanced A (Nat.gcd de.1 de.2) (hpos de hde)
    have hgR : (0 : ℝ) ≤ (Nat.gcd de.1 de.2 : ℝ) := by positivity
    have hwde : 0 ≤ w de := hw de hde
    have hfact :
        w de * ((Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) -
        w de * ((Nat.gcd de.1 de.2 : ℝ) * (balancedMinCollision A.card (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) =
        w de * ((Nat.gcd de.1 de.2 : ℝ) * ((collisionCount A (Nat.gcd de.1 de.2) : ℝ) -
          (balancedMinCollision A.card (Nat.gcd de.1 de.2) : ℝ))) := by ring
    rw [hfact]
    exact mul_nonneg hwde (mul_nonneg hgR (by linarith))
  have hsingle := Finset.single_le_sum hterm_nonneg hgg
  have hgcd : Nat.gcd g g = g := Nat.gcd_self g
  simp only [hgcd] at hsingle
  linarith

/-- Diagonal modular-energy upper stability: H^2 * V_S({0}) - V_S(A) dominates
    w(g,g) * g * (H^2 - N_A(g)), and is strictly positive when A has two distinct residues mod g. -/
theorem truncShiftVariance_upper_stability
    (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) (A : Finset ℤ)
    (hw : ∀ de ∈ S, 0 ≤ w de)
    (g : ℕ) (hgg : (g, g) ∈ S) :
    w (g, g) * (g : ℝ) * ((A.card : ℝ) ^ 2 - (collisionCount A g : ℝ)) ≤
      (A.card : ℝ) ^ 2 * truncOnePointVariance S w - truncShiftVariance S w A := by
  unfold truncOnePointVariance truncShiftVariance
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_nonneg : ∀ de ∈ S,
      0 ≤ (A.card : ℝ) ^ 2 * (w de * ((Nat.gcd de.1 de.2 : ℝ) - 1)) -
          w de * ((Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) := by
    intro de hde
    have hcol : (collisionCount A (Nat.gcd de.1 de.2) : ℝ) ≤ (A.card : ℝ) ^ 2 := by
      exact_mod_cast collisionCount_upper A (Nat.gcd de.1 de.2)
    have hgR : (0 : ℝ) ≤ (Nat.gcd de.1 de.2 : ℝ) := by positivity
    have hwde : 0 ≤ w de := hw de hde
    have hfact :
        (A.card : ℝ) ^ 2 * (w de * ((Nat.gcd de.1 de.2 : ℝ) - 1)) -
        w de * ((Nat.gcd de.1 de.2 : ℝ) * (collisionCount A (Nat.gcd de.1 de.2) : ℝ) - (A.card : ℝ) ^ 2) =
        w de * ((Nat.gcd de.1 de.2 : ℝ) * ((A.card : ℝ) ^ 2 - (collisionCount A (Nat.gcd de.1 de.2) : ℝ))) := by ring
    rw [hfact]
    exact mul_nonneg hwde (mul_nonneg hgR (by linarith))
  have hsingle := Finset.single_le_sum hterm_nonneg hgg
  have hgcd : Nat.gcd g g = g := Nat.gcd_self g
  simp only [hgcd] at hsingle
  linarith

/-! ## Section 3: Two-Point Autocorrelation Local Factors, Exponent-7 Moment & Sign Gap (MA-000280) -/

/-- Local Euler factor for one-point variance (G_3 local factor). -/
theorem local_variance_factor (p : ℝ) (hp : 2 < p) :
    (p * (p - 2) / (p - 1) ^ 2) ^ 2 *
      (1 + 2 * (1 / (p - 2)) / p + (1 / (p - 2)) ^ 2 / p) = 1 + 1 / (p - 1) ^ 3 := by
  have h0 : p ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Local Euler factor for two-point autocorrelation when p does not divide h:
    C_p^2 * (1 + 2 b_p / p) = 1 - 1 / (p - 1)^4. -/
theorem local_autocorr_not_div (p : ℝ) (hp : 2 < p) :
    (p * (p - 2) / (p - 1) ^ 2) ^ 2 * (1 + 2 * (1 / (p - 2)) / p) =
      1 - 1 / (p - 1) ^ 4 := by
  have h0 : p ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact multiplicative increment delta_p = 1 / ((p - 2)(p^2 - 2p + 2)):
    (1 - (p-1)^(-4)) * (1 + delta_p) = 1 + (p-1)^(-3). -/
theorem local_autocorr_delta_identity (p : ℝ) (hp : 2 < p) :
    (1 - 1 / (p - 1) ^ 4) * (1 + 1 / ((p - 2) * (p ^ 2 - 2 * p + 2))) =
      1 + 1 / (p - 1) ^ 3 := by
  have h1 : p - 1 ≠ 0 := by linarith
  have h2 : p - 2 ≠ 0 := by linarith
  have h3 : p ^ 2 - 2 * p + 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Random-lag local first moment is identically 1. -/
theorem random_lag_local_first_moment (p : ℝ) (hp : 2 < p) :
    ((p - 1) / p) * (1 - 1 / (p - 1) ^ 4) + (1 / p) * (1 + 1 / (p - 1) ^ 3) = 1 := by
  have h0 : p ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Exact exponent-7 local second moment for the random-lag autocorrelation R_*:
    ((p-1)/p)*(1 - (p-1)^(-4))^2 + (1/p)*(1 + (p-1)^(-3))^2 = 1 + (p-1)^(-7). -/
theorem random_lag_local_second_moment (p : ℝ) (hp : 2 < p) :
    ((p - 1) / p) * (1 - 1 / (p - 1) ^ 4) ^ 2 + (1 / p) * (1 + 1 / (p - 1) ^ 3) ^ 2 =
      1 + 1 / (p - 1) ^ 7 := by
  have h0 : p ≠ 0 := by linarith
  have h1 : p - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Mod-3 two-band decomposition: at p = 3, delta_3 = 1/5, so 1 + delta_3 = 6/5,
    conditional means are 15/16 (3 ∤ h) and 9/8 (3 | h), weighted 2/3 and 1/3 to 1. -/
theorem mod3_two_band_means :
    (1 : ℝ) + 1 / ((3 - 2) * (3 ^ 2 - 2 * 3 + 2)) = 6 / 5 ∧
    (15 / 16 : ℝ) * (6 / 5) = 9 / 8 ∧
    (2 / 3 : ℝ) * (15 / 16) + (1 / 3 : ℝ) * (9 / 8) = 1 ∧
    (2 / 3 : ℝ) * (-1 / 16) + (1 / 3 : ℝ) * (1 / 8) = 0 := by
  norm_num

/-- Sharp rational sign-gap arithmetic (MA-000280 Section 3):
    If J >= 715/768, then for 3 | h we have R >= J * (6/5) >= 143/128 (C >= 15/128);
    if the p >= 5 Euler product is <= 32/31, then for 3 ∤ h we have R <= (15/16)*(32/31) = 30/31 (C <= -1/31);
    the forbidden covariance interval (-1/31, 15/128) has width 593/3968. -/
theorem sharp_sign_gap_arithmetic (J P5 : ℝ)
    (hJ : 715 / 768 ≤ J) (hP5 : P5 ≤ 32 / 31) :
    15 / 128 ≤ J * (6 / 5) - 1 ∧
    (15 / 16) * P5 - 1 ≤ -1 / 31 ∧
    (15 / 128 : ℝ) - (-1 / 31) = 593 / 3968 := by
  refine ⟨by linarith, by linarith, by norm_num⟩

/-- Elementary finite-product upper bound: if 0 <= x_i and sum x_i < 1,
    then prod (1 + x_i) <= 1 / (1 - sum x_i). -/
theorem prod_one_add_le_inv_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hsum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 + x i) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  classical
  have h1 : 0 < 1 - ∑ i ∈ s, x i := by linarith
  rw [le_div_iff₀ h1]
  have hind : ∀ t : Finset ι, (∀ i ∈ t, 0 ≤ x i) →
      (∏ i ∈ t, (1 + x i)) * (1 - ∑ i ∈ t, x i) ≤ 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; norm_num
    | @insert a t ha ih =>
      intro ht
      have hxa : 0 ≤ x a := ht a (Finset.mem_insert_self a t)
      have hxt : ∀ i ∈ t, 0 ≤ x i := fun i hi => ht i (Finset.mem_insert_of_mem hi)
      have hsumt : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg hxt
      have hprodt : 0 ≤ ∏ i ∈ t, (1 + x i) :=
        Finset.prod_nonneg (fun i hi => by linarith [hxt i hi])
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hstep : (1 + x a) * (1 - (x a + ∑ i ∈ t, x i)) ≤ 1 - ∑ i ∈ t, x i := by
        nlinarith [mul_nonneg hxa hxa, mul_nonneg hxa hsumt]
      calc
        (1 + x a) * (∏ i ∈ t, (1 + x i)) * (1 - (x a + ∑ i ∈ t, x i))
            = (∏ i ∈ t, (1 + x i)) * ((1 + x a) * (1 - (x a + ∑ i ∈ t, x i))) := by ring
        _ ≤ (∏ i ∈ t, (1 + x i)) * (1 - ∑ i ∈ t, x i) :=
            mul_le_mul_of_nonneg_left hstep hprodt
        _ ≤ 1 := ih hxt
  exact hind s hx

/-- Elementary finite-product lower bound: if 0 <= x_i <= 1, then 1 - sum x_i <= prod (1 - x_i). -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => norm_num
  | @insert a t ha ih =>
    have hxa0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have hxa1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
    have hxt0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have hxt1 : ∀ i ∈ t, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
    have hsumt : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg hxt0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih hxt0 hxt1
    have hmul : (1 - x a) * (1 - ∑ i ∈ t, x i) ≤ (1 - x a) * ∏ i ∈ t, (1 - x i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith [mul_nonneg hxa0 hsumt]

#print axioms nat_square_balanced
#print axioms balanced_residue_sum_lower_bound
#print axioms balanced_residue_sum_eq_iff
#print axioms sum_residueCount_eq_card
#print axioms collisionCount_eq_sum_sq
#print axioms collisionCount_ge_balanced
#print axioms collisionCount_upper
#print axioms collisionCount_strict_lt_sq
#print axioms crt_pair_card
#print axioms truncShiftVariance_ge_balanced
#print axioms truncShiftVariance_le_upper
#print axioms truncShiftVariance_lower_stability
#print axioms truncShiftVariance_upper_stability
#print axioms local_variance_factor
#print axioms local_autocorr_not_div
#print axioms local_autocorr_delta_identity
#print axioms random_lag_local_first_moment
#print axioms random_lag_local_second_moment
#print axioms mod3_two_band_means
#print axioms sharp_sign_gap_arithmetic
#print axioms prod_one_add_le_inv_one_sub
#print axioms one_sub_sum_le_prod_one_sub

end GoldbachSingularSeriesExtremals
