import Mathlib

namespace GoldbachWindowVariance

/-- Integer residues of an odd modulus are closest to its midpoint at t,t+1. -/
theorem odd_residue_gap (t r : ℤ) :
    r * (2*t+1-r) ≤ t*(t+1) := by
  by_cases h : r ≤ t
  · nlinarith [mul_nonneg (show 0 ≤ t-r by omega) (show 0 ≤ t+1-r by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ r-t by omega) (show 0 ≤ r-t-1 by omega)]

/-- Equality case for the discrete maximum. -/
theorem odd_residue_gap_eq (t r : ℤ) :
    r * (2*t+1-r) = t*(t+1) ↔ r=t ∨ r=t+1 := by
  constructor
  · intro h
    have hz : (r-t)*(r-t-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with h₁ | h₂
    · left; omega
    · right; omega
  · rintro (rfl | rfl) <;> ring

/-- Every odd divisor of an odd common multiple attains its maximum at the same half-window. -/
theorem simultaneous_residue (t k : ℕ) :
    (((2*t+1)*(2*k+1)-1)/2) % (2*t+1) = t := by
  have he : (2*t+1)*(2*k+1) = 2*((2*t+1)*k+t)+1 := by ring
  rw [he]
  have hd : (2*((2*t+1)*k+t)+1-1)/2 = (2*t+1)*k+t := by omega
  rw [hd, Nat.add_mod]
  simp [Nat.mod_eq_of_lt (show t < 2*t+1 by omega)]

/-- Positive weighted residue sums obey the sharp termwise bound. -/
theorem weighted_gap_bound {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (t r : ι → ℤ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∑ i ∈ s, a i * ((r i : ℝ)*(2*(t i : ℝ)+1-r i))) ≤
      ∑ i ∈ s, a i * ((t i : ℝ)*(t i+1)) := by
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (ha i hi)
  exact_mod_cast odd_residue_gap (t i) (r i)

/-- The Euler factor which controls the sharp variance constant. -/
theorem local_factor (p : ℝ) (hp : 2 < p) :
    (p*(p-2)/(p-1)^2)^2 * (1+2*(1/(p-2))/p+(1/(p-2))^2)
      = 1+(p+1)/(p-1)^3 := by
  have h₀ : p ≠ 0 := by linarith
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  field_simp
  <;> ring

/-- Bernoulli count variance and the CRT scaling algebra. -/
theorem covariance_scaling (g d e r : ℝ) (hg : g ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    (g/d)*(g/e)*(r/g*(1-r/g)) = r*(g-r)/(d*e) := by
  field_simp
  <;> ring

#print axioms odd_residue_gap
#print axioms odd_residue_gap_eq
#print axioms simultaneous_residue
#print axioms weighted_gap_bound
#print axioms local_factor
#print axioms covariance_scaling

/-- Local probabilities for exclusion and inclusion in the random gcd. -/
theorem local_gcd_probability (p : ℝ) (hp : 2 < p) :
    (p*(p-2)/(p-1)^2)^2 * (1+2*(1/(p-2))/p) = 1-1/(p-1)^4 ∧
    (p*(p-2)/(p-1)^2)^2 * (1/(p-2))^2/p^2 = 1/(p-1)^4 := by
  have h₀ : p ≠ 0 := by linarith
  have h₁ : p-1 ≠ 0 := by linarith
  have h₂ : p-2 ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

lemma sum_cast_range (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) = (n : ℝ)*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring

/-- Exact average of the residue kernel over one period. -/
theorem period_kernel_sum (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)*((n : ℝ)-i)) =
      (n : ℝ)*((n : ℝ)^2-1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h : (∑ i ∈ Finset.range n, (i : ℝ)*((n : ℝ)+1-i)) =
        (∑ i ∈ Finset.range n, (i : ℝ)*((n : ℝ)-i)) + ∑ i ∈ Finset.range n, (i : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [h, ih, sum_cast_range]
    ring

/-- The residual part of a multiple-count is Bernoulli on its period. -/
theorem bernoulli_period_variance (g r : ℕ) (hg : 0 < g) (hr : r ≤ g) :
    (∑ i ∈ Finset.range g, ((if i < r then (1 : ℝ) else 0) - (r : ℝ)/g)^2)/(g : ℝ)
       = (r : ℝ)/g*(1-(r : ℝ)/g) := by
  have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hf : (Finset.range g).filter (fun i => i < r) = Finset.range r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hs : (∑ i ∈ Finset.range g, if i < r then (1 : ℝ) else 0) = (r : ℝ) := by
    rw [← Finset.sum_filter, hf]
    simp
  let a : ℝ := (r : ℝ)/g
  change (∑ i ∈ Finset.range g, ((if i < r then (1 : ℝ) else 0)-a)^2)/(g : ℝ) = a*(1-a)
  have h : (∑ i ∈ Finset.range g, ((if i < r then (1 : ℝ) else 0)-a)^2) =
      ∑ i ∈ Finset.range g, (a^2+(1-2*a)*(if i < r then (1 : ℝ) else 0)) := by
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, hs]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  dsimp [a]
  field_simp
  <;> ring

/-- Rational range gap from the p=3 term, using only the elementary bounds. -/
theorem range_gap_arithmetic : (15/64 : ℝ) - 11/90 < 11/90 := by norm_num

#print axioms local_gcd_probability
#print axioms period_kernel_sum
#print axioms bernoulli_period_variance
#print axioms range_gap_arithmetic

/-- Exact simultaneous-congruence counting over the LCM period, including noncoprime moduli. -/
theorem crt_pair_card (d e a b : ℕ) (hd : 0 < d) (he : 0 < e) :
    ((Finset.range (Nat.lcm d e)).filter (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e])).card =
       if a ≡ b [MOD Nat.gcd d e] then 1 else 0 := by
  classical
  by_cases h : a ≡ b [MOD Nat.gcd d e]
  · rw [if_pos h]
    let k := Nat.chineseRemainder' h
    have hk : k.val < Nat.lcm d e := Nat.chineseRemainder'_lt_lcm h hd.ne' he.ne'
    have hf : (Finset.range (Nat.lcm d e)).filter (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e]) = {k.val} := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hm, hmd, hme⟩
        exact (Nat.mod_lcm (hmd.trans k.property.1.symm) (hme.trans k.property.2.symm)).eq_of_lt_of_lt hm hk
      · rintro rfl
        exact ⟨hk, k.property⟩
    rw [hf, Finset.card_singleton]
  · rw [if_neg h]
    have hf : (Finset.range (Nat.lcm d e)).filter (fun m => m ≡ a [MOD d] ∧ m ≡ b [MOD e]) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨_, hmd, hme⟩
      exact h ((hmd.of_dvd (Nat.gcd_dvd_left d e)).symm.trans (hme.of_dvd (Nat.gcd_dvd_right d e)))
    rw [hf, Finset.card_empty]

#print axioms crt_pair_card

/-- Algebra after CRT counting: in a window of length g*q+r there are
    g*q^2+2*q*r+r ordered pairs in the same residue class modulo g. -/
theorem crt_count_covariance (g d e q r : ℝ) (hd : d ≠ 0) (he : e ≠ 0) :
    (g*q^2+2*q*r+r)*g/(d*e) - (g*q+r)^2/(d*e) = r*(g-r)/(d*e) := by
  field_simp
  <;> ring

#print axioms crt_count_covariance

/-- General multiplicative Ramanujan local identities: for any α ≠ 1 with c = 1 - α
    and b = p * α / (1 - α), the exclusion weight is 1 - α², the inclusion weight is α²,
    and the second-moment Euler factor is 1 + (p² - 1) * α². -/
theorem general_local_identities (p α : ℝ) (hp : p ≠ 0) (hα : 1 - α ≠ 0) :
    let c := 1 - α
    let b := p * α / (1 - α)
    c ^ 2 * (1 + 2 * b / p) = 1 - α ^ 2 ∧
    c ^ 2 * (b / p) ^ 2 = α ^ 2 ∧
    c ^ 2 * (1 + 2 * b / p + b ^ 2) = 1 + (p ^ 2 - 1) * α ^ 2 := by
  dsimp only
  refine ⟨by field_simp; ring, by field_simp, by field_simp; ring⟩

/-- Conditional residue bound when m divides H and g = m * (2t + 1):
    writing r = m * s gives 4 * r * (g - r) ≤ g² - m². -/
theorem cond_div_residue_gap (m t s : ℤ) :
    4 * (m * s) * (m * (2 * t + 1) - m * s) ≤ (m * (2 * t + 1)) ^ 2 - m ^ 2 := by
  have h := odd_residue_gap t s
  have hm2 : 0 ≤ m ^ 2 := sq_nonneg m
  have hdiff : (m * (2 * t + 1)) ^ 2 - m ^ 2 - 4 * (m * s) * (m * (2 * t + 1) - m * s) =
      4 * m ^ 2 * (t * (t + 1) - s * (2 * t + 1 - s)) := by ring
  nlinarith

/-- Exact expectation E[gcd(15, G)²] = 105/64 for the Goldbach random modulus G. -/
theorem expected_gcd15_sq :
    (1 + (3 ^ 2 - 1 : ℝ) / 16) * (1 + (5 ^ 2 - 1 : ℝ) / 256) = 105 / 64 := by
  norm_num

/-- Subadditivity of square root on nonnegative intervals: √b - √a ≤ √(b - a). -/
theorem sqrt_sub_le_sqrt_sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.sqrt b - Real.sqrt a ≤ Real.sqrt (b - a) := by
  have h1 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg a
  have h2 : 0 ≤ Real.sqrt (b - a) := Real.sqrt_nonneg (b - a)
  have hsq : Real.sqrt b ≤ Real.sqrt a + Real.sqrt (b - a) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ Real.sqrt a + Real.sqrt (b - a))]
    apply Real.sqrt_le_sqrt
    have : (Real.sqrt a + Real.sqrt (b - a)) ^ 2 =
        a + (b - a) + 2 * Real.sqrt a * Real.sqrt (b - a) := by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (show 0 ≤ b - a by linarith)]
    nlinarith [mul_nonneg h1 h2]
  linarith

/-- Quadratic fiber localization: if x - Δ ≤ Qmax - W * (r - r₀)² ≤ x with W ≥ 1 and Δ ≥ 0,
    then (r - r₀)² lies in an interval of length at most Δ. -/
theorem quadratic_fiber_width (W r r₀ Qmax x Δ : ℝ)
    (hW : 1 ≤ W) (hΔ : 0 ≤ Δ)
    (hlo : x - Δ ≤ Qmax - W * (r - r₀) ^ 2)
    (hhi : Qmax - W * (r - r₀) ^ 2 ≤ x) :
    (Qmax - x) / W ≤ (r - r₀) ^ 2 ∧
    (r - r₀) ^ 2 ≤ (Qmax - x + Δ) / W ∧
    (Qmax - x + Δ) / W - (Qmax - x) / W ≤ Δ := by
  have hWpos : 0 < W := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hWpos]; linarith
  · rw [le_div_iff₀ hWpos]; linarith
  · have hsub : (Qmax - x + Δ) / W - (Qmax - x) / W = Δ / W := by ring
    rw [hsub, div_le_iff₀ hWpos]
    nlinarith

#print axioms general_local_identities
#print axioms cond_div_residue_gap
#print axioms expected_gcd15_sq
#print axioms sqrt_sub_le_sqrt_sub
#print axioms quadratic_fiber_width

end GoldbachWindowVariance
