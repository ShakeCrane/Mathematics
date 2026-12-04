import Mathlib
open Finset
namespace CubicLocalRigidity

def moment (u v : Fin 4 → ℤ) (j : ℕ) : ℤ :=
  (∑ i, u i ^ j) - ∑ i, v i ^ j

theorem moment_two_bound (u v : Fin 4 → ℤ) (H : ℤ) (hH : 0 ≤ H)
    (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H) :
    |moment u v 2| ≤ 4 * H^2 := by
  have bounds (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ H) :
      0 ≤ ∑ i, w i ^ 2 ∧ (∑ i, w i ^ 2) ≤ 4 * H^2 := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
    · calc
        (∑ i, w i ^ 2) ≤ ∑ _i : Fin 4, H^2 := by
          apply Finset.sum_le_sum
          intro i _
          calc
            w i ^ 2 = |w i|^2 := (sq_abs _).symm
            _ ≤ H^2 := by nlinarith [hw i, abs_nonneg (w i), mul_nonneg (sub_nonneg.mpr (hw i)) (add_nonneg hH (abs_nonneg (w i)))]
        _ = 4 * H^2 := by simp [Finset.sum_const]
  obtain ⟨hu0, hu1⟩ := bounds u hu
  obtain ⟨hv0, hv1⟩ := bounds v hv
  unfold moment
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem moment_three_bound (u v : Fin 4 → ℤ) (H : ℤ) (_hH : 0 ≤ H)
    (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H) :
    |moment u v 3| ≤ 8 * H^3 := by
  have bounds (w : Fin 4 → ℤ) (hw : ∀ i, |w i| ≤ H) :
      |∑ i, w i ^ 3| ≤ 4 * H^3 := by
    calc
      |∑ i, w i ^ 3| ≤ ∑ i, |w i ^ 3| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, H^3 := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _
      _ = 4 * H^3 := by simp [Finset.sum_const]
  unfold moment
  calc
    |(∑ i, u i ^ 3) - ∑ i, v i ^ 3| ≤ |∑ i, u i ^ 3| + |∑ i, v i ^ 3| := by simpa [sub_eq_add_neg] using (abs_add_le (∑ i, u i ^ 3) (-(∑ i, v i ^ 3)))
    _ ≤ 8 * H^3 := by linarith [bounds u hu, bounds v hv]

def cubic (a b c d x : ℤ) : ℤ := a*x^3+b*x^2+c*x+d

theorem taylor_moments (a b c d N : ℤ) (u v : Fin 4 → ℤ)
    (heq : (∑ i, cubic a b c d (N+u i)) = ∑ i, cubic a b c d (N+v i)) :
    (3*a*N^2+2*b*N+c)*moment u v 1 +
      (3*a*N+b)*moment u v 2 + a*moment u v 3 = 0 := by
  simp only [Fin.sum_univ_four, cubic] at heq
  simp only [moment, Fin.sum_univ_four]
  linear_combination heq

theorem local_rigidity (a b c d N H : ℤ) (u v : Fin 4 → ℤ)
    (hH : 0 ≤ H) (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H)
    (heq : (∑ i, cubic a b c d (N+u i)) = ∑ i, cubic a b c d (N+v i))
    (hgap : 4* |3*a*N+b| * H^2 + 8* |a| * H^3 < |3*a*N^2+2*b*N+c|) :
    moment u v 1 = 0 := by
  let D := 3*a*N^2+2*b*N+c
  let E := 3*a*N+b
  have h := taylor_moments a b c d N u v heq
  change D*moment u v 1 + E*moment u v 2 + a*moment u v 3 = 0 at h
  change 4* |E| * H^2 + 8* |a| * H^3 < |D| at hgap
  by_contra hn
  have h1 : 1 ≤ |moment u v 1| := by
    have hp := abs_pos.mpr hn
    omega
  have h2 := moment_two_bound u v H hH hu hv
  have h3 := moment_three_bound u v H hH hu hv
  have hid : D*moment u v 1 = -(E*moment u v 2 + a*moment u v 3) := by linarith
  have hlow : |D| ≤ |D*moment u v 1| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left h1 (abs_nonneg D)
  have hupper : |D*moment u v 1| ≤ 4* |E| * H^2 + 8* |a| * H^3 := by
    rw [hid, abs_neg]
    calc
      |E*moment u v 2 + a*moment u v 3| ≤ |E*moment u v 2| + |a*moment u v 3| := abs_add_le _ _
      _ = |E| * |moment u v 2| + |a| * |moment u v 3| := by rw [abs_mul, abs_mul]
      _ ≤ 4* |E| * H^2 + 8* |a| * H^3 := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg E), mul_le_mul_of_nonneg_left h3 (abs_nonneg a)]
  linarith

theorem pell_step (a k : ℤ) (h : a^2-19*k^2=137) :
    (170*a+741*k)^2-19*(39*a+170*k)^2=137 := by
  linear_combination h

theorem pell_collision (a k N : ℤ) (h : a^2-19*k^2=137)
    (hN : N=21+3*k^2) :
    (N+a)^3+(N-a)^3+(N+3)^3+(N-3)^3 =
    (N+3+k)^3+(N+3-k)^3+(N+4)^3+(N+2)^3 := by
  subst N
  linear_combination (6*(21+3*k^2))*h

theorem pell_centered_square_gap (a k N : ℤ) (h : a^2-19*k^2=137)
    (hN : N=21+3*k^2) :
    (N+a)^2+(N-a)^2-((N+3+k)^2+(N+3-k)^2)=4 := by
  subst N
  linear_combination 2*h

#print axioms moment_two_bound
#print axioms moment_three_bound
#print axioms taylor_moments
#print axioms local_rigidity
#print axioms pell_step
#print axioms pell_collision
#print axioms pell_centered_square_gap


theorem cube_mod_six (x : ℤ) : (6 : ℤ) ∣ x^3-x := by
  set q : ℤ := x / 6
  set r : ℤ := x % 6
  have hr0 : 0 ≤ r := by dsimp [r]; exact Int.emod_nonneg _ (by norm_num)
  have hr6 : r < 6 := by dsimp [r]; exact Int.emod_lt_of_pos _ (by norm_num)
  have hr : (6 : ℤ) ∣ r^3-r := by
    interval_cases r <;> norm_num
  have hx : x = 6*q+r := by dsimp [q,r]; omega
  obtain ⟨z,hz⟩ := hr
  refine ⟨36*q^3+18*q^2*r+3*q*r^2-q+z, ?_⟩
  calc
    x^3-x = 6*(36*q^3+18*q^2*r+3*q*r^2-q)+(r^3-r) := by rw [hx]; ring
    _ = _ := by rw [hz]; ring

theorem cube_linear_gap_dvd (N : ℤ) (u v : Fin 4 → ℤ)
    (heq : (∑ i, (N+u i)^3) = ∑ i, (N+v i)^3) :
    (6 : ℤ) ∣ moment u v 1 := by
  have hh (w : Fin 4 → ℤ) : (6 : ℤ) ∣ ∑ i, ((N+w i)^3-(N+w i)) :=
    Finset.dvd_sum (fun i _ => cube_mod_six (N+w i))
  have hd := dvd_sub (hh v) (hh u)
  simp only [Finset.sum_sub_distrib] at hd
  rw [← heq] at hd
  convert hd using 1
  simp [moment, Fin.sum_univ_four]
  ring

theorem cube_rigidity_mod_six (N H : ℤ) (u v : Fin 4 → ℤ)
    (hN : 0 < N) (hH : 0 ≤ H) (hu : ∀ i, |u i| ≤ H) (hv : ∀ i, |v i| ≤ H)
    (heq : (∑ i, (N+u i)^3) = ∑ i, (N+v i)^3)
    (hgap : 12*N*H^2+8*H^3 < 18*N^2) :
    moment u v 1 = 0 := by
  have heq' : (∑ i, cubic 1 0 0 0 (N+u i)) = ∑ i, cubic 1 0 0 0 (N+v i) := by
    simpa [cubic] using heq
  have ht := taylor_moments 1 0 0 0 N u v heq'
  norm_num at ht
  by_contra hn
  obtain ⟨z,hz⟩ := cube_linear_gap_dvd N u v heq
  have hz0 : z ≠ 0 := by
    intro h
    apply hn
    simp [hz,h]
  have h1 : 6 ≤ |moment u v 1| := by
    rw [hz,abs_mul]
    norm_num
    have hp := abs_pos.mpr hz0
    omega
  have h2 := moment_two_bound u v H hH hu hv
  have h3 := moment_three_bound u v H hH hu hv
  have hid : 3*N^2*moment u v 1 = -(3*N*moment u v 2+moment u v 3) := by
    nlinarith only [ht]
  have hlow : 18*N^2 ≤ |3*N^2*moment u v 1| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 3*N^2)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3*N^2)]
  have hupper : |3*N^2*moment u v 1| ≤ 12*N*H^2+8*H^3 := by
    rw [hid,abs_neg]
    calc
      |3*N*moment u v 2+moment u v 3| ≤ |3*N*moment u v 2|+|moment u v 3| := abs_add_le _ _
      _ = 3*N*|moment u v 2|+|moment u v 3| := by rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 3*N)]
      _ ≤ 12*N*H^2+8*H^3 := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3*N)]
  linarith

def center (m : ℤ) : ℤ := 6*m^2+20*m+19
def sharpU (m : ℤ) : Fin 4 → ℤ := ![3*m,-3*m,3*m+10,-3*m-10]
def sharpV : Fin 4 → ℤ := ![3,4,5,-6]

theorem sharp_cube_identity (m : ℤ) :
    (∑ i, (center m+sharpU m i)^3) = ∑ i, (center m+sharpV i)^3 := by
  simp [Fin.sum_univ_four, sharpU, sharpV, center]
  ring

theorem sharp_linear_gap (m : ℤ) : moment (sharpU m) sharpV 1 = -6 := by
  simp [moment, Fin.sum_univ_four, sharpU, sharpV]

theorem sharp_radius (m : ℤ) (hm : 3 ≤ m) :
    (∀ i, |sharpU m i| ≤ 3*m+10) ∧ (∀ i, |sharpV i| ≤ 3*m+10) := by
  constructor <;> intro i <;> fin_cases i <;> apply abs_le.mpr <;> constructor <;> simp [sharpU, sharpV] <;> omega

#print axioms cube_mod_six
#print axioms cube_linear_gap_dvd
#print axioms cube_rigidity_mod_six
#print axioms sharp_cube_identity
#print axioms sharp_linear_gap
#print axioms sharp_radius

def pairIndex : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

theorem pairIndex_complete : ∀ i j : Fin 4, i < j →
    ∃ k : Fin 6, pairIndex k = (i,j) := by decide

def pairWeight (m : ℤ) (w : Fin 4 → ℤ) (r : ℕ) (k : Fin 6) : ℤ :=
  (center m+w (pairIndex k).1)^r+(center m+w (pairIndex k).2)^r

set_option maxHeartbeats 2000000 in
theorem sharp_pair_separation (m : ℤ) (hm : 3 ≤ m) (i j : Fin 6) :
    pairWeight m (sharpU m) 1 i ≠ pairWeight m sharpV 1 j ∧
    pairWeight m (sharpU m) 2 i ≠ pairWeight m sharpV 2 j := by
  let n : ℤ := m-3
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hm' : m = n+3 := by dsimp [n]; omega
  rw [hm']
  fin_cases i <;> fin_cases j <;>
    norm_num [pairWeight, pairIndex, sharpU, sharpV, center] <;>
    constructor <;> intro hh <;> ring_nf at hh <;>
    nlinarith only [hh, hn, sq_nonneg n, pow_nonneg hn 3]

theorem sharp_distinct_offsets (m : ℤ) (hm : 3 ≤ m) :
    ([3*m,-3*m,3*m+10,-3*m-10,3,4,5,-6] : List ℤ).Nodup := by
  simp <;> omega

theorem sharp_center_positive (m : ℤ) (hm : 3 ≤ m) :
    3*m+10 < center m := by
  unfold center
  nlinarith [sq_nonneg m]

theorem sharp_quantitative_ratio (m : ℤ) (hm : 3 ≤ m) :
    0 < 2*(3*m+10)^2-3*center m ∧
      m*(2*(3*m+10)^2-3*center m) ≤ 18*center m := by
  unfold center
  constructor <;> nlinarith [sq_nonneg m]

#print axioms pairIndex_complete
#print axioms sharp_pair_separation
#print axioms sharp_distinct_offsets
#print axioms sharp_center_positive
#print axioms sharp_quantitative_ratio
end CubicLocalRigidity
