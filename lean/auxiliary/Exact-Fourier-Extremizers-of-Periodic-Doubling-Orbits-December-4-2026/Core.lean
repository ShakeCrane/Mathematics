import Mathlib
open Finset
namespace BinaryOrbitGap

theorem centered_variance {t : ℕ} (z : Fin t → ℂ) (m : ℂ)
    (hu : ∀ j, Complex.normSq (z j) = 1)
    (hs : (∑ j, z j) = (t : ℂ) * m) :
    (∑ j, Complex.normSq (z j - m)) = (t : ℝ) * (1 - Complex.normSq m) := by
  have hd : (∑ j, (z j * starRingEnd ℂ m).re) = (t : ℝ) * Complex.normSq m := by
    rw [← Complex.re_sum, ← Finset.sum_mul, hs]
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  calc
    _ = ∑ j, (1 + Complex.normSq m - 2 * (z j * starRingEnd ℂ m).re) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.normSq_sub, hu j]
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hd]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem centered_square_sum {t : ℕ} (z : Fin t → ℂ) (m : ℂ)
    (hs : (∑ j, z j) = (t : ℂ) * m)
    (hsq : (∑ j, z j ^ 2) = ∑ j, z j) :
    (∑ j, (z j - m) ^ 2) = (t : ℂ) * (m - m ^ 2) := by
  calc
    _ = ∑ j, (z j ^ 2 - (2 * m) * z j + m ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsq, hs]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem moment_gap_bound {t : ℕ} (ht : 0 < t) (z : Fin t → ℂ) (m : ℂ)
    (hu : ∀ j, Complex.normSq (z j) = 1)
    (hs : (∑ j, z j) = (t : ℂ) * m)
    (hsq : (∑ j, z j ^ 2) = ∑ j, z j) :
    2 * Complex.normSq m * (1 - m.re) ≤ 1 - Complex.normSq m := by
  have h := norm_sum_le (Finset.univ : Finset (Fin t)) (fun j => (z j - m)^2)
  simp only [norm_pow, Complex.sq_norm] at h
  rw [centered_square_sum z m hs hsq, centered_variance z m hu hs, norm_mul,
    Complex.norm_natCast] at h
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hb : ‖m - m ^ 2‖ ≤ 1 - Complex.normSq m := by
    by_contra! hn
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hn htR)
  have hnn : 0 ≤ 1 - Complex.normSq m := (norm_nonneg _).trans hb
  have h2 := (sq_le_sq₀ (norm_nonneg _) hnn).2 hb
  rw [Complex.sq_norm, show m - m ^ 2 = m * (1 - m) by ring, Complex.normSq_mul] at h2
  have hone : Complex.normSq (1 - m) = 1 - 2*m.re + Complex.normSq m := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im]
    ring
  rw [hone] at h2
  nlinarith

#print axioms centered_variance
#print axioms centered_square_sum
#print axioms moment_gap_bound

theorem exists_left_third {t : ℕ} (z : Fin t → ℂ) (σ : Fin t → Fin t)
    (hu : ∀ j, Complex.normSq (z j) = 1)
    (hstep : ∀ j, z (σ j) = z j ^ 2)
    (hnt : ∃ j, z j ≠ 1) : ∃ j, (z j).re ≤ -(1/2 : ℝ) := by
  obtain ⟨k,hk⟩ := hnt
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨k, Finset.mem_univ k⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin t))
    (fun j => (z j).re) hne
  have hklt : (z k).re < 1 := by
    have h1 := hu k
    rw [Complex.normSq_apply] at h1
    have hle : (z k).re ≤ 1 := by nlinarith [sq_nonneg (z k).im]
    by_contra! h
    have hre : (z k).re = 1 := le_antisymm hle h
    have him : (z k).im = 0 := by rw [hre] at h1; nlinarith
    apply hk
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have hjlt := (hj k (Finset.mem_univ k)).trans_lt hklt
  have hjs := hj (σ j) (Finset.mem_univ (σ j))
  have hun := hu j
  rw [Complex.normSq_apply] at hun
  rw [hstep, pow_two, Complex.mul_re] at hjs
  have hineq : 0 ≤ ((z j).re - 1) * (2 * (z j).re + 1) := by nlinarith
  refine ⟨j, ?_⟩
  by_contra! hn
  exact (not_lt_of_ge hineq) (mul_neg_of_neg_of_pos (by linarith) (by linarith))

theorem uniform_gap {t : ℕ} (z : Fin t → ℂ) (σ : Fin t → Fin t) (m : ℂ)
    (hu : ∀ j, Complex.normSq (z j) = 1)
    (hs : (∑ j, z j) = (t : ℂ) * m)
    (hstep : ∀ j, z (σ j) = z j ^ 2)
    (hnt : ∃ j, z j ≠ 1) :
    (3/2 : ℝ) ≤ (t : ℝ) * (1 - Complex.normSq m) := by
  obtain ⟨j,hj⟩ := exists_left_third z σ hu hstep hnt
  have hdist : 3 ≤ Complex.normSq (z j - z (σ j)) := by
    rw [hstep, show z j - z j ^ 2 = z j * (1-z j) by ring, Complex.normSq_mul, hu j, one_mul]
    rw [Complex.normSq_sub, Complex.normSq_one, hu j]
    simp only [one_mul, Complex.conj_re]
    linarith
  have hne : j ≠ σ j := by
    intro h
    rw [← h, sub_self] at hdist
    norm_num at hdist
  have hpar : Complex.normSq (z j - z (σ j)) ≤
      2 * (Complex.normSq (z j - m) + Complex.normSq (z (σ j) - m)) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [sq_nonneg ((z j).re + (z (σ j)).re - 2*m.re),
      sq_nonneg ((z j).im + (z (σ j)).im - 2*m.im)]
  have hsum : Complex.normSq (z j - m) + Complex.normSq (z (σ j) - m) ≤
      ∑ i, Complex.normSq (z i - m) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg
      (show ({j, σ j} : Finset (Fin t)) ⊆ Finset.univ by simp)
      (fun i _ _ => Complex.normSq_nonneg (z i - m))
    simpa [Finset.sum_insert, hne] using hh
  rw [centered_variance z m hu hs] at hsum
  linarith

#print axioms exists_left_third
#print axioms uniform_gap

end BinaryOrbitGap
