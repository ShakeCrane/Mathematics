import Mathlib

theorem Conjectures.CenterManuscripts.EliminationTransverse : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p : A, Irreducible p → ∃ i : Fin 2, ¬ p ∣ MvPolynomial.pderiv i p) := by
  intro A p hp
  by_contra hall
  push_neg at hall
  have hzero : ∀ i : Fin 2, MvPolynomial.pderiv i p = 0 := by
    intro i
    obtain ⟨q, hq⟩ := hall i
    by_cases hq0 : q = 0
    · simp [hq, hq0]
    · have hp0 : p ≠ 0 := hp.ne_zero
      have hdeg := congrArg MvPolynomial.totalDegree hq
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0] at hdeg
      have hlt : (MvPolynomial.pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
        refine (Finset.sup_le ?_)
        intro m hm
        have hcm : (MvPolynomial.pderiv i p).coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
        rw [MvPolynomial.coeff_pderiv] at hcm
        have hc0 : p.coeff (m + Finsupp.single i 1) ≠ 0 := by
          intro h0; simp [h0] at hcm
        have hle : (m + Finsupp.single i 1).sum (fun _ e => e) ≤ p.totalDegree :=
          Finset.le_sup (f := fun s => s.sum (fun _ e => e)) (MvPolynomial.mem_support_iff.mpr hc0)
        have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
        omega
      have hpd_pos : 0 < p.totalDegree := by
        by_contra h0
        have hp_deg0 : p.totalDegree = 0 := by omega
        have hconst : p = MvPolynomial.C (p.coeff 0) :=
          MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hp_deg0
        rw [hconst] at hp
        have hc_ne : p.coeff 0 ≠ 0 := by
          intro hc0; rw [hc0, map_zero] at hp; exact hp.ne_zero rfl
        exact hp.not_isUnit (isUnit_iff_ne_zero.mpr hc_ne |>.map MvPolynomial.C)
      omega
  have hconst : p = MvPolynomial.C (p.coeff 0) := by
    ext m
    by_cases hm : m = 0
    · subst hm; simp
    · obtain ⟨i, hi⟩ : ∃ i : Fin 2, m i ≠ 0 := by
        by_contra h; push_neg at h; exact hm (Finsupp.ext h)
      have h0 : (MvPolynomial.pderiv i p).coeff (m - Finsupp.single i 1) = 0 := by
        rw [hzero i]; simp
      rw [MvPolynomial.coeff_pderiv] at h0
      have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
        ext j; by_cases hj : j = i
        · subst hj; simp; omega
        · simp [hj]
      rw [hadd] at h0
      have hnat : ((((m - Finsupp.single i 1) : Fin 2 →₀ ℕ) i : ℚ) + 1) ≠ 0 := by positivity
      have hpm : p.coeff m = 0 := (mul_eq_zero.mp h0).resolve_right hnat
      simp [hpm, MvPolynomial.coeff_C, Ne.symm hm]
  rw [hconst] at hp
  have hc_ne : p.coeff 0 ≠ 0 := by
    intro hc0; rw [hc0, map_zero] at hp; exact hp.ne_zero rfl
  exact hp.not_isUnit (isUnit_iff_ne_zero.mpr hc_ne |>.map MvPolynomial.C)
