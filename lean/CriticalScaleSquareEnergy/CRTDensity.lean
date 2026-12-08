import CriticalScaleSquareEnergy.Defs

open Finset

namespace CriticalScaleSquareEnergy

/-- For fixed `u` and `q > 0`, the number of `v ∈ [0, q)` with `q ∣ u * v` is `gcd(u, q)`. -/
lemma card_zero_product_fiber {q : ℕ} (hq : 0 < q) (u : ℕ) :
    ((Finset.range q).filter (fun v => q ∣ u * v)).card = Nat.gcd u q := by
  set g := Nat.gcd u q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right u hq
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right u q
  set m := q / g
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
  have hgm : g * m = q := Nat.mul_div_cancel' hg_dvd_q
  have hcop : Nat.Coprime (u / g) m := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos (m := u) (n := q)
    simpa [g, m] using this
  have hiff : ∀ v, q ∣ u * v ↔ m ∣ v := by
    intro v
    have hu : u = g * (u / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left u q)).symm
    conv_lhs => rw [← hgm, hu, mul_assoc]
    rw [mul_dvd_mul_iff_left hg_pos.ne']
    exact hcop.symm.dvd_mul_left
  have hset : (Finset.range q).filter (fun v => q ∣ u * v) =
      (Finset.range g).image (fun j => m * j) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hv, hdvd⟩
      rw [hiff] at hdvd
      rcases hdvd with ⟨j, rfl⟩
      refine ⟨j, ?_, rfl⟩
      nlinarith
    · rintro ⟨j, hj, rfl⟩
      refine ⟨?_, ?_⟩
      · nlinarith
      · rw [hiff]; exact dvd_mul_right m j
  rw [hset, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hm_pos.ne' h),
    Finset.card_range]

/-- Exact count of `u ∈ [0, q)` with `gcd(u, q) = g` is `φ(q / g)`. -/
lemma card_gcd_eq {q g : ℕ} (hq : 0 < q) (hg : g ∣ q) :
    ((Finset.range q).filter (fun u => Nat.gcd u q = g)).card = Nat.totient (q / g) := by
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hq
  set d := q / g
  have hgd : g * d = q := Nat.mul_div_cancel' hg
  have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq hg) hg_pos
  have hset : (Finset.range q).filter (fun u => Nat.gcd u q = g) =
      ((Finset.range d).filter (fun k => Nat.Coprime k d)).image (fun k => g * k) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hu, hgcd⟩
      have hgu : g ∣ u := hgcd ▸ Nat.gcd_dvd_left u q
      rcases hgu with ⟨k, rfl⟩
      refine ⟨k, ⟨by nlinarith, ?_⟩, rfl⟩
      have h1 : g * Nat.gcd k d = g * 1 := by
        rw [← Nat.gcd_mul_left, hgd, hgcd, mul_one]
      exact mul_left_cancel₀ hg_pos.ne' h1
    · rintro ⟨k, ⟨hk, hcop⟩, rfl⟩
      refine ⟨by nlinarith, ?_⟩
      rw [← hgd, Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
  rw [hset, Finset.card_image_of_injective _ (fun a b h => mul_left_cancel₀ hg_pos.ne' h)]
  rw [Nat.totient_eq_card_coprime]
  congr 1
  ext k
  simp [Nat.coprime_comm]

/-- Lemma 3.1 (CRT density): `#{ (r, s) ∈ [0, q)² : q ∣ r * s } = q² · ρ(q)`. -/
theorem card_zero_product_pairs {q : ℕ} (hq : 0 < q) :
    (((Finset.range q ×ˢ Finset.range q).filter (fun p => q ∣ p.1 * p.2)).card : ℝ) =
    (q : ℝ) ^ 2 * crtDensity q := by
  have hnat : ((Finset.range q ×ˢ Finset.range q).filter (fun p => q ∣ p.1 * p.2)).card =
      ∑ u ∈ Finset.range q, Nat.gcd u q := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.card_filter, card_zero_product_fiber hq u]
  have hgroup : ∑ u ∈ Finset.range q, Nat.gcd u q =
      ∑ g ∈ q.divisors, g * Nat.totient (q / g) := by
    have hpart : ∑ u ∈ Finset.range q, Nat.gcd u q =
        ∑ g ∈ q.divisors, ∑ u ∈ (Finset.range q).filter (fun u => Nat.gcd u q = g), g := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => Nat.gcd u q) (t := q.divisors)]
      · refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun u hu => ?_
        exact (Finset.mem_filter.mp hu).2
      · intro u _
        exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right u q, hq.ne'⟩
    rw [hpart]
    refine Finset.sum_congr rfl fun g hg => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_comm, card_gcd_eq hq (Nat.dvd_of_mem_divisors hg)]
  have hswap : (∑ g ∈ q.divisors, (g : ℝ) * (Nat.totient (q / g) : ℝ)) =
      (q : ℝ) * divisorWeight q := by
    unfold divisorWeight
    rw [Finset.mul_sum]
    have hbij : ∑ g ∈ q.divisors, (g : ℝ) * (Nat.totient (q / g) : ℝ) =
        ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) * (Nat.totient d : ℝ) := by
      refine Finset.sum_bij (fun g _ => q / g) ?_ ?_ ?_ ?_
      · intro g hg
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hg), hq.ne'⟩
      · intro g1 hg1 g2 hg2 h
        have hd1 := Nat.dvd_of_mem_divisors hg1
        have hd2 := Nat.dvd_of_mem_divisors hg2
        have h1 : g1 * (q / g1) = q := Nat.mul_div_cancel' hd1
        have h2 : g2 * (q / g2) = q := Nat.mul_div_cancel' hd2
        rw [h] at h1
        have hpos : 0 < q / g2 := Nat.div_pos (Nat.le_of_dvd hq hd2) (Nat.pos_of_dvd_of_pos hd2 hq)
        exact mul_right_cancel₀ hpos.ne' (h1.trans h2.symm)
      · intro d hd
        refine ⟨q / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hq.ne'⟩, ?_⟩
        exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq.ne'
      · intro g hg
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hg) hq.ne']
    rw [hbij]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    have hcast : ((q / d : ℕ) : ℝ) = (q : ℝ) / (d : ℝ) := by
      rw [Nat.cast_div hd_dvd hd_ne]
    rw [hcast]
    ring
  rw [hnat, hgroup]
  push_cast
  rw [hswap]
  unfold crtDensity
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hq_ne]

end CriticalScaleSquareEnergy
