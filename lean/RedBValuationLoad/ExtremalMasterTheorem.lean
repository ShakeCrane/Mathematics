-- SPDX-License-Identifier: Apache-2.0
module
public import Mathlib

@[expose] public section
namespace RedBExtremalMasterTheorem

private def d1N (r : ℕ) : ℕ := r ^ 2 + 1 - r
private def qN (r : ℕ) : ℕ :=
  r ^ 6 + 3 * r ^ 5 + 5 * r ^ 4 + 6 * r ^ 3 + 7 * r ^ 2 + 6 * r + 3
private def s4N (r : ℕ) : ℕ := r ^ 4 + r ^ 3 + r ^ 2 + r + 1

private lemma sigma_four_eq (r : ℕ) (hr : r.Prime) :
    (r ^ 4).divisors.sum id = s4N r := by
  rw [Nat.divisors_prime_pow hr]
  unfold s4N
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_sq_eq (p : ℕ) (hp : p.Prime) :
    (p ^ 2).divisors.sum id = p ^ 2 + p + 1 := by
  rw [Nat.divisors_prime_pow hp]
  simp [Finset.sum_range_succ]
  ring

private lemma sigma_sq_strictMono : StrictMono (fun p : ℕ => p ^ 2 + p + 1) := by
  intro a b hab
  dsimp only
  have h1 : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by decide)
  omega

private lemma s4_factor (r : ℕ) : s4N r ^ 2 + s4N r + 1 = d1N r * qN r := by
  have hle : r ≤ r ^ 2 + 1 := by nlinarith
  zify
  unfold s4N d1N qN
  push_cast [hle]
  ring

private lemma not_prime_s4_sq_add_self_add_one {r : ℕ} (hr : 2 ≤ r) :
    ¬ (s4N r ^ 2 + s4N r + 1).Prime := by
  rw [s4_factor]
  have hd : d1N r ≠ 1 := by
    unfold d1N
    have h1 : 2 + r ≤ r ^ 2 + 1 := by nlinarith
    omega
  have hq : qN r ≠ 1 := by
    unfold qN
    omega
  exact Nat.not_prime_mul hd hq

private lemma prime_mod_three_ne_two_of_dvd_sq_add_self_add_one {p x : ℕ}
    (hx : x.Prime) (hdvd : x ∣ p ^ 2 + p + 1) : x % 3 ≠ 2 := by
  intro hmod2
  have hx2 : x ≠ 2 := by
    rintro rfl
    rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
    · have : p ^ 2 + p + 1 = 2 * (2 * k ^ 2 + k) + 1 := by rw [hk]; ring
      rw [this] at hdvd; omega
    · have : p ^ 2 + p + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by rw [hk]; ring
      rw [this] at hdvd; omega
  have : Fact x.Prime := ⟨hx⟩
  have hz : ((p : ZMod x) ^ 2 + (p : ZMod x) + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (p ^ 2 + p + 1) x).mpr hdvd
    push_cast at this
    exact this
  have hcube : (p : ZMod x) ^ 3 = 1 := by
    linear_combination ((p : ZMod x) - 1) * hz
  have hne1 : (p : ZMod x) ≠ 1 := by
    intro heq
    rw [heq] at hz
    have h3z : (3 : ZMod x) = 0 := by linear_combination hz
    have h3dvd : x ∣ 3 := (ZMod.natCast_eq_zero_iff 3 x).mp (by push_cast; exact h3z)
    have hle3 : x ≤ 3 := Nat.le_of_dvd (by decide) h3dvd
    have hge2 : 2 ≤ x := hx.two_le
    omega
  have hord : orderOf (p : ZMod x) = 3 := orderOf_eq_prime hcube hne1
  have hne0 : (p : ZMod x) ≠ 0 := by
    intro h0
    rw [h0] at hcube
    norm_num at hcube
  let u : (ZMod x)ˣ := Units.mk0 (p : ZMod x) hne0
  have hordu : orderOf u = 3 := by
    have h := @orderOf_units (ZMod x) _ u
    have hcast : ((u : (ZMod x)ˣ) : ZMod x) = (p : ZMod x) := rfl
    rw [hcast] at h
    exact h.symm.trans hord
  have hdiv : 3 ∣ Fintype.card (ZMod x)ˣ := by
    rw [← hordu]
    exact orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hx] at hdiv
  have hge2 : 2 ≤ x := hx.two_le
  omega

private lemma not_dvd_succ_of_eq_sq_add_self_add_one {p₀ q : ℕ}
    (hp₀ : p₀.Prime) (hodd : Odd p₀) (hq : q = p₀ ^ 2 + p₀ + 1) :
    ¬ p₀ ∣ q + 1 := by
  intro h
  rw [hq] at h
  have h1 : p₀ ∣ p₀ ^ 2 + p₀ := ⟨p₀ + 1, by ring⟩
  have h2 : p₀ ∣ 2 := by
    have heq : p₀ ^ 2 + p₀ + 1 + 1 = (p₀ ^ 2 + p₀) + 2 := by ring
    rw [heq] at h
    exact (Nat.dvd_add_right h1).mp h
  have hle : p₀ ≤ 2 := Nat.le_of_dvd (by decide) h2
  have hge2 : 2 ≤ p₀ := hp₀.two_le
  have : p₀ = 2 := by omega
  subst this
  exact Nat.not_even_iff_odd.mpr hodd even_two

private lemma prod_sq_dvd_of_forall_sq_dvd {B : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ B, p.Prime)
    (hdvd : ∀ p ∈ B, p ^ 2 ∣ m) :
    (∏ p ∈ B, p ^ 2) ∣ m := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_p : a.Prime := hprime a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine (Nat.Coprime.prod_right fun p hp => ?_).pow_left 2
      have hp_p : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact ((Nat.coprime_primes ha_p hp_p).mpr hne).pow_right 2
    exact hcop.mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
          (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

/-- Master structural theorem for the extremal `|S₂₁| = |t₄| + 1` branch:
combines bijection rigidity, Euler-source congruence `p₀ ≡ 11 (mod 12)`,
composite-`t₄` divisibility `p₀² ∣ ∏_{r ∈ t4 \ t4_prime} σ(r⁴)` (`|t₄_prime| < |t₄|`),
disjointness `S₂₁ ∩ σ(t₄_prime⁴) = ∅`, and the exponential lower bound
`5 ^ (|S₂₁| - |hit_comp|) < p₀` and `25 ^ (|S₂₁| - |hit_comp|) < q`. -/
theorem extremal_s21_master_collapse
    {q : ℕ} {s2 s21 t4 t4_prime hit_comp : Finset ℕ}
    (hq_prime : q.Prime) (hq_mod4 : q % 4 = 1) (hq_not_mem : q ∉ t4)
    (hs2_prime : ∀ p ∈ s2, p.Prime)
    (hs21_sub : s21 ⊆ s2)
    (hs21_mod3 : ∀ p ∈ s21, p % 3 = 2)
    (hs21_odd : ∀ p ∈ s21, Odd p)
    (hs21_sq_prime : ∀ p ∈ s21, ((p ^ 2).divisors.sum id).Prime)
    (hs21_map : ∀ p ∈ s21, (p ^ 2).divisors.sum id ∈ insert q t4)
    (hs21_card : s21.card = t4.card + 1)
    (ht4_sub : t4_prime ⊆ t4)
    (ht4_prime : ∀ r ∈ t4, r.Prime)
    (ht4p_s4_prime : ∀ r ∈ t4_prime, ((r ^ 4).divisors.sum id).Prime)
    (hdvd_prod : ∀ p ∈ s21, p ^ 2 ∣
      (q + 1) * (∏ p' ∈ s2, (p' ^ 2).divisors.sum id) * (∏ r ∈ t4, (r ^ 4).divisors.sum id))
    (hunhit_dvd : ∀ p ∈ s21 \ hit_comp, p ^ 2 ∣ (q + 1) / 2) :
    ∃ p₀ ∈ s21,
      (p₀ ^ 2).divisors.sum id = q ∧
      p₀ % 12 = 11 ∧
      (s21.erase p₀).image (fun p => (p ^ 2).divisors.sum id) = t4 ∧
      (p₀ ^ 2 ∣ ∏ r ∈ t4 \ t4_prime, (r ^ 4).divisors.sum id) ∧
      t4_prime.card < t4.card ∧
      Disjoint s21 (t4_prime.image fun r => (r ^ 4).divisors.sum id) ∧
      5 ^ (s21.card - hit_comp.card) < p₀ ∧
      25 ^ (s21.card - hit_comp.card) < q := by
  have hs21_prime : ∀ p ∈ s21, p.Prime := fun p hp => hs2_prime p (hs21_sub hp)
  have hinj : Set.InjOn (fun p => (p ^ 2).divisors.sum id) (s21 : Set ℕ) := by
    intro a ha b hb heq
    change (a ^ 2).divisors.sum id = (b ^ 2).divisors.sum id at heq
    rw [sigma_sq_eq a (hs21_prime a ha), sigma_sq_eq b (hs21_prime b hb)] at heq
    exact sigma_sq_strictMono.injective heq
  have hsub_img : s21.image (fun p => (p ^ 2).divisors.sum id) ⊆ insert q t4 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
    exact hs21_map p hp
  have himg_eq : s21.image (fun p => (p ^ 2).divisors.sum id) = insert q t4 := by
    apply Finset.eq_of_subset_of_card_le hsub_img
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem hq_not_mem, hs21_card]
  rcases Finset.mem_image.mp (by rw [himg_eq]; exact Finset.mem_insert_self q t4) with
    ⟨p₀, hp₀, hp₀_eq⟩
  have hp₀_p : p₀.Prime := hs21_prime p₀ hp₀
  have hp₀_odd : Odd p₀ := hs21_odd p₀ hp₀
  have hp₀_m3 : p₀ % 3 = 2 := hs21_mod3 p₀ hp₀
  have hq_eq : q = p₀ ^ 2 + p₀ + 1 := by
    rw [← hp₀_eq, sigma_sq_eq p₀ hp₀_p]
  have hp₀_m12 : p₀ % 12 = 11 := by
    have hm : p₀ % 4 = 1 ∨ p₀ % 4 = 3 := by rcases hp₀_odd with ⟨k, hk⟩; omega
    have hmod : q % 4 = ((p₀ % 4) ^ 2 + (p₀ % 4) + 1) % 4 := by
      rw [hq_eq]; simp [Nat.add_mod, Nat.pow_mod]
    rw [hq_mod4] at hmod
    rcases hm with h | h <;> rw [h] at hmod
    · norm_num at hmod
    · omega
  have hbij : (s21.erase p₀).image (fun p => (p ^ 2).divisors.sum id) = t4 := by
    apply Finset.Subset.antisymm
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      have hp_m := Finset.mem_of_mem_erase hp
      have hp_ne := Finset.ne_of_mem_erase hp
      rcases Finset.mem_insert.mp (hs21_map p hp_m) with hq' | ht
      · exact False.elim (hp_ne (hinj hp_m hp₀ (hq'.trans hp₀_eq.symm)))
      · exact ht
    · intro y hy
      rcases Finset.mem_image.mp (by rw [himg_eq]; exact Finset.mem_insert_of_mem hy) with
        ⟨p, hp, rfl⟩
      have hp_ne : p ≠ p₀ := by rintro rfl; rw [hp₀_eq] at hy; exact hq_not_mem hy
      exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hp_ne, hp⟩, rfl⟩
  have hcop_q : Nat.Coprime p₀ (q + 1) :=
    hp₀_p.coprime_iff_not_dvd.mpr (not_dvd_succ_of_eq_sq_add_self_add_one hp₀_p hp₀_odd hq_eq)
  have hcop_s2 : Nat.Coprime p₀ (∏ p ∈ s2, (p ^ 2).divisors.sum id) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    refine hp₀_p.coprime_iff_not_dvd.mpr ?_
    rw [sigma_sq_eq p (hs2_prime p hp)]
    intro hdvd
    exact prime_mod_three_ne_two_of_dvd_sq_add_self_add_one hp₀_p hdvd hp₀_m3
  have hcop_t4p : Nat.Coprime p₀ (∏ r ∈ t4_prime, (r ^ 4).divisors.sum id) := by
    refine Nat.Coprime.prod_right fun r hr => ?_
    refine hp₀_p.coprime_iff_not_dvd.mpr ?_
    intro hdvd
    have heq : p₀ = (r ^ 4).divisors.sum id :=
      (Nat.prime_dvd_prime_iff_eq hp₀_p (ht4p_s4_prime r hr)).mp hdvd
    rw [sigma_four_eq r (ht4_prime r (ht4_sub hr))] at heq
    exact not_prime_s4_sq_add_self_add_one (ht4_prime r (ht4_sub hr)).two_le
      (by rw [← heq, ← hq_eq]; exact hq_prime)
  have hdvd_rem : p₀ ^ 2 ∣ ∏ r ∈ t4 \ t4_prime, (r ^ 4).divisors.sum id := by
    have hsplit :
        (∏ r ∈ t4, (r ^ 4).divisors.sum id) =
        (∏ r ∈ t4_prime, (r ^ 4).divisors.sum id) *
        (∏ r ∈ t4 \ t4_prime, (r ^ 4).divisors.sum id) := by
      rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset ht4_sub]
    have hdp := hdvd_prod p₀ hp₀
    rw [hsplit] at hdp
    have hcop_all := ((hcop_q.mul_right hcop_s2).mul_right hcop_t4p).pow_left 2
    exact hcop_all.dvd_of_dvd_mul_left (by convert hdp using 1; ring)
  have hcard_lt : t4_prime.card < t4.card := by
    have hne : (t4 \ t4_prime).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.prod_empty] at hdvd_rem
      have hle : p₀ ^ 2 ≤ 1 := Nat.le_of_dvd (by decide) hdvd_rem
      have := hp₀_p.two_le; nlinarith
    have hpos : 0 < (t4 \ t4_prime).card := Finset.card_pos.mpr hne
    have hsum := Finset.card_sdiff_add_card_eq_card ht4_sub
    omega
  have hdisj : Disjoint s21 (t4_prime.image fun r => (r ^ 4).divisors.sum id) := by
    rw [Finset.disjoint_left]
    intro p hp hmem
    rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
    have hcomp : ¬ ((p ^ 2).divisors.sum id).Prime := by
      rw [sigma_sq_eq p (hs21_prime p hp), ← heq, sigma_four_eq r (ht4_prime r (ht4_sub hr)),
          s4_factor]
      have hd : d1N r ≠ 1 := by
        unfold d1N
        have h1 : 2 + r ≤ r ^ 2 + 1 := by nlinarith [(ht4_prime r (ht4_sub hr)).two_le]
        omega
      have hq' : qN r ≠ 1 := by
        unfold qN; have := (ht4_prime r (ht4_sub hr)).two_le; omega
      exact Nat.not_prime_mul hd hq'
    exact hcomp (hs21_sq_prime p hp)
  have hge5 : ∀ p ∈ s21 \ hit_comp, 5 ≤ p := by
    intro p hp
    have hp_m := (Finset.mem_sdiff.mp hp).1
    have hp_p := hs21_prime p hp_m
    have hp_o := hs21_odd p hp_m
    have hp_3 := hs21_mod3 p hp_m
    have := hp_p.two_le
    rcases hp_o with ⟨k, hk⟩
    omega
  have hk_le : s21.card - hit_comp.card ≤ (s21 \ hit_comp).card := by
    have h1 := Finset.card_sdiff_add_card_inter s21 hit_comp
    have h2 : (s21 ∩ hit_comp).card ≤ hit_comp.card := Finset.card_le_card Finset.inter_subset_right
    omega
  have h5_lt : 5 ^ (s21.card - hit_comp.card) < p₀ := by
    have hpdvd := prod_sq_dvd_of_forall_sq_dvd
      (fun p hp => hs21_prime p (Finset.mem_sdiff.mp hp).1) hunhit_dvd
    have hpos : 0 < (q + 1) / 2 := by rw [hq_eq]; omega
    have hle := Nat.le_of_dvd hpos hpdvd
    have hsq : (∏ p ∈ s21 \ hit_comp, p) ^ 2 = ∏ p ∈ s21 \ hit_comp, p ^ 2 := by
      rw [Finset.prod_pow]
    have hlt_half : (q + 1) / 2 < p₀ ^ 2 := by
      rw [hq_eq]
      have hge11 : 11 ≤ p₀ := by omega
      have : p₀ ^ 2 + p₀ + 2 < 2 * p₀ ^ 2 := by nlinarith
      omega
    have hprod_lt : (∏ p ∈ s21 \ hit_comp, p) < p₀ := by
      have : (∏ p ∈ s21 \ hit_comp, p) ^ 2 < p₀ ^ 2 := by
        rw [hsq]; exact lt_of_le_of_lt hle hlt_half
      nlinarith
    have h5_le : 5 ^ (s21 \ hit_comp).card ≤ ∏ p ∈ s21 \ hit_comp, p := by
      calc 5 ^ (s21 \ hit_comp).card
          = ∏ _p ∈ s21 \ hit_comp, 5 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ s21 \ hit_comp, p := Finset.prod_le_prod (fun p hp => hge5 p hp)
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk_le) (lt_of_le_of_lt h5_le hprod_lt)
  have h25_lt : 25 ^ (s21.card - hit_comp.card) < q := by
    have hsq : 25 ^ (s21.card - hit_comp.card) = (5 ^ (s21.card - hit_comp.card)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hlt_sq : (5 ^ (s21.card - hit_comp.card)) ^ 2 < p₀ ^ 2 := Nat.pow_lt_pow_left h5_lt (by decide)
    rw [hsq, hq_eq]; omega
  exact ⟨p₀, hp₀, hp₀_eq, hp₀_m12, hbij, hdvd_rem, hcard_lt, hdisj, h5_lt, h25_lt⟩

end RedBExtremalMasterTheorem
