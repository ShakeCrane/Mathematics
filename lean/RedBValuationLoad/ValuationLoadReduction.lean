import Mathlib

/-!
# Structural Reduction for `L-odd-perfect-red-b-valuation-load-no-three`

Target:
  `∀ n : ℕ, Odd n → n.Perfect → ¬ 3 ∣ n →`
  `  11 * n.primeFactors.card ≤ 4 * (∑ p ∈ n.primeFactors, n.factorization p) + 8`

Key decomposition:
1. `no_three_s2_mod_three`: every prime `p ∣ n` with `v_p(n) = 2` satisfies `p % 3 = 2`
   (since `p % 3 = 1` implies `3 ∣ p^2 + p + 1 = σ(p^2) ∣ 2n`, contradicting `¬ 3 ∣ n`).
2. `prime_dvd_sq_add_self_add_one_mod_three`: any prime `r ≠ 3` dividing `p^2 + p + 1`
   satisfies `r % 3 = 1`, hence cannot lie in `S_2 = {p ∣ n : v_p(n) = 2}`.
3. `load_ineq_of_s2_empty`: if `S_2 = ∅` (at most one prime `q` has `v_q(n) < 4`, namely
   the Euler prime with `v_q(n) ≥ 1`), then `11 * ω(n) ≤ 4 * Ω(n) + 8` holds unconditionally.
-/

namespace RedBValuationLoadNoThreeReduction

/-- If `p % 3 = 1`, then `3 ∣ p^2 + p + 1`. -/
lemma three_dvd_sq_add_self_add_one_of_mod_one {p : ℕ} (hp : p % 3 = 1) :
    3 ∣ p ^ 2 + p + 1 := by
  have h : (p ^ 2 + p + 1) % 3 = 0 := by
    have : ((p ^ 2 + p + 1 : ℕ) : ZMod 3) = 0 := by
      push_cast
      have hpz : (p : ZMod 3) = 1 := by
        rw [← ZMod.natCast_mod p 3, hp]; norm_num
      rw [hpz]; decide
    exact (ZMod.natCast_eq_zero_iff _ _).1 this |> Nat.mod_eq_zero_of_dvd
  exact Nat.dvd_of_mod_eq_zero h

/-- Any prime `r ≠ 3` dividing `p^2 + p + 1` satisfies `r % 3 = 1`. -/
theorem prime_dvd_sq_add_self_add_one_mod_three
    {p r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) (hdvd : r ∣ p ^ 2 + p + 1) :
    r % 3 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have hquad : (p : ZMod r) ^ 2 + (p : ZMod r) + 1 = 0 := by
    have h0 : ((p ^ 2 + p + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hdvd
    push_cast at h0
    exact h0
  have hcube : (p : ZMod r) ^ 3 = 1 := by
    have hfac : ((p : ZMod r) - 1) * ((p : ZMod r) ^ 2 + (p : ZMod r) + 1) =
        (p : ZMod r) ^ 3 - 1 := by ring
    rw [hquad, mul_zero] at hfac
    exact sub_eq_zero.mp hfac.symm
  have hne1 : (p : ZMod r) ≠ 1 := by
    intro h1
    rw [h1] at hquad
    have h3z : (3 : ZMod r) = 0 := by linear_combination hquad
    have h3dvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).1 h3z
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 3)).1 h3dvd)
  have hord : orderOf (p : ZMod r) = 3 := by
    have hdvd3 : orderOf (p : ZMod r) ∣ 3 := orderOf_dvd_of_pow_eq_one hcube
    have hne1_ord : orderOf (p : ZMod r) ≠ 1 := fun h => hne1 (orderOf_eq_one_iff.mp h)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).1 hdvd3 with h1 | h3
    · exact absurd h1 hne1_ord
    · exact h3
  have hp_ne0 : (p : ZMod r) ≠ 0 := by
    intro h0; rw [h0] at hcube; norm_num at hcube
  have hcard : 3 ∣ r - 1 := by
    have hu : (p : ZMod r) ∈ (Units.mk0 (p : ZMod r) hp_ne0 |> fun u => Set.singleton (u : ZMod r)) := rfl
    have hord_u : orderOf (Units.mk0 (p : ZMod r) hp_ne0) = 3 := by
      rw [← orderOf_units]; exact hord
    rw [← hord_u]
    have := orderOf_dvd_card (x := Units.mk0 (p : ZMod r) hp_ne0)
    rwa [ZMod.card_units] at this
  have hr_ge2 : 2 ≤ r := hr.two_le
  omega

/-- Pure combinatorial closure of `S_2 = ∅`: if at most one prime in `s` has weight `< 4`
    (and every prime in `s` has weight `≥ 1`), then `11 * s.card ≤ 4 * (∑ p ∈ s, w p) + 8`. -/
theorem load_ineq_of_s2_empty {s : Finset ℕ} {w : ℕ → ℕ}
    (hpos : ∀ p ∈ s, 1 ≤ w p)
    (hlow : (s.filter (fun p => w p < 4)).card ≤ 1) :
    11 * s.card ≤ 4 * (∑ p ∈ s, w p) + 8 := by
  let s_low := s.filter (fun p => w p < 4)
  let s_hi := s.filter (fun p => ¬ w p < 4)
  have hlow' : s_low.card ≤ 1 := hlow
  have hcard : s.card = s_low.card + s_hi.card := by
    simpa [s_low, s_hi] using (Finset.card_filter_add_card_filter_not (s := s) (p := fun p => w p < 4)).symm
  have hsum : ∑ p ∈ s, w p = ∑ p ∈ s_low, w p + ∑ p ∈ s_hi, w p := by
    simpa [s_low, s_hi] using (Finset.sum_filter_add_sum_filter_not s (fun p => w p < 4) w).symm
  have hlo_sum : s_low.card ≤ ∑ p ∈ s_low, w p := by
    calc s_low.card = ∑ _p ∈ s_low, 1 := by simp
      _ ≤ ∑ p ∈ s_low, w p := Finset.sum_le_sum (fun p hp => hpos p (Finset.mem_filter.mp hp).1)
  have hhi_sum : 4 * s_hi.card ≤ ∑ p ∈ s_hi, w p := by
    calc 4 * s_hi.card = ∑ _p ∈ s_hi, 4 := by simp [mul_comm]
      _ ≤ ∑ p ∈ s_hi, w p := Finset.sum_le_sum (fun p hp => by
          have := (Finset.mem_filter.mp hp).2; omega)
  omega

/-- If `n` is odd perfect and `3 ∤ n`, every prime `p ∣ n` with `v_p(n) = 2` satisfies
    `p % 3 = 2`, and every prime factor `r` of `p^2 + p + 1` divides `n` and satisfies
    `r % 3 = 1` (hence `v_r(n) ≠ 2`). -/
theorem no_three_s2_mod_three {n p : ℕ}
    (hodd : Odd n) (hperf : n.Perfect) (hno3 : ¬ 3 ∣ n)
    (hp_mem : p ∈ n.primeFactors) (hfp : n.factorization p = 2) :
    p % 3 = 2 ∧
      ∀ r ∈ (p ^ 2 + p + 1).primeFactors, r ∈ n.primeFactors ∧ r % 3 = 1 ∧ n.factorization r ≠ 2 := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne3 : p ≠ 3 := fun h => hno3 (h ▸ hp_dvd)
  have hp2_dvd : p ^ 2 ∣ n := by rw [← hfp]; exact Nat.ordProj_dvd n p
  set m := n / p ^ 2
  have hn_eq : n = p ^ 2 * m := (Nat.mul_div_cancel' hp2_dvd).symm
  have hcop_pm : Nat.Coprime (p ^ 2) m := by
    apply Nat.Coprime.pow_left 2
    rw [hp_prime.coprime_iff_not_dvd]
    intro hdvd
    have h3 : p ^ 3 ∣ n := by
      rcases hdvd with ⟨k, hk⟩
      exact ⟨k, by rw [hn_eq, hk]; ring⟩
    have hle := (hp_prime.pow_dvd_iff_le_factorization hn_ne).1 h3
    omega
  have hsig_n : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  have hsig_p2 : ∑ d ∈ (p ^ 2).divisors, d = p ^ 2 + p + 1 := by
    rw [Nat.divisors_prime_pow hp_prime]
    simp [Finset.sum_range_succ]; ring
  have hsig_dvd_2n : p ^ 2 + p + 1 ∣ 2 * n := by
    refine ⟨∑ d ∈ m.divisors, d, ?_⟩
    rw [← hsig_n, hn_eq, Nat.Coprime.sum_divisors_mul hcop_pm, hsig_p2]
  have hp_mod_ne0 : p % 3 ≠ 0 := fun h0 => hp_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).1 (Nat.dvd_of_mod_eq_zero h0)).symm
  have hp_mod_ne1 : p % 3 ≠ 1 := by
    intro h1
    have h3_dvd_2n : 3 ∣ 2 * n := dvd_trans (three_dvd_sq_add_self_add_one_of_mod_one h1) hsig_dvd_2n
    have h3_dvd_n : 3 ∣ n := (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n
    exact hno3 h3_dvd_n
  have hp_mod2 : p % 3 = 2 := by omega
  refine ⟨hp_mod2, ?_⟩
  have hrec : ∀ {q : ℕ}, q ∈ n.primeFactors → n.factorization q = 2 → q % 3 = 2 := by
    intro q hq_mem hfq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hq_dvd : q ∣ n := Nat.dvd_of_mem_primeFactors hq_mem
    have hq_ne3 : q ≠ 3 := fun h => hno3 (h ▸ hq_dvd)
    have hq2_dvd : q ^ 2 ∣ n := by rw [← hfq]; exact Nat.ordProj_dvd n q
    set mq := n / q ^ 2
    have hnq_eq : n = q ^ 2 * mq := (Nat.mul_div_cancel' hq2_dvd).symm
    have hcop_q : Nat.Coprime (q ^ 2) mq := by
      apply Nat.Coprime.pow_left 2
      rw [hq_prime.coprime_iff_not_dvd]
      intro hdvd
      have h3 : q ^ 3 ∣ n := by
        rcases hdvd with ⟨k, hk⟩
        exact ⟨k, by rw [hnq_eq, hk]; ring⟩
      have hle := (hq_prime.pow_dvd_iff_le_factorization hn_ne).1 h3
      omega
    have hsig_q2 : ∑ d ∈ (q ^ 2).divisors, d = q ^ 2 + q + 1 := by
      rw [Nat.divisors_prime_pow hq_prime]
      simp [Finset.sum_range_succ]; ring
    have hsig_q_dvd : q ^ 2 + q + 1 ∣ 2 * n := by
      refine ⟨∑ d ∈ mq.divisors, d, ?_⟩
      rw [← hsig_n, hnq_eq, Nat.Coprime.sum_divisors_mul hcop_q, hsig_q2]
    have hq_ne0 : q % 3 ≠ 0 := fun h0 => hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq_prime).1 (Nat.dvd_of_mod_eq_zero h0)).symm
    have hq_ne1 : q % 3 ≠ 1 := by
      intro h1
      have h3_dvd_2n : 3 ∣ 2 * n := dvd_trans (three_dvd_sq_add_self_add_one_of_mod_one h1) hsig_q_dvd
      exact hno3 ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_dvd_2n)
    omega
  intro r hr_mem
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  have hr_dvd_sig : r ∣ p ^ 2 + p + 1 := Nat.dvd_of_mem_primeFactors hr_mem
  have hr_dvd_2n : r ∣ 2 * n := dvd_trans hr_dvd_sig hsig_dvd_2n
  have hr_ne2 : r ≠ 2 := by
    intro h2
    have h2n : 2 ∣ p ^ 2 + p + 1 := h2 ▸ hr_dvd_sig
    have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
    rcases hp_odd with ⟨k, rfl⟩
    have : (2 * k + 1) ^ 2 + (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 3 * k + 1) + 1 := by ring
    omega
  have hr_cop2 : Nat.Coprime r 2 := (Nat.coprime_primes hr_prime Nat.prime_two).2 hr_ne2
  have hr_dvd_n : r ∣ n := hr_cop2.dvd_of_dvd_mul_left hr_dvd_2n
  have hr_in_n : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hr_dvd_n, hn_ne⟩
  have hr_ne3 : r ≠ 3 := fun h => hno3 (h ▸ hr_dvd_n)
  have hr_mod1 : r % 3 = 1 := prime_dvd_sq_add_self_add_one_mod_three hr_prime hr_ne3 hr_dvd_sig
  have hr_fac_ne2 : n.factorization r ≠ 2 := by
    intro hfr
    have := hrec hr_in_n hfr
    omega
  exact ⟨hr_in_n, hr_mod1, hr_fac_ne2⟩

/-- Master bipartite supply reduction for `L-odd-perfect-red-b-valuation-load-no-three`:
    If `s` is partitioned into `s2` (weight `2`), `s_hi` (weight `≥ 4`), and at most one
    Euler prime `s_e` (weight `≥ 1`), and the total valuation supply on `s_hi ∪ s_e`
    satisfies `12 * s2.card + 1 ≤ 5 * (∑ r ∈ s_hi ∪ s_e, w r)`, then the full target
    inequality `11 * s.card ≤ 4 * (∑ p ∈ s, w p) + 8` holds unconditionally. -/
theorem load_ineq_of_supply_bound {s s2 s_hi s_e : Finset ℕ} {w : ℕ → ℕ}
    (hpart : s = s2 ∪ (s_hi ∪ s_e))
    (hdisj_2 : Disjoint s2 (s_hi ∪ s_e))
    (hdisj_he : Disjoint s_hi s_e)
    (h2 : ∀ p ∈ s2, w p = 2)
    (hhi : ∀ r ∈ s_hi, 4 ≤ w r)
    (he_pos : ∀ q ∈ s_e, 1 ≤ w q)
    (he_card : s_e.card ≤ 1)
    (hsupply : 12 * s2.card + 1 ≤ 5 * (∑ r ∈ s_hi ∪ s_e, w r)) :
    11 * s.card ≤ 4 * (∑ p ∈ s, w p) + 8 := by
  have hcard : s.card = s2.card + s_hi.card + s_e.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj_2, Finset.card_union_of_disjoint hdisj_he]
    omega
  have hsum : ∑ p ∈ s, w p = (∑ p ∈ s2, w p) + (∑ r ∈ s_hi, w r) + (∑ q ∈ s_e, w q) := by
    rw [hpart, Finset.sum_union hdisj_2, Finset.sum_union hdisj_he]
    omega
  have hsum_he : ∑ r ∈ s_hi ∪ s_e, w r = (∑ r ∈ s_hi, w r) + (∑ q ∈ s_e, w q) :=
    Finset.sum_union hdisj_he
  have hsum_s2 : ∑ p ∈ s2, w p = 2 * s2.card := by
    calc ∑ p ∈ s2, w p = ∑ _p ∈ s2, 2 := Finset.sum_congr rfl (fun p hp => h2 p hp)
      _ = 2 * s2.card := by simp [mul_comm]
  have hsum_hi : 4 * s_hi.card ≤ ∑ r ∈ s_hi, w r := by
    calc 4 * s_hi.card = ∑ _r ∈ s_hi, 4 := by simp [mul_comm]
      _ ≤ ∑ r ∈ s_hi, w r := Finset.sum_le_sum (fun r hr => hhi r hr)
  have hsum_e : s_e.card ≤ ∑ q ∈ s_e, w q := by
    calc s_e.card = ∑ _q ∈ s_e, 1 := by simp
      _ ≤ ∑ q ∈ s_e, w q := Finset.sum_le_sum (fun q hq => he_pos q hq)
  have h_e_bound : 5 * (∑ q ∈ s_e, w q) ≤ 16 * (∑ q ∈ s_e, w q) - 44 * s_e.card + 33 := by
    rcases Nat.eq_zero_or_pos s_e.card with h0 | hpos_e
    · have hse_empty : s_e = ∅ := Finset.card_eq_zero.mp h0
      simp [hse_empty]
    · have h1 : s_e.card = 1 := by omega
      omega
  omega

/-- For any odd perfect `n` with `3 ∤ n`, the total prime-power multiplicity
    `∑_{p ∈ s2} Ω(p^2 + p + 1)` over all `p ∣ n` with `v_p(n) = 2` is bounded above
    by `∑_{r ∈ t} v_r(n)` where `t = {r ∈ n.primeFactors | r % 3 = 1}` is disjoint from `s2`. -/
theorem s2_omega_sum_le_t_valuation_sum {n : ℕ}
    (hodd : Odd n) (hperf : n.Perfect) (hno3 : ¬ 3 ∣ n) :
    let s2 := n.primeFactors.filter (fun p => n.factorization p = 2)
    let t := n.primeFactors.filter (fun r => r % 3 = 1)
    Disjoint s2 t ∧
      (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) ≤
      ∑ r ∈ t, n.factorization r := by
  intro s2 t
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have hdisj : Disjoint s2 t := by
    rw [Finset.disjoint_left]
    intro p hp2 hpt
    have hp_mem := (Finset.mem_filter.mp hp2).1
    have hfp := (Finset.mem_filter.mp hp2).2
    have hp_mod1 := (Finset.mem_filter.mp hpt).2
    have hp_mod2 := (no_three_s2_mod_three hodd hperf hno3 hp_mem hfp).1
    omega
  refine ⟨hdisj, ?_⟩
  have hsig_n : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  have hprod_eq : ∏ p ∈ s2, (p ^ 2 + p + 1) ∣ 2 * n := by
    have hs2_sub : s2 ⊆ n.primeFactors := Finset.filter_subset _ _
    have hmul_dvd : ∏ p ∈ s2, p ^ 2 ∣ n := by
      have h1 : ∀ p ∈ s2, p ^ 2 = p ^ n.factorization p := fun p hp => by
        rw [(Finset.mem_filter.mp hp).2]
      calc ∏ p ∈ s2, p ^ 2
          = ∏ p ∈ s2, p ^ n.factorization p := Finset.prod_congr rfl h1
        _ ∣ ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
            Finset.prod_dvd_prod_of_subset _ _ _ hs2_sub
        _ = n := (Nat.prod_primeFactors_pow_factorization hn_ne).symm
    set rest := n / ∏ p ∈ s2, p ^ 2
    have hn_split : n = (∏ p ∈ s2, p ^ 2) * rest := (Nat.mul_div_cancel' hmul_dvd).symm
    have hcop_rest : Nat.Coprime (∏ p ∈ s2, p ^ 2) rest := by
      apply Nat.Coprime.prod_left
      intro p hp
      have hp_mem := (Finset.mem_filter.mp hp).1
      have hfp := (Finset.mem_filter.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      apply Nat.Coprime.pow_left 2
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have h3 : p ^ 3 ∣ n := by
        have hp2_dvd_prod : p ^ 2 ∣ ∏ q ∈ s2, q ^ 2 := Finset.dvd_prod_of_mem _ hp
        rcases hp2_dvd_prod with ⟨a, ha⟩
        rcases hdvd with ⟨b, hb⟩
        exact ⟨a * b, by rw [hn_split, ha, hb]; ring⟩
      have hle := (hp_prime.pow_dvd_iff_le_factorization hn_ne).1 h3
      omega
    have hsig_prod : ∑ d ∈ (∏ p ∈ s2, p ^ 2).divisors, d = ∏ p ∈ s2, (p ^ 2 + p + 1) := by
      have hpair : (s2 : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) := by
        intro p hp q hq hpq
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        exact ((Nat.coprime_primes hpp hqp).2 hpq).pow 2 2
      have hmul : ∀ (U : Finset ℕ), (U : Set ℕ).Pairwise (fun p q => Nat.Coprime (p ^ 2) (q ^ 2)) →
          ∑ d ∈ (∏ p ∈ U, p ^ 2).divisors, d = ∏ p ∈ U, ∑ d ∈ (p ^ 2).divisors, d := by
        intro U
        induction U using Finset.induction with
        | empty => intro _; simp
        | @insert a U ha ih =>
          intro hpU
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ U, p ^ 2) := by
            apply Nat.Coprime.prod_right
            intro q hq
            exact hpU (by simp) (by simp [hq]) (fun h => ha (h ▸ hq))
          rw [Nat.Coprime.sum_divisors_mul hcop, ih (hpU.mono (by intro x hx; simp [hx]))]
      rw [hmul s2 hpair]
      apply Finset.prod_congr rfl
      intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      rw [Nat.divisors_prime_pow hpp]
      simp [Finset.sum_range_succ]; ring
    refine ⟨∑ d ∈ rest.divisors, d, ?_⟩
    rw [← hsig_n, hn_split, Nat.Coprime.sum_divisors_mul hcop_rest, hsig_prod]
  have hfac_sum : ∀ r ∈ t, (∑ p ∈ s2, (p ^ 2 + p + 1).factorization r) ≤ n.factorization r := by
    intro r hr_t
    have hr_mem := (Finset.mem_filter.mp hr_t).1
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hr_ne2 : r ≠ 2 := by
      intro h2; subst h2
      have := (Finset.mem_filter.mp hr_t).2; omega
    have hprod_ne : (∏ p ∈ s2, (p ^ 2 + p + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero _)
    have hle := (Nat.factorization_le_iff_dvd hprod_ne (mul_ne_zero (by decide) hn_ne)).2 hprod_eq r
    have hsum_fac : ∀ (U : Finset ℕ), (∏ p ∈ U, (p ^ 2 + p + 1)).factorization r = ∑ p ∈ U, (p ^ 2 + p + 1).factorization r := by
      intro U
      induction U using Finset.induction with
      | empty => simp
      | @insert a U ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha,
          Nat.factorization_mul (Nat.succ_ne_zero _) (Finset.prod_ne_zero_iff.mpr (fun p _ => Nat.succ_ne_zero _)),
          Finsupp.add_apply, ih]
    rw [hsum_fac s2] at hle
    have h2n_fac : (2 * n).factorization r = n.factorization r := by
      rw [Nat.factorization_mul (by decide) hn_ne, Finsupp.add_apply]
      have h0 : (2 : ℕ).factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd (fun h => hr_ne2 ((Nat.prime_dvd_prime_iff_eq hr_prime Nat.prime_two).1 h))
      omega
    rwa [h2n_fac] at hle
  calc ∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r
      ≤ ∑ p ∈ s2, ∑ r ∈ t, (p ^ 2 + p + 1).factorization r := by
        apply Finset.sum_le_sum
        intro p hp
        have hsub : (p ^ 2 + p + 1).primeFactors ⊆ t := by
          intro r hr
          have hp_mem := (Finset.mem_filter.mp hp).1
          have hfp := (Finset.mem_filter.mp hp).2
          have hinfo := (no_three_s2_mod_three hodd hperf hno3 hp_mem hfp).2 r hr
          exact Finset.mem_filter.mpr ⟨hinfo.1, hinfo.2.1⟩
        exact Finset.sum_le_sum_of_subset hsub
    _ = ∑ r ∈ t, ∑ p ∈ s2, (p ^ 2 + p + 1).factorization r := Finset.sum_comm
    _ ≤ ∑ r ∈ t, n.factorization r := Finset.sum_le_sum hfac_sum

/-- End-to-end reduction for `L-odd-perfect-red-b-valuation-load-no-three`:
    For any odd perfect `n` with `3 ∤ n`, if the total prime-power multiplicity
    of `p^2 + p + 1` over `s2 = {p ∣ n : v_p(n) = 2}` satisfies
    `12 * s2.card + 1 ≤ 5 * ∑_{p ∈ s2} Ω(p^2 + p + 1)`,
    then the full official target inequality holds:
    `11 * n.primeFactors.card ≤ 4 * (∑ p ∈ n.primeFactors, n.factorization p) + 8`. -/
theorem load_ineq_of_s2_omega_bound {n : ℕ}
    (hodd : Odd n) (hperf : n.Perfect) (hno3 : ¬ 3 ∣ n)
    (homega :
      let s2 := n.primeFactors.filter (fun p => n.factorization p = 2)
      12 * s2.card + 1 ≤
        5 * (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r)) :
    11 * n.primeFactors.card ≤ 4 * (∑ p ∈ n.primeFactors, n.factorization p) + 8 := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  set s := n.primeFactors
  set s2 := s.filter (fun p => n.factorization p = 2)
  set s_e := s.filter (fun p => Odd (n.factorization p))
  set s_hi := s.filter (fun p => Even (n.factorization p) ∧ 4 ≤ n.factorization p)
  set t := s.filter (fun r => r % 3 = 1)
  have hpart : s = s2 ∪ (s_hi ∪ s_e) := by
    ext p
    simp only [s2, s_hi, s_e, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      have hp_pos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
      rcases Nat.even_or_odd (n.factorization p) with hev | hod
      · rcases hev with ⟨k, hk⟩
        by_cases hk1 : k = 1
        · exact Or.inl ⟨hp, by omega⟩
        · exact Or.inr (Or.inl ⟨hp, ⟨k, hk⟩, by omega⟩)
      · exact Or.inr (Or.inr ⟨hp, hod⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj_2 : Disjoint s2 (s_hi ∪ s_e) := by
    rw [Finset.disjoint_left]
    intro p hp2 hp'
    have hfp2 := (Finset.mem_filter.mp hp2).2
    simp only [s_hi, s_e, Finset.mem_union, Finset.mem_filter] at hp'
    rcases hp' with ⟨_, _, hge4⟩ | ⟨_, hod⟩
    · omega
    · rw [hfp2] at hod; exact absurd hod (by decide)
  have hdisj_he : Disjoint s_hi s_e := by
    rw [Finset.disjoint_left]
    intro p hphi hpe
    have hev := (Finset.mem_filter.mp hphi).2.1
    have hod := (Finset.mem_filter.mp hpe).2
    exact (Nat.not_odd_iff_even.mpr hev) hod
  have he_card : s_e.card ≤ 1 := by
    by_contra hgt
    have h2 : 1 < s_e.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp h2
    have hpm := (Finset.mem_filter.mp hp).1
    have hqm := (Finset.mem_filter.mp hq).1
    have hpo := (Finset.mem_filter.mp hp).2
    have hqo := (Finset.mem_filter.mp hq).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hpm)
    have hq_odd : Odd q := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hqm)
    have heven_sig : ∀ {r : ℕ}, r.Prime → Odd r → Odd (n.factorization r) →
        2 ∣ ∑ d ∈ (r ^ n.factorization r).divisors, d := by
      intro r hr hr_odd ⟨k, hk⟩
      rw [hk, Nat.divisors_prime_pow hr, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hcard_even : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      have hmod2 : (∑ x ∈ Finset.range (2 * k + 1 + 1), r ^ x) % 2 = 0 := by
        have hsum1 : ∑ x ∈ Finset.range (2 * k + 1 + 1), r ^ x % 2 =
            ∑ _x ∈ Finset.range (2 * k + 1 + 1), 1 := by
          apply Finset.sum_congr rfl
          intro x _
          rcases hr_odd with ⟨m, rfl⟩
          rw [Nat.pow_mod]; norm_num
        rw [Finset.sum_nat_mod, hsum1]
        simp [Finset.sum_const]; omega
      exact Nat.dvd_of_mod_eq_zero hmod2
    have hcop_pq : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
      ((Nat.coprime_primes hpp hqp).2 hpq).pow _ _
    have hpq_dvd : p ^ n.factorization p * q ^ n.factorization q ∣ n := by
      have hd1 := Nat.ordProj_dvd n p
      have hd2 := Nat.ordProj_dvd n q
      exact hcop_pq.mul_dvd_of_dvd_of_dvd hd1 hd2
    set rest := n / (p ^ n.factorization p * q ^ n.factorization q)
    have hn_eq : n = p ^ n.factorization p * q ^ n.factorization q * rest :=
      (Nat.mul_div_cancel' hpq_dvd).symm
    have hcop_rest : Nat.Coprime (p ^ n.factorization p * q ^ n.factorization q) rest := by
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        rw [hpp.coprime_iff_not_dvd]
        intro hd
        have h1 : p ^ (n.factorization p + 1) ∣ n := by
          rcases hd with ⟨c, hc⟩
          exact ⟨q ^ n.factorization q * c, by rw [pow_succ]; calc n = p ^ n.factorization p * q ^ n.factorization q * rest := hn_eq
            _ = p ^ n.factorization p * q ^ n.factorization q * (p * c) := by rw [hc]
            _ = p ^ n.factorization p * p * (q ^ n.factorization q * c) := by ac_rfl⟩
        have hle := (hpp.pow_dvd_iff_le_factorization hn_ne).1 h1
        omega
      · apply Nat.Coprime.pow_left
        rw [hqp.coprime_iff_not_dvd]
        intro hd
        have h1 : q ^ (n.factorization q + 1) ∣ n := by
          rcases hd with ⟨c, hc⟩
          exact ⟨p ^ n.factorization p * c, by rw [pow_succ]; calc n = p ^ n.factorization p * q ^ n.factorization q * rest := hn_eq
            _ = p ^ n.factorization p * q ^ n.factorization q * (q * c) := by rw [hc]
            _ = q ^ n.factorization q * q * (p ^ n.factorization p * c) := by ac_rfl⟩
        have hle := (hqp.pow_dvd_iff_le_factorization hn_ne).1 h1
        omega
    have hsig_n : ∑ d ∈ n.divisors, d = 2 * n :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
    have h4_dvd_2n : 4 ∣ 2 * n := by
      rw [← hsig_n, hn_eq, Nat.Coprime.sum_divisors_mul hcop_rest,
        Nat.Coprime.sum_divisors_mul hcop_pq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul (heven_sig hpp hp_odd hpo) (heven_sig hqp hq_odd hqo)) _
    rcases hodd with ⟨m, rfl⟩
    omega
  obtain ⟨hdisj_2t, hsupply_t⟩ := s2_omega_sum_le_t_valuation_sum hodd hperf hno3
  have ht_sub : t ⊆ s_hi ∪ s_e := by
    intro r hr_t
    have hr_mem : r ∈ s := (Finset.mem_filter.mp hr_t).1
    have hr_not_s2 : r ∉ s2 := fun h2 => Finset.disjoint_left.mp hdisj_2t h2 hr_t
    have hunion : r ∈ s2 ∪ (s_hi ∪ s_e) := hpart ▸ hr_mem
    rcases Finset.mem_union.mp hunion with h2 | hrest
    · exact absurd h2 hr_not_s2
    · exact hrest
  have ht_le : ∑ r ∈ t, n.factorization r ≤ ∑ r ∈ s_hi ∪ s_e, n.factorization r :=
    Finset.sum_le_sum_of_subset ht_sub
  exact load_ineq_of_supply_bound hpart hdisj_2 hdisj_he
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun r hr => (Finset.mem_filter.mp hr).2.2)
    (fun q hq => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
      rw [Nat.support_factorization]; exact (Finset.mem_filter.mp hq).1)))
    he_card
    (by
      have hsupply_t' :
          (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) ≤
            ∑ r ∈ t, n.factorization r := hsupply_t
      have homega' :
          12 * s2.card + 1 ≤
            5 * (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) := homega
      omega)

/-- Sharper reduction preserving the two surplus terms dropped by
`load_ineq_of_s2_omega_bound`:
1. every prime `r ∈ s_hi ∩ t` with `v_r(n) > 4` contributes `11 * (v_r(n) - 4)` extra
   (on the `4×` scale);
2. every prime `r ∈ s_hi \ t` (i.e. `r ≡ 2 (mod 3)`, `v_r(n) ≥ 4`) contributes
   `16 * v_r(n) - 44 ≥ 20` extra (on the `4×` scale). -/
theorem load_ineq_of_s2_omega_and_excess_bound {n : ℕ}
    (hodd : Odd n) (hperf : Nat.Perfect n) (hno3 : ¬ 3 ∣ n)
    (homega :
      let s := n.primeFactors
      let s2 := s.filter (fun p => n.factorization p = 2)
      let s_hi := s.filter (fun p => Even (n.factorization p) ∧ 4 ≤ n.factorization p)
      let t := s.filter (fun r => r % 3 = 1)
      let s_hi_t := s_hi ∩ t
      let s_hi_2 := s_hi \ t
      12 * s2.card + 44 * s_hi_2.card + 1 ≤
        5 * (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) +
        11 * (∑ r ∈ s_hi_t, (n.factorization r - 4)) +
        16 * (∑ r ∈ s_hi_2, n.factorization r)) :
    11 * n.primeFactors.card ≤ 4 * (n.primeFactors.sum (fun p => n.factorization p)) + 8 := by
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := Nat.ne_of_gt hn_pos
  have heven_of_odd_val : ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
      ∀ r ∈ n.primeFactors, r ≠ q → Even (n.factorization r) := by
    intro q hq hqo r hr hrq
    have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
    have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
    have hq_odd : Odd q := hodd.of_dvd_nat (Nat.mem_primeFactors.mp hq).2.1
    have hr_odd : Odd r := hodd.of_dvd_nat (Nat.mem_primeFactors.mp hr).2.1
    by_contra hre
    have hro : Odd (n.factorization r) := Nat.not_even_iff_odd.mp hre
    have hq_dvd : q ^ n.factorization q ∣ n := Nat.ordProj_dvd n q
    have hr_dvd : r ^ n.factorization r ∣ n := Nat.ordProj_dvd n r
    have hcop_qr : Nat.Coprime (q ^ n.factorization q) (r ^ n.factorization r) :=
      (Nat.coprime_primes hqp hrp |>.mpr hrq.symm).pow _ _
    have hqr_dvd : q ^ n.factorization q * r ^ n.factorization r ∣ n :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_qr hq_dvd hr_dvd
    obtain ⟨m, hm⟩ := hqr_dvd
    have hcop_m : Nat.Coprime (q ^ n.factorization q * r ^ n.factorization r) m := by
      refine Nat.Coprime.mul_left ?_ ?_
      · exact Nat.Coprime.pow_left _ (by
          rw [Nat.Prime.coprime_iff_not_dvd hqp]
          intro hqm
          have hv : n.factorization q + 1 ≤ n.factorization q := by
            have hdiv : q ^ (n.factorization q + 1) ∣ n := by
              rcases hqm with ⟨m', hm'⟩
              refine ⟨r ^ n.factorization r * m', ?_⟩
              rw [pow_succ]; calc n = q ^ n.factorization q * r ^ n.factorization r * m := hm
                _ = q ^ n.factorization q * r ^ n.factorization r * (q * m') := by rw [hm']
                _ = q ^ n.factorization q * q * (r ^ n.factorization r * m') := by ac_rfl
            exact (hqp.pow_dvd_iff_le_factorization hn_ne).mp hdiv
          omega)
      · exact Nat.Coprime.pow_left _ (by
          rw [Nat.Prime.coprime_iff_not_dvd hrp]
          intro hrm
          have hv : n.factorization r + 1 ≤ n.factorization r := by
            have hdiv : r ^ (n.factorization r + 1) ∣ n := by
              rcases hrm with ⟨m', hm'⟩
              refine ⟨q ^ n.factorization q * m', ?_⟩
              rw [pow_succ]; calc n = q ^ n.factorization q * r ^ n.factorization r * m := hm
                _ = q ^ n.factorization q * r ^ n.factorization r * (r * m') := by rw [hm']
                _ = r ^ n.factorization r * r * (q ^ n.factorization q * m') := by ac_rfl
            exact (hrp.pow_dvd_iff_le_factorization hn_ne).mp hdiv
          omega)
    have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
    have h2_q : 2 ∣ ∑ d ∈ (q ^ n.factorization q).divisors, d := by
      rw [Nat.sum_divisors_prime_pow hqp]
      have hpar : ∀ k ∈ Finset.range (n.factorization q + 1), q ^ k % 2 = 1 := by
        intro k _
        rcases hq_odd.pow (n := k) with ⟨t, ht⟩
        omega
      have hmod : (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k) % 2 =
          (n.factorization q + 1) % 2 := by
        rw [Finset.sum_nat_mod]
        calc
          (∑ k ∈ Finset.range (n.factorization q + 1), q ^ k % 2) % 2 =
              (∑ _k ∈ Finset.range (n.factorization q + 1), 1) % 2 := by
                congr 1; exact Finset.sum_congr rfl hpar
          _ = (n.factorization q + 1) % 2 := by simp
      rcases hqo with ⟨a, ha⟩
      omega
    have h2_r : 2 ∣ ∑ d ∈ (r ^ n.factorization r).divisors, d := by
      rw [Nat.sum_divisors_prime_pow hrp]
      have hpar : ∀ k ∈ Finset.range (n.factorization r + 1), r ^ k % 2 = 1 := by
        intro k _
        rcases hr_odd.pow (n := k) with ⟨t, ht⟩
        omega
      have hmod : (∑ k ∈ Finset.range (n.factorization r + 1), r ^ k) % 2 =
          (n.factorization r + 1) % 2 := by
        rw [Finset.sum_nat_mod]
        calc
          (∑ k ∈ Finset.range (n.factorization r + 1), r ^ k % 2) % 2 =
              (∑ _k ∈ Finset.range (n.factorization r + 1), 1) % 2 := by
                congr 1; exact Finset.sum_congr rfl hpar
          _ = (n.factorization r + 1) % 2 := by simp
      rcases hro with ⟨a, ha⟩
      omega
    have h4 : 4 ∣ 2 * n := by
      rw [← hsig_eq, hm, Nat.Coprime.sum_divisors_mul hcop_m,
        Nat.Coprime.sum_divisors_mul hcop_qr]
      exact dvd_mul_of_dvd_left (mul_dvd_mul h2_q h2_r) _
    rcases hodd with ⟨w, hw⟩
    omega
  set s := n.primeFactors
  set s2 := s.filter (fun p => n.factorization p = 2)
  set s_hi := s.filter (fun p => Even (n.factorization p) ∧ 4 ≤ n.factorization p)
  set s_e := s.filter (fun p => Odd (n.factorization p))
  set t := s.filter (fun r => r % 3 = 1)
  set s_hi_t := s_hi ∩ t
  set s_hi_2 := s_hi \ t
  have hval_ne_zero : ∀ p ∈ s, n.factorization p ≠ 0 := by
    intro p hp
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)
  have hcard_se : s_e.card = 1 := by
    by_contra hne
    have hsig_eq : ∑ d ∈ n.divisors, d = 2 * n :=
      (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
    have hzero_or_gt : s_e.card = 0 ∨ 2 ≤ s_e.card := by omega
    rcases hzero_or_gt with h0 | h2
    · have hempty : s_e = ∅ := Finset.card_eq_zero.mp h0
      have hsq : ∀ p ∈ s, Even (n.factorization p) := by
        intro p hp
        by_contra hodd_p
        have hmem : p ∈ s_e := Finset.mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp hodd_p⟩
        rw [hempty] at hmem; exact (Finset.notMem_empty p hmem).elim
      have hsig_odd : Odd (∑ d ∈ n.divisors, d) := by
        have hprod : ∏ p ∈ s, p ^ n.factorization p = n := by
          have := Nat.prod_factorization_pow_eq_self hn_ne
          rw [Finsupp.prod, Nat.support_factorization] at this
          exact this
        have hsig_prod : ∑ d ∈ n.divisors, d = ∏ p ∈ s, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
          have haux : ∀ (u : Finset ℕ), (∀ p ∈ u, p.Prime) →
              ∑ d ∈ (∏ p ∈ u, p ^ n.factorization p).divisors, d =
              ∏ p ∈ u, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
            intro u
            induction u using Finset.induction_on with
            | empty => intro _; simp
            | @insert a u ha ih =>
              intro hu
              have hap : a.Prime := hu a (Finset.mem_insert_self a u)
              have hup : ∀ p ∈ u, p.Prime := fun p hp => hu p (Finset.mem_insert_of_mem hp)
              rw [Finset.prod_insert ha, Finset.prod_insert ha]
              have hcop : Nat.Coprime (a ^ n.factorization a) (∏ p ∈ u, p ^ n.factorization p) := by
                refine Nat.Coprime.prod_right fun p hp => ?_
                have hne : a ≠ p := fun h => ha (h ▸ hp)
                exact ((Nat.coprime_primes hap (hup p hp)).mpr hne).pow _ _
              rw [Nat.Coprime.sum_divisors_mul hcop, ih hup]
              congr 1
              rw [Nat.divisors_prime_pow hap, Finset.sum_map]
              rfl
          nth_rw 1 [← hprod]
          exact haux s (fun p hp => Nat.prime_of_mem_primeFactors hp)
        rw [hsig_prod]
        refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => ?_
        have hp_odd : Odd p := hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
        rcases hsq p hp with ⟨k, hk⟩
        rw [hk]
        have hsum_odd : (∑ j ∈ Finset.range (k + k + 1), p ^ j) % 2 = 1 := by
          rw [Finset.sum_nat_mod]
          have h1 : ∑ j ∈ Finset.range (k + k + 1), p ^ j % 2 =
              ∑ _j ∈ Finset.range (k + k + 1), 1 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases hp_odd with ⟨t, rfl⟩
            rw [Nat.pow_mod]; norm_num
          rw [h1]; simp; omega
        exact Nat.odd_iff.mpr hsum_odd
      rw [hsig_eq] at hsig_odd
      rcases hsig_odd with ⟨k, hk⟩
      omega
    · obtain ⟨q, hq, r, hr, hqr⟩ := Finset.one_lt_card.mp (by omega : 1 < s_e.card)
      have hqe := heven_of_odd_val q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
        r (Finset.mem_filter.mp hr).1 hqr.symm
      exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp hr).2) hqe
  have hpart : s = s2 ∪ (s_hi ∪ s_e) := by
    ext p
    constructor
    · intro hp
      have hpp : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hv0 : n.factorization p ≠ 0 := hval_ne_zero p hp
      by_cases hodd_v : Odd (n.factorization p)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hp, hodd_v⟩))))
      · have hev : Even (n.factorization p) := Nat.not_odd_iff_even.mp hodd_v
        rcases hev with ⟨k, hk⟩
        by_cases hk1 : k = 1
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, by omega⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hp, ⟨k, hk⟩, by omega⟩))))
    · intro hp
      rcases Finset.mem_union.mp hp with h2 | hrest
      · exact (Finset.mem_filter.mp h2).1
      · rcases Finset.mem_union.mp hrest with hhi | he
        · exact (Finset.mem_filter.mp hhi).1
        · exact (Finset.mem_filter.mp he).1
  have hdisj_2 : Disjoint s2 (s_hi ∪ s_e) := by
    rw [Finset.disjoint_left]
    intro p hp2 hprest
    have hv2 : n.factorization p = 2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hprest with hhi | he
    · have := (Finset.mem_filter.mp hhi).2.2; omega
    · rcases (Finset.mem_filter.mp he).2 with ⟨k, hk⟩; omega
  have hdisj_he : Disjoint s_hi s_e := by
    rw [Finset.disjoint_left]
    intro p hhi he
    exact (Nat.not_even_iff_odd.mpr (Finset.mem_filter.mp he).2) (Finset.mem_filter.mp hhi).2.1
  have hcard_eq : s.card = s2.card + s_hi.card + s_e.card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj_2, Finset.card_union_of_disjoint hdisj_he]
    omega
  have hsum_eq :
      ∑ p ∈ s, n.factorization p =
        (∑ p ∈ s2, n.factorization p) +
        (∑ p ∈ s_hi, n.factorization p) +
        (∑ p ∈ s_e, n.factorization p) := by
    rw [hpart, Finset.sum_union hdisj_2, Finset.sum_union hdisj_he]
    omega
  have hs2_sum : ∑ p ∈ s2, n.factorization p = 2 * s2.card := by
    calc ∑ p ∈ s2, n.factorization p
        = ∑ _p ∈ s2, 2 := Finset.sum_congr rfl (fun p hp => (Finset.mem_filter.mp hp).2)
      _ = 2 * s2.card := by simp [mul_comm]
  have hse_sum_ge : 1 ≤ ∑ q ∈ s_e, n.factorization q := by
    calc 1 = s_e.card := hcard_se.symm
      _ = ∑ _q ∈ s_e, 1 := by simp
      _ ≤ ∑ q ∈ s_e, n.factorization q :=
          Finset.sum_le_sum (fun q hq => Nat.pos_of_ne_zero (hval_ne_zero q (Finset.mem_filter.mp hq).1))
  obtain ⟨hdisj_2t, hsupply_t⟩ := s2_omega_sum_le_t_valuation_sum hodd hperf hno3
  have ht_sub : t ⊆ s_hi_t ∪ s_e := by
    intro r hr_t
    have hr_mem : r ∈ s := (Finset.mem_filter.mp hr_t).1
    have hr_not_s2 : r ∉ s2 := fun h2 => Finset.disjoint_left.mp hdisj_2t h2 hr_t
    have hunion : r ∈ s2 ∪ (s_hi ∪ s_e) := hpart ▸ hr_mem
    rcases Finset.mem_union.mp hunion with h2 | hrest
    · exact absurd h2 hr_not_s2
    · rcases Finset.mem_union.mp hrest with hhi | he
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hhi, hr_t⟩))
      · exact Finset.mem_union.mpr (Or.inr he)
  have ht_le :
      ∑ r ∈ t, n.factorization r ≤
        (∑ r ∈ s_hi_t, n.factorization r) + (∑ r ∈ s_e, n.factorization r) := by
    have hdisj_ht_e : Disjoint s_hi_t s_e :=
      Disjoint.mono_left Finset.inter_subset_left hdisj_he
    calc ∑ r ∈ t, n.factorization r
        ≤ ∑ r ∈ s_hi_t ∪ s_e, n.factorization r := Finset.sum_le_sum_of_subset ht_sub
      _ = (∑ r ∈ s_hi_t, n.factorization r) + (∑ r ∈ s_e, n.factorization r) :=
          Finset.sum_union hdisj_ht_e
  have hshi_part : s_hi = s_hi_t ∪ s_hi_2 := by
    ext r; simp only [s_hi_t, s_hi_2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hshi_disj : Disjoint s_hi_t s_hi_2 := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hshi_card : s_hi.card = s_hi_t.card + s_hi_2.card := by
    rw [hshi_part, Finset.card_union_of_disjoint hshi_disj]
  have hshi_sum :
      ∑ r ∈ s_hi, n.factorization r =
        (∑ r ∈ s_hi_t, n.factorization r) + (∑ r ∈ s_hi_2, n.factorization r) := by
    rw [hshi_part, Finset.sum_union hshi_disj]
  have hshi_t_split :
      ∑ r ∈ s_hi_t, n.factorization r =
        4 * s_hi_t.card + ∑ r ∈ s_hi_t, (n.factorization r - 4) := by
    have hge4 : ∀ r ∈ s_hi_t, 4 ≤ n.factorization r := fun r hr =>
      (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2.2
    calc ∑ r ∈ s_hi_t, n.factorization r
        = ∑ r ∈ s_hi_t, (4 + (n.factorization r - 4)) :=
            Finset.sum_congr rfl (fun r hr => by have := hge4 r hr; omega)
      _ = (∑ _r ∈ s_hi_t, 4) + ∑ r ∈ s_hi_t, (n.factorization r - 4) := Finset.sum_add_distrib
      _ = 4 * s_hi_t.card + ∑ r ∈ s_hi_t, (n.factorization r - 4) := by simp [mul_comm]
  have hsupply' :
      (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) ≤
        (∑ r ∈ s_hi_t, n.factorization r) + (∑ r ∈ s_e, n.factorization r) :=
    hsupply_t.trans ht_le
  have homega' :
      12 * s2.card + 44 * s_hi_2.card + 1 ≤
        5 * (∑ p ∈ s2, ∑ r ∈ (p ^ 2 + p + 1).primeFactors, (p ^ 2 + p + 1).factorization r) +
        11 * (∑ r ∈ s_hi_t, (n.factorization r - 4)) +
        16 * (∑ r ∈ s_hi_2, n.factorization r) := homega
  have hS_goal :
      11 * (s2.card + s_hi_t.card + s_hi_2.card + s_e.card) ≤
        4 * (2 * s2.card + (4 * s_hi_t.card + ∑ r ∈ s_hi_t, (n.factorization r - 4)) +
          (∑ r ∈ s_hi_2, n.factorization r) + (∑ q ∈ s_e, n.factorization q)) + 8 := by
    have h1 := hsupply'
    rw [hshi_t_split] at h1
    omega
  rw [hcard_eq, hshi_card, hsum_eq, hs2_sum, hshi_sum, hshi_t_split]
  linarith [hS_goal]

end RedBValuationLoadNoThreeReduction
