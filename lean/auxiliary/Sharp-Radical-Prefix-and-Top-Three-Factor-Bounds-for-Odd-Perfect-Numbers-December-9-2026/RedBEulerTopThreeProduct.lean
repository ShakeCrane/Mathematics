import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace RedBEulerTopThreeProductAux

lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (hodd : Odd p) : 3 ≤ p := by
  have h2 := hp.two_le
  have hne2 : p ≠ 2 := by
    intro h
    subst h
    rcases hodd with ⟨k, hk⟩
    omega
  omega

lemma odd_lt_add_two {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x + 2 ≤ y := by
  rcases hx with ⟨k, rfl⟩
  rcases hy with ⟨l, rfl⟩
  omega

lemma coprime_div_pow_factorization {x p : ℕ} (hp : p.Prime) (hx : x ≠ 0) :
    Nat.Coprime (x / p ^ x.factorization p) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have hpow : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
  have hmul : p ^ (x.factorization p + 1) ∣ x := by
    rcases hdvd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    calc x = p ^ x.factorization p * (x / p ^ x.factorization p) := (Nat.mul_div_cancel' hpow).symm
      _ = p ^ x.factorization p * (p * k) := by rw [hk]
      _ = p ^ (x.factorization p + 1) * k := by rw [pow_succ]; ring
  have hle := (hp.pow_dvd_iff_le_factorization hx).1 hmul
  omega

lemma not_dvd_sq_add_self_add_one {p : ℕ} (hp : p.Prime) : ¬ p ∣ (p ^ 2 + p + 1) := by
  intro h
  have h1 : p ∣ p ^ 2 + p := ⟨p + 1, by ring⟩
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).1 h
  exact hp.not_dvd_one h2

lemma not_dvd_half_succ {p : ℕ} (hp : p.Prime) (hodd : Odd p) : ¬ p ∣ ((p + 1) / 2) := by
  intro h
  have h2 : p ∣ 2 * ((p + 1) / 2) := dvd_mul_of_dvd_right h 2
  have heq : 2 * ((p + 1) / 2) = p + 1 := by
    rcases hodd with ⟨k, rfl⟩
    omega
  rw [heq] at h2
  have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).1 h2
  exact hp.not_dvd_one h1

lemma prime_factor_part_decomp {x p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hx : x ≠ 0) :
    let ep := x.factorization p
    let eq := x.factorization q
    let mx := x / (p ^ ep * q ^ eq)
    mx * (p ^ ep * q ^ eq) = x ∧ Nat.Coprime mx p ∧ Nat.Coprime mx q := by
  intro ep eq mx
  have hcop_pq : Nat.Coprime (p ^ ep) (q ^ eq) :=
    ((Nat.coprime_primes hp hq).2 hpq).pow ep eq
  have hp_dvd : p ^ ep ∣ x := Nat.ordProj_dvd x p
  have hq_dvd : q ^ eq ∣ x := Nat.ordProj_dvd x q
  have hpq_dvd : p ^ ep * q ^ eq ∣ x := hcop_pq.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
  have hmul : mx * (p ^ ep * q ^ eq) = x := Nat.div_mul_cancel hpq_dvd
  have hmx_cop_p : Nat.Coprime mx p := by
    have hdiv : mx ∣ x / p ^ ep := by
      refine ⟨q ^ eq, ?_⟩
      have h1 : p ^ ep * (mx * q ^ eq) = p ^ ep * (x / p ^ ep) := by
        rw [Nat.mul_div_cancel' hp_dvd, ← hmul]; ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ep) h1.symm
    exact (coprime_div_pow_factorization hp hx).coprime_dvd_left hdiv
  have hmx_cop_q : Nat.Coprime mx q := by
    have hdiv : mx ∣ x / q ^ eq := by
      refine ⟨p ^ ep, ?_⟩
      have h1 : q ^ eq * (mx * p ^ ep) = q ^ eq * (x / q ^ eq) := by
        rw [Nat.mul_div_cancel' hq_dvd, ← hmul]; ring
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos eq) h1.symm
    exact (coprime_div_pow_factorization hq hx).coprime_dvd_left hdiv
  exact ⟨hmul, hmx_cop_p, hmx_cop_q⟩

lemma not_both_cycle {p q : ℕ} (_hp : p.Prime) (hq : q.Prime) (hp5 : 5 ≤ p)
    (hqodd : Odd q) (hd1 : p ∣ (q + 1) / 2) (hd2 : q ∣ p ^ 2 + p + 1) : False := by
  have h2q : 2 * ((q + 1) / 2) = q + 1 := by
    rcases hqodd with ⟨k, rfl⟩
    omega
  have h2p_dvd : 2 * p ∣ q + 1 := by
    rcases hd1 with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← h2q, hk]
    ring
  have hq_ge : 2 * p ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) h2p_dvd
  rcases hd2 with ⟨r, hr⟩
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0, mul_zero] at hr
    omega
  have hp_dvd_r1 : p ∣ r + 1 := by
    have hsum : p ∣ (p ^ 2 + p + 1) + r := by
      rw [hr]
      have h1 : q * r + r = (q + 1) * r := by ring
      rw [h1]
      exact dvd_mul_of_dvd_left (dvd_trans (dvd_mul_left p 2) h2p_dvd) r
    have hpp : p ∣ p ^ 2 + p := ⟨p + 1, by ring⟩
    have hrew : (p ^ 2 + p + 1) + r = (p ^ 2 + p) + (r + 1) := by ring
    rw [hrew] at hsum
    exact (Nat.dvd_add_right hpp).1 hsum
  have hr1_ge : p ≤ r + 1 := Nat.le_of_dvd (Nat.succ_pos r) hp_dvd_r1
  have hprod : (2 * p - 1) * (p - 1) ≤ q * r :=
    Nat.mul_le_mul (by omega) (by omega)
  have hlt : p ^ 2 + p + 1 < (2 * p - 1) * (p - 1) := by
    have hp1 : 1 ≤ p := by omega
    have h2p1 : 1 ≤ 2 * p := by omega
    zify [hp1, h2p1]
    nlinarith
  omega

lemma monomial_compare {a b c p1 q1 r1 p2 q2 r2 : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hr : r1 ≤ r2) (hqr : q1 + r1 ≤ q2 + r2) (hpqr : p1 + q1 + r1 ≤ p2 + q2 + r2) :
    a ^ p1 * b ^ q1 * c ^ r1 ≤ a ^ p2 * b ^ q2 * c ^ r2 := by
  have hb : 1 ≤ b := ha.trans hab
  set dr := r2 - r1
  have hr2 : r2 = r1 + dr := by omega
  set dq := (q2 + dr) - q1
  have hq2dr : q2 + dr = q1 + dq := by omega
  have hp1_le : p1 ≤ p2 + dq := by omega
  have h1 : b ^ dr ≤ c ^ dr := Nat.pow_le_pow_left hbc dr
  have h2 : a ^ dq ≤ b ^ dq := Nat.pow_le_pow_left hab dq
  have h3 : a ^ p1 ≤ a ^ (p2 + dq) := Nat.pow_le_pow_right ha hp1_le
  calc a ^ p1 * b ^ q1 * c ^ r1
      ≤ a ^ (p2 + dq) * b ^ q1 * c ^ r1 := by gcongr
    _ = a ^ p2 * (a ^ dq * b ^ q1) * c ^ r1 := by rw [pow_add]; ring
    _ ≤ a ^ p2 * (b ^ dq * b ^ q1) * c ^ r1 := by gcongr
    _ = a ^ p2 * b ^ (q1 + dq) * c ^ r1 := by rw [pow_add]; ring
    _ = a ^ p2 * b ^ (q2 + dr) * c ^ r1 := by rw [← hq2dr]
    _ = a ^ p2 * b ^ q2 * (b ^ dr * c ^ r1) := by rw [pow_add]; ring
    _ ≤ a ^ p2 * b ^ q2 * (c ^ dr * c ^ r1) := by gcongr
    _ = a ^ p2 * b ^ q2 * c ^ r2 := by rw [hr2, pow_add]; ring

lemma monomial_step {a b c m mA mB mC ua wa ub wb uc vc al be ga : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hmA : 1 ≤ mA) (hmB : 1 ≤ mB) (hmC : 1 ≤ mC)
    (hm_ge : mA * mB * mC ≤ m)
    (hA : a ^ 2 < mA * b ^ ub * c ^ uc)
    (hB : b ^ 2 < mB * a ^ ua * c ^ vc)
    (hC : c < 2 * mC * a ^ wa * b ^ wb)
    (hal : al ≤ 7) (hbe : be ≤ 7) (hga : ga ≤ 7) (hpos : 1 ≤ al + be + ga)
    (h1 : 5 + uc * al + vc * be ≤ ga)
    (h2 : ub * al + wb * ga + (5 + uc * al + vc * be) ≤ 2 + 2 * be + ga)
    (h3 : ua * be + wa * ga + (ub * al + wb * ga) + (5 + uc * al + vc * be) ≤
      (2 + 2 * al) + (2 + 2 * be) + ga) :
    c ^ 5 < 128 * m ^ 7 * a ^ 2 * b ^ 2 := by
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hc_pos : 0 < c := by omega
  have hA_pow : (a ^ 2) ^ al ≤ (mA * b ^ ub * c ^ uc) ^ al := Nat.pow_le_pow_left hA.le al
  have hB_pow : (b ^ 2) ^ be ≤ (mB * a ^ ua * c ^ vc) ^ be := Nat.pow_le_pow_left hB.le be
  have hC_pow : c ^ ga ≤ (2 * mC * a ^ wa * b ^ wb) ^ ga := Nat.pow_le_pow_left hC.le ga
  have hstrict : (a ^ 2) ^ al * (b ^ 2) ^ be * c ^ ga <
      (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be * (2 * mC * a ^ wa * b ^ wb) ^ ga := by
    by_cases hga0 : 0 < ga
    · have hCs : c ^ ga < (2 * mC * a ^ wa * b ^ wb) ^ ga := Nat.pow_lt_pow_left hC (by omega)
      have hAB_le : (a ^ 2) ^ al * (b ^ 2) ^ be ≤ (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be :=
        Nat.mul_le_mul hA_pow hB_pow
      have hAB_pos : 0 < (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be := by positivity
      calc (a ^ 2) ^ al * (b ^ 2) ^ be * c ^ ga
          ≤ (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be * c ^ ga := Nat.mul_le_mul_right _ hAB_le
        _ < (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be * (2 * mC * a ^ wa * b ^ wb) ^ ga :=
            Nat.mul_lt_mul_of_pos_left hCs hAB_pos
    · by_cases hbe0 : 0 < be
      · have hBs : (b ^ 2) ^ be < (mB * a ^ ua * c ^ vc) ^ be := Nat.pow_lt_pow_left hB (by omega)
        have hA_pos' : 0 < (mA * b ^ ub * c ^ uc) ^ al := by positivity
        have hC_pos' : 0 < c ^ ga := by positivity
        have h1' : (a ^ 2) ^ al * (b ^ 2) ^ be < (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be :=
          (Nat.mul_le_mul_right _ hA_pow).trans_lt (Nat.mul_lt_mul_of_pos_left hBs hA_pos')
        exact (Nat.mul_lt_mul_of_pos_right h1' hC_pos').trans_le (Nat.mul_le_mul_left _ hC_pow)
      · have hal0 : 0 < al := by omega
        have hAs : (a ^ 2) ^ al < (mA * b ^ ub * c ^ uc) ^ al := Nat.pow_lt_pow_left hA (by omega)
        have hB_pos' : 0 < (b ^ 2) ^ be := by positivity
        have hC_pos' : 0 < c ^ ga := by positivity
        have h1' : (a ^ 2) ^ al * (b ^ 2) ^ be < (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be :=
          (Nat.mul_lt_mul_of_pos_right hAs hB_pos').trans_le (Nat.mul_le_mul_left _ hB_pow)
        exact (Nat.mul_lt_mul_of_pos_right h1' hC_pos').trans_le (Nat.mul_le_mul_left _ hC_pow)
  have hm_pow : mA ^ al * mB ^ be * (2 * mC) ^ ga ≤ 128 * m ^ 7 := by
    have h1' : mA ^ al ≤ mA ^ 7 := Nat.pow_le_pow_right hmA hal
    have h2' : mB ^ be ≤ mB ^ 7 := Nat.pow_le_pow_right hmB hbe
    have h3' : (2 * mC) ^ ga ≤ (2 * mC) ^ 7 := Nat.pow_le_pow_right (by omega) hga
    have h4' : mA ^ 7 * mB ^ 7 * (2 * mC) ^ 7 = 128 * (mA * mB * mC) ^ 7 := by ring
    calc mA ^ al * mB ^ be * (2 * mC) ^ ga
        ≤ mA ^ 7 * mB ^ 7 * (2 * mC) ^ 7 := Nat.mul_le_mul (Nat.mul_le_mul h1' h2') h3'
      _ = 128 * (mA * mB * mC) ^ 7 := h4'
      _ ≤ 128 * m ^ 7 := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left hm_ge 7)
  have hrhs_eq :
      (mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be * (2 * mC * a ^ wa * b ^ wb) ^ ga =
      (mA ^ al * mB ^ be * (2 * mC) ^ ga) *
        (a ^ (ua * be + wa * ga) * b ^ (ub * al + wb * ga) * c ^ (uc * al + vc * be)) := by
    simp only [mul_pow, ← pow_mul, pow_add]
    ring
  have hlhs_eq : (a ^ 2) ^ al * (b ^ 2) ^ be * c ^ ga * (a ^ 2 * b ^ 2) =
      a ^ (2 + 2 * al) * b ^ (2 + 2 * be) * c ^ ga := by
    simp only [← pow_mul, pow_add]
    ring
  have hcomp : a ^ (ua * be + wa * ga) * b ^ (ub * al + wb * ga) * c ^ (5 + uc * al + vc * be) ≤
      a ^ (2 + 2 * al) * b ^ (2 + 2 * be) * c ^ ga :=
    monomial_compare ha hab hbc h1 h2 h3
  set P := a ^ (ua * be + wa * ga) * b ^ (ub * al + wb * ga) * c ^ (uc * al + vc * be)
  have hP_pos : 0 < P := by positivity
  have hmul_lt : c ^ 5 * P < (128 * m ^ 7 * a ^ 2 * b ^ 2) * P := by
    calc c ^ 5 * P
        = a ^ (ua * be + wa * ga) * b ^ (ub * al + wb * ga) * c ^ (5 + uc * al + vc * be) := by
          dsimp only [P]
          rw [show 5 + uc * al + vc * be = 5 + (uc * al + vc * be) by omega, pow_add]
          ring
      _ ≤ a ^ (2 + 2 * al) * b ^ (2 + 2 * be) * c ^ ga := hcomp
      _ = (a ^ 2) ^ al * (b ^ 2) ^ be * c ^ ga * (a ^ 2 * b ^ 2) := hlhs_eq.symm
      _ < ((mA * b ^ ub * c ^ uc) ^ al * (mB * a ^ ua * c ^ vc) ^ be * (2 * mC * a ^ wa * b ^ wb) ^ ga) *
            (a ^ 2 * b ^ 2) := Nat.mul_lt_mul_of_pos_right hstrict (by positivity)
      _ = (mA ^ al * mB ^ be * (2 * mC) ^ ga) * P * (a ^ 2 * b ^ 2) := by rw [hrhs_eq]
      _ ≤ (128 * m ^ 7) * P * (a ^ 2 * b ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_pow)
      _ = (128 * m ^ 7 * a ^ 2 * b ^ 2) * P := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul_lt

lemma sq_add_self_add_one_lt_sq {a b : ℕ} (ha : 3 ≤ a) (hab : a + 2 ≤ b) :
    a ^ 2 + a + 1 < b ^ 2 := by
  nlinarith

lemma lt_two_and_sum_gt_one {x y : ℕ} (hgt : ¬ x + y ≤ 1) (hx : ¬ 2 ≤ x) (hy : y ≤ 1) :
    1 ≤ x ∧ 1 ≤ y := by
  omega

lemma odd_eq_three {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) (ha5 : ¬ 5 ≤ a) : a = 3 := by
  rcases ha with ⟨k, rfl⟩
  omega

lemma cover_tuples {ua wa ub wb uc vc : ℕ}
    (hua_wa : ua + wa ≤ 2) (hub_wb : ub + wb ≤ 2) (huc_vc : uc + vc ≤ 1) (hub_uc : ub + uc ≤ 1)
    (hno_vc_wb : ¬ (vc = 1 ∧ 1 ≤ wb)) (hno_uc_wa : ¬ (uc = 1 ∧ 1 ≤ wa))
    (hno_uc_wb2 : ¬ (uc = 1 ∧ wb = 2)) :
    (5 + uc * 1 + vc * 6 ≤ 6 ∧
      ub * 1 + wb * 6 + (5 + uc * 1 + vc * 6) ≤ 2 + 2 * 6 + 6 ∧
      ua * 6 + wa * 6 + (ub * 1 + wb * 6) + (5 + uc * 1 + vc * 6) ≤ (2 + 2 * 1) + (2 + 2 * 6) + 6) ∨
    (5 + uc * 6 + vc * 2 ≤ 7 ∧
      ub * 6 + wb * 7 + (5 + uc * 6 + vc * 2) ≤ 2 + 2 * 2 + 7 ∧
      ua * 2 + wa * 7 + (ub * 6 + wb * 7) + (5 + uc * 6 + vc * 2) ≤ (2 + 2 * 6) + (2 + 2 * 2) + 7) ∨
    (5 + uc * 3 + vc * 5 ≤ 5 ∧
      ub * 3 + wb * 5 + (5 + uc * 3 + vc * 5) ≤ 2 + 2 * 5 + 5 ∧
      ua * 5 + wa * 5 + (ub * 3 + wb * 5) + (5 + uc * 3 + vc * 5) ≤ (2 + 2 * 3) + (2 + 2 * 5) + 5) := by
  omega

theorem main_proof :
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      (a * b * c) ^ 12 < (2 * n) ^ 7 := by
  intro n a b c hodd hperf ha_mem hb_mem hc_mem hab hbc _ hfa hfb hfc
  have hn_pos : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn_pos.ne'
  have ha_prime : a.Prime := Nat.prime_of_mem_primeFactors ha_mem
  have hb_prime : b.Prime := Nat.prime_of_mem_primeFactors hb_mem
  have hc_prime : c.Prime := Nat.prime_of_mem_primeFactors hc_mem
  have ha_dvd : a ∣ n := Nat.dvd_of_mem_primeFactors ha_mem
  have hb_dvd : b ∣ n := Nat.dvd_of_mem_primeFactors hb_mem
  have hc_dvd : c ∣ n := Nat.dvd_of_mem_primeFactors hc_mem
  have ha_odd : Odd a := hodd.of_dvd_nat ha_dvd
  have hb_odd : Odd b := hodd.of_dvd_nat hb_dvd
  have hc_odd : Odd c := hodd.of_dvd_nat hc_dvd
  have ha3 : 3 ≤ a := odd_prime_ge_three ha_prime ha_odd
  have hab2 : a + 2 ≤ b := odd_lt_add_two ha_odd hb_odd hab
  have hbc2 : b + 2 ≤ c := odd_lt_add_two hb_odd hc_odd hbc
  have hb5 : 5 ≤ b := by omega
  have hab_ne : a ≠ b := hab.ne
  have hac_ne : a ≠ c := (hab.trans hbc).ne
  have hbc_ne : b ≠ c := hbc.ne
  -- Factor out a^2 * b^2 * c from n
  have ha2_dvd : a ^ 2 ∣ n := by rw [← hfa]; exact Nat.ordProj_dvd n a
  have hb2_dvd : b ^ 2 ∣ n := by rw [← hfb]; exact Nat.ordProj_dvd n b
  have hcop_ab : Nat.Coprime (a ^ 2) (b ^ 2) := ((Nat.coprime_primes ha_prime hb_prime).2 hab_ne).pow 2 2
  have hcop_abc : Nat.Coprime (a ^ 2 * b ^ 2) c :=
    (((Nat.coprime_primes ha_prime hc_prime).2 hac_ne).pow_left 2).mul_left
      (((Nat.coprime_primes hb_prime hc_prime).2 hbc_ne).pow_left 2)
  have hab2_dvd : a ^ 2 * b ^ 2 ∣ n := hcop_ab.mul_dvd_of_dvd_of_dvd ha2_dvd hb2_dvd
  have habc_dvd : a ^ 2 * b ^ 2 * c ∣ n := hcop_abc.mul_dvd_of_dvd_of_dvd hab2_dvd hc_dvd
  set m := n / (a ^ 2 * b ^ 2 * c)
  have hn_eq : n = m * (a ^ 2 * b ^ 2 * c) := (Nat.div_mul_cancel habc_dvd).symm
  have hm_cop_a : Nat.Coprime m a := by
    rw [Nat.coprime_comm, ha_prime.coprime_iff_not_dvd]
    intro hdvd
    have h3 : a ^ 3 ∣ n := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k * b ^ 2 * c, ?_⟩
      rw [hn_eq, hk]; ring
    have hle := (ha_prime.pow_dvd_iff_le_factorization hn_ne).1 h3
    omega
  have hm_cop_b : Nat.Coprime m b := by
    rw [Nat.coprime_comm, hb_prime.coprime_iff_not_dvd]
    intro hdvd
    have h3 : b ^ 3 ∣ n := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k * a ^ 2 * c, ?_⟩
      rw [hn_eq, hk]; ring
    have hle := (hb_prime.pow_dvd_iff_le_factorization hn_ne).1 h3
    omega
  have hm_cop_c : Nat.Coprime m c := by
    rw [Nat.coprime_comm, hc_prime.coprime_iff_not_dvd]
    intro hdvd
    have h2 : c ^ 2 ∣ n := by
      rcases hdvd with ⟨k, hk⟩
      refine ⟨k * a ^ 2 * b ^ 2, ?_⟩
      rw [hn_eq, hk]; ring
    have hle := (hc_prime.pow_dvd_iff_le_factorization hn_ne).1 h2
    omega
  have hm_cop_abc : Nat.Coprime m (a ^ 2 * b ^ 2 * c) :=
    ((hm_cop_a.pow_right 2).mul_right (hm_cop_b.pow_right 2)).mul_right hm_cop_c
  -- Compute sigma(n) = 2 * n
  have hsig_n : ∑ d ∈ n.divisors, d = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  have hsig_a2 : ∑ d ∈ (a ^ 2).divisors, d = a ^ 2 + a + 1 := by
    rw [Nat.divisors_prime_pow ha_prime]
    simp [Finset.sum_range_succ]
    ring
  have hsig_b2 : ∑ d ∈ (b ^ 2).divisors, d = b ^ 2 + b + 1 := by
    rw [Nat.divisors_prime_pow hb_prime]
    simp [Finset.sum_range_succ]
    ring
  have hsig_c : ∑ d ∈ c.divisors, d = c + 1 := by
    have h1 : c = c ^ 1 := (pow_one c).symm
    conv_lhs => rw [h1, Nat.divisors_prime_pow hc_prime]
    simp [Finset.sum_range_succ]
    ring
  set A := a ^ 2 + a + 1
  set B := b ^ 2 + b + 1
  set C := (c + 1) / 2
  have h2C : 2 * C = c + 1 := by
    dsimp only [C]
    rcases hc_odd with ⟨k, rfl⟩
    omega
  have hsig_prod : (∑ d ∈ m.divisors, d) * A * B * (2 * C) = 2 * n := by
    dsimp only [A, B]
    rw [← hsig_n, hn_eq,
      Nat.Coprime.sum_divisors_mul hm_cop_abc,
      Nat.Coprime.sum_divisors_mul hcop_abc,
      Nat.Coprime.sum_divisors_mul hcop_ab,
      hsig_a2, hsig_b2, hsig_c, ← h2C]
    ring
  have hABC_dvd : A * B * C ∣ n := by
    refine ⟨∑ d ∈ m.divisors, d, ?_⟩
    have h2eq : 2 * n = 2 * (A * B * C * ∑ d ∈ m.divisors, d) := by
      rw [← hsig_prod]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2eq
  -- Valuations of A, B, C at a, b, c
  have hA_ne : A ≠ 0 := Nat.succ_ne_zero _
  have hB_ne : B ≠ 0 := Nat.succ_ne_zero _
  have hC_ne : C ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h2C
    exact Nat.succ_ne_zero c h2C.symm
  set ub := A.factorization b
  set uc := A.factorization c
  set ua := B.factorization a
  set vc := B.factorization c
  set wa := C.factorization a
  set wb := C.factorization b
  have hA_cop_a : Nat.Coprime A a := by
    rw [Nat.coprime_comm, ha_prime.coprime_iff_not_dvd]
    exact not_dvd_sq_add_self_add_one ha_prime
  have hB_cop_b : Nat.Coprime B b := by
    rw [Nat.coprime_comm, hb_prime.coprime_iff_not_dvd]
    exact not_dvd_sq_add_self_add_one hb_prime
  have hC_cop_c : Nat.Coprime C c := by
    rw [Nat.coprime_comm, hc_prime.coprime_iff_not_dvd]
    exact not_dvd_half_succ hc_prime hc_odd
  have hfac_le : (A * B * C).factorization ≤ n.factorization :=
    (Nat.factorization_le_iff_dvd (mul_ne_zero (mul_ne_zero hA_ne hB_ne) hC_ne) hn_ne).2 hABC_dvd
  have hfac_mul : (A * B * C).factorization = A.factorization + B.factorization + C.factorization := by
    rw [Nat.factorization_mul (mul_ne_zero hA_ne hB_ne) hC_ne, Nat.factorization_mul hA_ne hB_ne]
  have hua_wa : ua + wa ≤ 2 := by
    have hle := hfac_le a
    rw [hfac_mul, Finsupp.add_apply, Finsupp.add_apply, hfa] at hle
    calc ua + wa ≤ A.factorization a + (ua + wa) := Nat.le_add_left _ _
      _ = A.factorization a + ua + wa := (add_assoc _ _ _).symm
      _ ≤ 2 := hle
  have hub_wb : ub + wb ≤ 2 := by
    have hle := hfac_le b
    rw [hfac_mul, Finsupp.add_apply, Finsupp.add_apply, hfb] at hle
    calc ub + wb ≤ (ub + wb) + B.factorization b := Nat.le_add_right _ _
      _ = ub + B.factorization b + wb := add_right_comm ub wb (B.factorization b)
      _ ≤ 2 := hle
  have huc_vc : uc + vc ≤ 1 := by
    have hle := hfac_le c
    rw [hfac_mul, Finsupp.add_apply, Finsupp.add_apply, hfc] at hle
    exact le_trans (Nat.le_add_right _ _) hle
  -- Decompose A, B, C into mA, mB, mC and {a, b, c}-parts
  obtain ⟨hA_eq, hmA_cop_b, hmA_cop_c⟩ := prime_factor_part_decomp hb_prime hc_prime hbc_ne hA_ne
  obtain ⟨hB_eq, hmB_cop_a, hmB_cop_c⟩ := prime_factor_part_decomp ha_prime hc_prime hac_ne hB_ne
  obtain ⟨hC_eq, hmC_cop_a, hmC_cop_b⟩ := prime_factor_part_decomp ha_prime hb_prime hab_ne hC_ne
  set mA := A / (b ^ ub * c ^ uc)
  set mB := B / (a ^ ua * c ^ vc)
  set mC := C / (a ^ wa * b ^ wb)
  have hmA_pos : 1 ≤ mA := Nat.pos_of_ne_zero fun h0 => hA_ne (by rw [← hA_eq, h0, zero_mul])
  have hmB_pos : 1 ≤ mB := Nat.pos_of_ne_zero fun h0 => hB_ne (by rw [← hB_eq, h0, zero_mul])
  have hmC_pos : 1 ≤ mC := Nat.pos_of_ne_zero fun h0 => hC_ne (by rw [← hC_eq, h0, zero_mul])
  have hmA_cop_a : Nat.Coprime mA a := hA_cop_a.coprime_dvd_left ⟨b ^ ub * c ^ uc, hA_eq.symm⟩
  have hmB_cop_b : Nat.Coprime mB b := hB_cop_b.coprime_dvd_left ⟨a ^ ua * c ^ vc, hB_eq.symm⟩
  have hmC_cop_c : Nat.Coprime mC c := hC_cop_c.coprime_dvd_left ⟨a ^ wa * b ^ wb, hC_eq.symm⟩
  have hmProd_cop : Nat.Coprime (mA * mB * mC) (a ^ 2 * b ^ 2 * c) := by
    have hca : Nat.Coprime (mA * mB * mC) a := (hmA_cop_a.mul_left hmB_cop_a).mul_left hmC_cop_a
    have hcb : Nat.Coprime (mA * mB * mC) b := (hmA_cop_b.mul_left hmB_cop_b).mul_left hmC_cop_b
    have hcc : Nat.Coprime (mA * mB * mC) c := (hmA_cop_c.mul_left hmB_cop_c).mul_left hmC_cop_c
    exact ((hca.pow_right 2).mul_right (hcb.pow_right 2)).mul_right hcc
  have hmProd_dvd_m : mA * mB * mC ∣ m := by
    have hdvd_n : mA * mB * mC ∣ m * (a ^ 2 * b ^ 2 * c) := by
      rw [← hn_eq]
      refine dvd_trans ?_ hABC_dvd
      refine ⟨(b ^ ub * c ^ uc) * (a ^ ua * c ^ vc) * (a ^ wa * b ^ wb), ?_⟩
      calc A * B * C = (mA * (b ^ ub * c ^ uc)) * (mB * (a ^ ua * c ^ vc)) * (mC * (a ^ wa * b ^ wb)) := by
            rw [hA_eq, hB_eq, hC_eq]
        _ = (mA * mB * mC) * ((b ^ ub * c ^ uc) * (a ^ ua * c ^ vc) * (a ^ wa * b ^ wb)) := by ring
    exact hmProd_cop.dvd_of_dvd_mul_right hdvd_n
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => hn_ne (by rw [hn_eq, h0, zero_mul])
  have hm_ge : mA * mB * mC ≤ m := Nat.le_of_dvd hm_pos hmProd_dvd_m
  -- Structural constraints on (ua, wa, ub, wb, uc, vc)
  have hA_lt_b2 : A < b ^ 2 := sq_add_self_add_one_lt_sq ha3 hab2
  have hub_uc : ub + uc ≤ 1 := by
    by_contra hgt
    have huc_le1 : uc ≤ 1 := le_trans (Nat.le_add_right uc vc) huc_vc
    have h2le : b ^ 2 ≤ b ^ ub * c ^ uc := by
      by_cases hub2 : 2 ≤ ub
      · calc b ^ 2 ≤ b ^ ub := Nat.pow_le_pow_right hb_prime.one_lt.le hub2
          _ ≤ b ^ ub * c ^ uc := Nat.le_mul_of_pos_right _ (pow_pos hc_prime.pos uc)
      · obtain ⟨hub1, huc1⟩ := lt_two_and_sum_gt_one hgt hub2 huc_le1
        calc b ^ 2 = b * b := sq b
          _ ≤ b * c := Nat.mul_le_mul_left b hbc.le
          _ ≤ b ^ ub * c ^ uc :=
            Nat.mul_le_mul (Nat.le_self_pow (Nat.ne_of_gt hub1) b) (Nat.le_self_pow (Nat.ne_of_gt huc1) c)
    have hle_A : b ^ ub * c ^ uc ≤ A := by
      rw [← hA_eq]; exact Nat.le_mul_of_pos_left _ hmA_pos
    exact Nat.not_lt.mpr (le_trans h2le hle_A) hA_lt_b2
  have hno_vc_wb : ¬ (vc = 1 ∧ 1 ≤ wb) := by
    rintro ⟨hvc1, hwb1⟩
    have hd1 : b ∣ C := by
      have : b ^ 1 ∣ C := (hb_prime.pow_dvd_iff_le_factorization hC_ne).2 hwb1
      simpa using this
    have hd2 : c ∣ B := by
      have : c ^ 1 ∣ B := (hc_prime.pow_dvd_iff_le_factorization hB_ne).2 hvc1.ge
      simpa using this
    exact not_both_cycle hb_prime hc_prime hb5 hc_odd hd1 hd2
  have hno_uc_wa : ¬ (uc = 1 ∧ 1 ≤ wa) := by
    rintro ⟨huc1, hwa1⟩
    have hd1 : a ∣ C := by
      have : a ^ 1 ∣ C := (ha_prime.pow_dvd_iff_le_factorization hC_ne).2 hwa1
      simpa using this
    have hd2 : c ∣ A := by
      have : c ^ 1 ∣ A := (hc_prime.pow_dvd_iff_le_factorization hA_ne).2 huc1.ge
      simpa using this
    by_cases ha5 : 5 ≤ a
    · exact not_both_cycle ha_prime hc_prime ha5 hc_odd hd1 hd2
    · have ha_eq3 : a = 3 := odd_eq_three ha_odd ha3 ha5
      have hA13 : A = 13 := by dsimp only [A]; rw [ha_eq3]; decide
      rw [hA13] at hd2
      have hc13 : c = 13 := (Nat.prime_dvd_prime_iff_eq hc_prime (by decide : Nat.Prime 13)).1 hd2
      have hC7 : C = 7 := by dsimp only [C]; rw [hc13]
      rw [ha_eq3, hC7] at hd1
      exact absurd hd1 (by decide)
  have hno_uc_wb2 : ¬ (uc = 1 ∧ wb = 2) := by
    rintro ⟨huc1, hwb2⟩
    have h1 : b ^ 2 ∣ C := by
      rw [← hwb2]; exact Nat.ordProj_dvd C b
    have h2 : b ^ 2 ≤ C := Nat.le_of_dvd (Nat.pos_of_ne_zero hC_ne) h1
    have h3 : c ∣ A := by
      have : c ^ 1 ∣ A := (hc_prime.pow_dvd_iff_le_factorization hA_ne).2 huc1.ge
      simpa using this
    have h4 : c ≤ A := Nat.le_of_dvd (Nat.pos_of_ne_zero hA_ne) h3
    have hcontra : 2 * b ^ 2 ≤ b ^ 2 := by
      calc 2 * b ^ 2 ≤ 2 * C := Nat.mul_le_mul_left 2 h2
        _ = c + 1 := h2C
        _ ≤ A + 1 := Nat.add_le_add_right h4 1
        _ ≤ b ^ 2 := hA_lt_b2
    have hb2_pos : 0 < b ^ 2 := pow_pos hb_prime.pos 2
    exact Nat.not_lt.mpr hcontra (by rw [two_mul]; exact Nat.lt_add_of_pos_left hb2_pos)
  -- Three exact strict bounds for monomial_step
  have hA_strict : a ^ 2 < mA * b ^ ub * c ^ uc := by
    have h1 : mA * b ^ ub * c ^ uc = A := by rw [mul_assoc, hA_eq]
    rw [h1]
    exact Nat.lt_succ_of_le (Nat.le_add_right (a ^ 2) a)
  have hB_strict : b ^ 2 < mB * a ^ ua * c ^ vc := by
    have h1 : mB * a ^ ua * c ^ vc = B := by rw [mul_assoc, hB_eq]
    rw [h1]
    exact Nat.lt_succ_of_le (Nat.le_add_right (b ^ 2) b)
  have hC_strict : c < 2 * mC * a ^ wa * b ^ wb := by
    have h1 : 2 * mC * a ^ wa * b ^ wb = c + 1 := by rw [← h2C, ← hC_eq]; ring
    rw [h1]
    exact Nat.lt_succ_self c
  -- All 48 valid valuation tuples are covered by 3 triples (al, be, ga): (1,6,6), (6,2,7), (3,5,5)
  have hc5_lt : c ^ 5 < 128 * m ^ 7 * a ^ 2 * b ^ 2 := by
    rcases cover_tuples hua_wa hub_wb huc_vc hub_uc hno_vc_wb hno_uc_wa hno_uc_wb2 with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact monomial_step ha_prime.one_lt.le hab.le hbc.le hmA_pos hmB_pos hmC_pos hm_ge
        hA_strict hB_strict hC_strict (by decide) (by decide) (by decide) (by decide) h1 h2 h3
    · exact monomial_step ha_prime.one_lt.le hab.le hbc.le hmA_pos hmB_pos hmC_pos hm_ge
        hA_strict hB_strict hC_strict (by decide) (by decide) (by decide) (by decide) h1 h2 h3
    · exact monomial_step ha_prime.one_lt.le hab.le hbc.le hmA_pos hmB_pos hmC_pos hm_ge
        hA_strict hB_strict hC_strict (by decide) (by decide) (by decide) (by decide) h1 h2 h3
  have hmul_pos : 0 < a ^ 12 * b ^ 12 * c ^ 7 :=
    mul_pos (mul_pos (pow_pos ha_prime.pos 12) (pow_pos hb_prime.pos 12)) (pow_pos hc_prime.pos 7)
  calc (a * b * c) ^ 12 = c ^ 5 * (a ^ 12 * b ^ 12 * c ^ 7) := by ring
    _ < (128 * m ^ 7 * a ^ 2 * b ^ 2) * (a ^ 12 * b ^ 12 * c ^ 7) :=
        Nat.mul_lt_mul_of_pos_right hc5_lt hmul_pos
    _ = (2 * (m * (a ^ 2 * b ^ 2 * c))) ^ 7 := by ring
    _ = (2 * n) ^ 7 := by rw [← hn_eq]

end RedBEulerTopThreeProductAux

theorem Conjectures.OddPerfect.RedBEulerTopThreeProduct : (by
  classical
  exact
    ∀ n a b c : ℕ, Odd n → n.Perfect →
      a ∈ n.primeFactors → b ∈ n.primeFactors → c ∈ n.primeFactors →
      a < b → b < c →
      (∀ p ∈ n.primeFactors, p ≠ b → p ≠ c → p ≤ a) →
      n.factorization a = 2 → n.factorization b = 2 → n.factorization c = 1 →
      (a * b * c)^12 < (2*n)^7) := by
  exact RedBEulerTopThreeProductAux.main_proof

#print axioms Conjectures.OddPerfect.RedBEulerTopThreeProduct
