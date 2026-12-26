import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Red-B (`3 ∤ n`): `S₅` Reverse Closure Forces `U₁₂ ⊆ U`, Killing `t₄ ∈ {6..10}` & the `{U₅, S₅}` Core

Starting from the locked core of Module #86 (`RedBT4FiveCompleteElimination.lean`),
`U₅ = {7, 19, 31, 151, 104670301} ⊆ U` and `S₅ = {5, 11, 911, 2801, 17351} ⊆ S₂`.

Every prime `p ∈ S₂` satisfies `p² + p + 1 ∣ σ(n) = 2n`, and since `p² + p + 1` is odd
and `3 ∤ n`, every prime factor `r` of `p² + p + 1` satisfies `r ≡ 1 (mod 6)` and hence
lies in `U` (not in `S₂`, since `r ∈ S₂` would force `3 ∣ r² + r + 1 ∣ n`).

Applying this reverse closure directly to `S₅` itself yields 7 new distinct primes in `U`:
- `σ(911²) = 830833` (prime `≡ 1 mod 12`)
- `σ(2801²) = 37 · 43 · 4933` (all prime `≡ 1 mod 6`)
- `σ(17351²) = 13 · 1063 · 21787` (all prime `≡ 1 mod 6`)

Thus `U₁₂ = U₅ ∪ {13, 37, 43, 1063, 4933, 21787, 830833} ⊆ U`, giving **`|U| ≥ 12`**,
which **immediately eliminates all `t₄ ∈ {6, 7, 8, 9, 10}`** whenever `U.card ≤ t₄ + 1`.

Furthermore, `21787 ≡ 7 (mod 12)` cannot be the Euler prime `q ≡ 1 (mod 12)`, so when
`v_p ∈ {2, 4}` for all `p ≠ q`, we have `v_{21787} = 4`, forcing
`41 ∣ σ(21787⁴) = 41 · 491 · 67231 · 166484861` and hence `41 ∈ S₂ ∪ U`.
Even at the worst case `q = 13` (`v_q = 1`, all other `r ∈ U₁₂` with `v_r = 4`, and
`S₅ ∪ {41}` with `v_p = 2`), the abundance satisfies:
`f_q(13) · ∏_{r ∈ U₁₂ \ {13}} f_t4(r) · ∏_{p ∈ S₅ ∪ {41}} f_s2(p) ≈ 2.033344 > 2`.
-/

namespace RedBT4SixToTenElimination

/-! ### Exact `σ(p²)` and `σ(21787⁴)` factorizations & primality certificates -/

lemma sigma2_911 : 911 ^ 2 + 911 + 1 = 830833 := by norm_num
lemma sigma2_2801 : 2801 ^ 2 + 2801 + 1 = 37 * 43 * 4933 := by norm_num
lemma sigma2_17351 : 17351 ^ 2 + 17351 + 1 = 13 * 1063 * 21787 := by norm_num
lemma sigma4_21787 :
    21787 ^ 4 + 21787 ^ 3 + 21787 ^ 2 + 21787 + 1 = 41 * 491 * 67231 * 166484861 := by
  norm_num

lemma prime_13 : Nat.Prime 13 := by norm_num
lemma prime_37 : Nat.Prime 37 := by norm_num
lemma prime_41 : Nat.Prime 41 := by norm_num
lemma prime_43 : Nat.Prime 43 := by norm_num
lemma prime_1063 : Nat.Prime 1063 := by norm_num
lemma prime_4933 : Nat.Prime 4933 := by norm_num
lemma prime_21787 : Nat.Prime 21787 := by norm_num
lemma prime_830833 : Nat.Prime 830833 := by norm_num

def U5 : Finset ℕ := {7, 19, 31, 151, 104670301}
def S5 : Finset ℕ := {5, 11, 911, 2801, 17351}
def U12 : Finset ℕ := {7, 13, 19, 31, 37, 43, 151, 1063, 4933, 21787, 830833, 104670301}
def S5_41 : Finset ℕ := {5, 11, 41, 911, 2801, 17351}

lemma card_U12 : U12.card = 12 := by decide
lemma card_S5_41 : S5_41.card = 6 := by decide
lemma U5_subset_U12 : U5 ⊆ U12 := by decide

/-- Reverse closure of `S₅` pushes 7 new distinct primes into `U`, forcing `U₁₂ ⊆ U`
    and hence `12 ≤ U.card`. -/
theorem S5_forces_U12_and_card_ge_12 {U S2 : Finset ℕ}
    (hU5 : U5 ⊆ U) (hS5 : S5 ⊆ S2)
    (h_s2_div_U : ∀ p ∈ S2, ∀ r : ℕ, r.Prime → r ∣ p ^ 2 + p + 1 → r ∈ U) :
    U12 ⊆ U ∧ 12 ≤ U.card := by
  have h911 : 911 ∈ S2 := hS5 (by decide)
  have h2801 : 2801 ∈ S2 := hS5 (by decide)
  have h17351 : 17351 ∈ S2 := hS5 (by decide)
  have h830833 : 830833 ∈ U :=
    h_s2_div_U 911 h911 830833 prime_830833 (by rw [sigma2_911])
  have h37 : 37 ∈ U :=
    h_s2_div_U 2801 h2801 37 prime_37 (by rw [sigma2_2801]; exact ⟨43 * 4933, by ring⟩)
  have h43 : 43 ∈ U :=
    h_s2_div_U 2801 h2801 43 prime_43 (by rw [sigma2_2801]; exact ⟨37 * 4933, by ring⟩)
  have h4933 : 4933 ∈ U :=
    h_s2_div_U 2801 h2801 4933 prime_4933 (by rw [sigma2_2801]; exact ⟨37 * 43, by ring⟩)
  have h13 : 13 ∈ U :=
    h_s2_div_U 17351 h17351 13 prime_13 (by rw [sigma2_17351]; exact ⟨1063 * 21787, by ring⟩)
  have h1063 : 1063 ∈ U :=
    h_s2_div_U 17351 h17351 1063 prime_1063 (by rw [sigma2_17351]; exact ⟨13 * 21787, by ring⟩)
  have h21787 : 21787 ∈ U :=
    h_s2_div_U 17351 h17351 21787 prime_21787 (by rw [sigma2_17351]; exact ⟨13 * 1063, by ring⟩)
  have hsub : U12 ⊆ U := by
    intro r hr
    simp only [U12, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hU5 (by decide)
    · exact h13
    · exact hU5 (by decide)
    · exact hU5 (by decide)
    · exact h37
    · exact h43
    · exact hU5 (by decide)
    · exact h1063
    · exact h4933
    · exact h21787
    · exact h830833
    · exact hU5 (by decide)
  exact ⟨hsub, by simpa [card_U12] using Finset.card_le_card hsub⟩

/-- Instant elimination of ALL `t₄ ≤ 10` (in particular `t₄ ∈ {6, 7, 8, 9, 10}`) in the
    locked core where `U₅ ⊆ U`, `S₅ ⊆ S₂`, and `U.card ≤ t₄ + 1`. -/
theorem t4_le_ten_impossible_of_U5_S5 {U S2 : Finset ℕ} {t4 : ℕ}
    (ht4 : t4 ≤ 10) (hU_card : U.card ≤ t4 + 1)
    (hU5 : U5 ⊆ U) (hS5 : S5 ⊆ S2)
    (h_s2_div_U : ∀ p ∈ S2, ∀ r : ℕ, r.Prime → r ∣ p ^ 2 + p + 1 → r ∈ U) :
    False := by
  have h12 := (S5_forces_U12_and_card_ge_12 hU5 hS5 h_s2_div_U).2
  omega

/-- Key abundance certificate: `f_q(13) · ∏_{r ∈ U₁₂ \ {13}} f_t4(r) · ∏_{p ∈ S₅ ∪ {41}} f_s2(p) > 2`.
    (Numerically ≈ `2.03334425`.) -/
theorem U12_S5_41_abundance_gt_two :
    2 * ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * (∏ p ∈ S5_41, p ^ 2)) <
      ((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) * (∏ p ∈ S5_41, (p ^ 2 + p + 1)) := by
  have her : U12.erase 13 = {7, 19, 31, 37, 43, 151, 1063, 4933, 21787, 830833, 104670301} := by
    decide
  rw [her]
  norm_num [S5_41]

/-- For every `r ≥ 13`, `f_q(13) · f_t4(r) ≤ f_t4(13) · f_q(r)` (cross-multiplied). -/
private lemma fq13_ft4_le_ft4_13_fq {r : ℕ} (hr : 13 ≤ r) :
    (13 + 1) * (r ^ 5 - 1) * (((13 - 1) * 13 ^ 4) * r) ≤
      (13 ^ 5 - 1) * (r + 1) * (13 * ((r - 1) * r ^ 4)) := by
  have h1 : 1 ≤ r := by omega
  have h5 : 1 ≤ r ^ 5 := Nat.one_le_pow 5 r (by omega)
  have hsub : (14 * 12 * 13 ^ 4 : ℤ) * r * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) ≤
      (12 * 30941 * 13 : ℤ) * (r + 1) * r ^ 4 := by
    have hr_z : (13 : ℤ) ≤ r := by exact_mod_cast hr
    have h0 : (0 : ℤ) ≤ r := by linarith
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
  have hZ : ((13 : ℤ) + 1) * ((r : ℤ) ^ 5 - 1) * (((13 : ℤ) - 1) * 13 ^ 4 * r) ≤
      ((13 : ℤ) ^ 5 - 1) * ((r : ℤ) + 1) * (13 * (((r : ℤ) - 1) * (r : ℤ) ^ 4)) := by
    have hfac : (0 : ℤ) ≤ (r : ℤ) - 1 := by
      have : (1 : ℤ) ≤ r := by exact_mod_cast h1
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hfac
    have hL : ((13 : ℤ) + 1) * ((r : ℤ) ^ 5 - 1) * (((13 : ℤ) - 1) * 13 ^ 4 * r) =
        ((r : ℤ) - 1) * ((14 * 12 * 13 ^ 4 : ℤ) * r * (r ^ 4 + r ^ 3 + r ^ 2 + r + 1)) := by ring
    have hR : ((13 : ℤ) ^ 5 - 1) * ((r : ℤ) + 1) * (13 * (((r : ℤ) - 1) * (r : ℤ) ^ 4)) =
        ((r : ℤ) - 1) * ((12 * 30941 * 13 : ℤ) * (r + 1) * r ^ 4) := by ring
    linarith
  zify [h1, h5]
  exact hZ

private lemma fq_le_ft4 {r : ℕ} (hr : 2 ≤ r) :
    (r + 1) * ((r - 1) * r ^ 4) ≤ (r ^ 5 - 1) * r := by
  have h1 : 1 ≤ r := by omega
  have h5 : 1 ≤ r ^ 5 := Nat.one_le_pow 5 r (by omega)
  zify [h1, h5]
  have h0 : (0 : ℤ) ≤ r := by exact_mod_cast (show 0 ≤ r by omega)
  nlinarith [pow_nonneg h0 2, pow_nonneg h0 3]

private lemma fs2_41_le_ft4_41 :
    (41 ^ 2 + 41 + 1) * ((41 - 1) * 41 ^ 4) ≤ (41 ^ 5 - 1) * 41 ^ 2 := by
  norm_num

private lemma prod_sub_ft4_le {A B : Finset ℕ} (hsub : A ⊆ B)
    (hB : ∀ r ∈ B, 2 ≤ r) :
    (∏ r ∈ A, (r ^ 5 - 1)) * (∏ r ∈ B, ((r - 1) * r ^ 4)) ≤
      (∏ r ∈ A, ((r - 1) * r ^ 4)) * (∏ r ∈ B, (r ^ 5 - 1)) := by
  have hsplit_n : ∏ r ∈ B, (r ^ 5 - 1) =
      (∏ r ∈ A, (r ^ 5 - 1)) * ∏ r ∈ B \ A, (r ^ 5 - 1) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hsplit_d : ∏ r ∈ B, ((r - 1) * r ^ 4) =
      (∏ r ∈ A, ((r - 1) * r ^ 4)) * ∏ r ∈ B \ A, ((r - 1) * r ^ 4) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  rw [hsplit_n, hsplit_d]
  have hdiff : ∏ r ∈ B \ A, ((r - 1) * r ^ 4) ≤ ∏ r ∈ B \ A, (r ^ 5 - 1) := by
    refine Finset.prod_le_prod (fun r hr => ?_)
    have hr2 : 2 ≤ r := hB r (Finset.mem_sdiff.mp hr).1
    have h1 : 1 ≤ r := by omega
    have h5 : 1 ≤ r ^ 5 := Nat.one_le_pow 5 r (by omega)
    zify [h1, h5]
    have h0 : (0 : ℤ) ≤ r := by exact_mod_cast (show 0 ≤ r by omega)
    nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 4]
  have hmul := Nat.mul_le_mul_left
    ((∏ r ∈ A, (r ^ 5 - 1)) * (∏ r ∈ A, ((r - 1) * r ^ 4))) hdiff
  linarith

private lemma prod_sub_fs2_le {A B : Finset ℕ} (hsub : A ⊆ B) :
    (∏ p ∈ A, (p ^ 2 + p + 1)) * (∏ p ∈ B, p ^ 2) ≤
      (∏ p ∈ A, p ^ 2) * (∏ p ∈ B, (p ^ 2 + p + 1)) := by
  have hsplit_n : ∏ p ∈ B, (p ^ 2 + p + 1) =
      (∏ p ∈ A, (p ^ 2 + p + 1)) * ∏ p ∈ B \ A, (p ^ 2 + p + 1) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  have hsplit_d : ∏ p ∈ B, p ^ 2 =
      (∏ p ∈ A, p ^ 2) * ∏ p ∈ B \ A, p ^ 2 := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hsub]
  rw [hsplit_n, hsplit_d]
  have hdiff : ∏ p ∈ B \ A, p ^ 2 ≤ ∏ p ∈ B \ A, (p ^ 2 + p + 1) :=
    Finset.prod_le_prod (fun p _ => by omega)
  have hmul := Nat.mul_le_mul_left
    ((∏ p ∈ A, (p ^ 2 + p + 1)) * (∏ p ∈ A, p ^ 2)) hdiff
  linarith

private lemma combine_le_mul {a b c d e f g h : ℕ}
    (h1 : a * d ≤ b * c) (h2 : e * h ≤ f * g) :
    (a * e) * (d * h) ≤ (b * f) * (c * g) := by
  have := Nat.mul_le_mul h1 h2
  linarith

set_option maxHeartbeats 800000 in
/-- Global elimination of the `{U₅, S₅}` core when `v_p ∈ {2, 4}` for all `p ≠ q`
    (no upper bound on `t₄` needed!):
    `21787 ∈ U` forces `41 ∈ S₂ ∪ U` (since `41 ∣ σ(21787⁴)`), pushing the abundance
    strictly above `2` for every Euler prime `q ≥ 13` (and even when `q ∉ U₁₂`). -/
theorem global_impossible_of_U5_S5_no_tge6 {U S2 : Finset ℕ} {q : ℕ}
    (hq_ge : 13 ≤ q)
    (hU_ge : ∀ r ∈ U, 2 ≤ r)
    (hU5 : U5 ⊆ U) (hS5 : S5 ⊆ S2)
    (hS2_pos : ∀ p ∈ S2, 0 < p)
    (h_s2_div_U : ∀ p ∈ S2, ∀ r : ℕ, r.Prime → r ∣ p ^ 2 + p + 1 → r ∈ U)
    (h_r4_forces_41 : 21787 ∈ U → 41 ∣ 21787 ^ 4 + 21787 ^ 3 + 21787 ^ 2 + 21787 + 1 →
      41 ∈ S2 ∨ 41 ∈ U)
    (hq_ne_41 : q ≠ 41)
    (h_abundance_le_two :
      ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1)) *
        (∏ p ∈ S2, (p ^ 2 + p + 1)) ≤
      2 * (((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) *
        (∏ p ∈ S2, p ^ 2))) :
    False := by
  have hU12_sub : U12 ⊆ U := (S5_forces_U12_and_card_ge_12 hU5 hS5 h_s2_div_U).1
  have h21787 : 21787 ∈ U := hU12_sub (by decide)
  have h41_div : 41 ∣ 21787 ^ 4 + 21787 ^ 3 + 21787 ^ 2 + 21787 + 1 := by
    rw [sigma4_21787]; exact ⟨491 * 67231 * 166484861, by ring⟩
  have h41_mem : 41 ∈ S2 ∨ 41 ∈ U := h_r4_forces_41 h21787 h41_div
  have h41_not_U12 : (41 : ℕ) ∉ U12 := by decide
  have h13_U12 : (13 : ℕ) ∈ U12 := by decide
  have h41_not_S5 : (41 : ℕ) ∉ S5 := by decide
  have hS5_41_eq : S5_41 = insert 41 S5 := by decide
  -- Helper: split `(U12, q)` vs `(U12, 13)`
  have h_core_U :
      ((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) *
        ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1)) ≤
      (13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) *
        ((∏ r ∈ U12.erase q, (r ^ 5 - 1)) * (if q ∈ U12 then q + 1 else 1)) := by
    by_cases hq12 : q ∈ U12
    · simp only [hq12, ↓reduceIte]
      by_cases hq13 : q = 13
      · subst hq13; ring_nf; exact le_rfl
      · have h13_er : 13 ∈ U12.erase q := Finset.mem_erase.mpr ⟨Ne.symm hq13, h13_U12⟩
        have hq_er : q ∈ U12.erase 13 := Finset.mem_erase.mpr ⟨hq13, hq12⟩
        have hn13 := (Finset.mul_prod_erase (U12.erase q) (fun r => r ^ 5 - 1) h13_er).symm
        have hd13 := (Finset.mul_prod_erase (U12.erase q) (fun r => (r - 1) * r ^ 4) h13_er).symm
        have hnq := (Finset.mul_prod_erase (U12.erase 13) (fun r => r ^ 5 - 1) hq_er).symm
        have hdq := (Finset.mul_prod_erase (U12.erase 13) (fun r => (r - 1) * r ^ 4) hq_er).symm
        have hsame : (U12.erase q).erase 13 = (U12.erase 13).erase q := Finset.erase_right_comm
        rw [hn13, hd13, hnq, hdq, hsame]
        have hmono := fq13_ft4_le_ft4_13_fq hq_ge
        have hmul := Nat.mul_le_mul_right
          ((∏ r ∈ (U12.erase 13).erase q, (r ^ 5 - 1)) *
            (∏ r ∈ (U12.erase 13).erase q, ((r - 1) * r ^ 4))) hmono
        linarith
    · simp only [hq12, ↓reduceIte, Finset.erase_eq_of_notMem hq12]
      have hn13 := (Finset.mul_prod_erase U12 (fun r => r ^ 5 - 1) h13_U12).symm
      have hd13 := (Finset.mul_prod_erase U12 (fun r => (r - 1) * r ^ 4) h13_U12).symm
      rw [hn13, hd13]
      have h13_le := fq_le_ft4 (show 2 ≤ 13 by omega)
      have hmul := Nat.mul_le_mul_right
        ((∏ r ∈ U12.erase 13, (r ^ 5 - 1)) * (∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4))) h13_le
      linarith
  have h_pos_U12_den : 0 < 13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4) := by
    refine Nat.mul_pos (by omega) (Finset.prod_pos (fun r hr => ?_))
    have hr2 : 2 ≤ r := by
      have hm := (Finset.mem_erase.mp hr).2
      simp only [U12, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    exact Nat.mul_pos (by omega) (by positivity)
  have h_pos_S5_41_den : 0 < ∏ p ∈ S5_41, p ^ 2 := by
    refine Finset.prod_pos (fun p hp => ?_)
    simp only [S5_41, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
  have h_pos_U_den : 0 < (∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1) := by
    refine Nat.mul_pos (Finset.prod_pos (fun r hr => ?_)) (by split_ifs <;> omega)
    have hr2 := hU_ge r (Finset.mem_erase.mp hr).2
    exact Nat.mul_pos (by omega) (by positivity)
  have h_pos_S2_den : 0 < ∏ p ∈ S2, p ^ 2 :=
    Finset.prod_pos (fun p hp => pow_pos (hS2_pos p hp) 2)
  have h_gt2 := U12_S5_41_abundance_gt_two
  -- Combine with `S5_41` in either case `41 ∈ S2` or `41 ∈ U`
  rcases h41_mem with h41_S2 | h41_U
  · have hS_sub : S5_41 ⊆ S2 := by
      rw [hS5_41_eq]; exact Finset.insert_subset h41_S2 hS5
    have hS_b := prod_sub_fs2_le hS_sub
    have hU_b :
        ((∏ r ∈ U12.erase q, (r ^ 5 - 1)) * (if q ∈ U12 then q + 1 else 1)) *
          ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) ≤
        ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1)) *
          ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1)) := by
      have hsub := Finset.erase_subset_erase q hU12_sub
      have hsb := prod_sub_ft4_le hsub (fun r hr => hU_ge r (Finset.mem_erase.mp hr).2)
      by_cases hq12 : q ∈ U12
      · have hqU : q ∈ U := hU12_sub hq12
        simp only [hq12, hqU, ↓reduceIte]
        have := Nat.mul_le_mul_right (q * (q + 1)) hsb; linarith
      · simp only [hq12, ↓reduceIte]
        by_cases hqU : q ∈ U
        · simp only [hqU, ↓reduceIte]
          have := Nat.mul_le_mul hsb (show q ≤ q + 1 by omega); linarith
        · simp only [hqU, ↓reduceIte]; simpa using hsb
    have h_pos_core_U_den :
        0 < (∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1) := by
      refine Nat.mul_pos (Finset.prod_pos (fun r hr => ?_)) (by split_ifs <;> omega)
      have hr2 := hU_ge r (hU12_sub (Finset.mem_erase.mp hr).2)
      exact Nat.mul_pos (by omega) (by positivity)
    have hU_chain :
        ((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) *
          ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) ≤
        (13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) *
          ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1)) := by
      have h1 := Nat.mul_le_mul_right ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) h_core_U
      have h2 := Nat.mul_le_mul_left (13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) hU_b
      have h3 : (((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) *
            ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1))) *
            ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1)) ≤
          ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) *
            ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1))) *
            ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1)) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right h3 h_pos_core_U_den
    have hfull := combine_le_mul hU_chain hS_b
    have h_mul_gt := Nat.mul_lt_mul_of_pos_right h_gt2 (Nat.mul_pos h_pos_U_den h_pos_S2_den)
    have h_mul_le := Nat.mul_le_mul_left
      ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * (∏ p ∈ S5_41, p ^ 2)) h_abundance_le_two
    have hpos_all := Nat.mul_pos h_pos_U12_den h_pos_S5_41_den
    nlinarith
  · -- Case `41 ∈ U`: swap `f_s2(41) ≤ f_t4(41)` and use `insert 41 U12 ⊆ U`
    have h41_er : 41 ∈ U.erase q := Finset.mem_erase.mpr ⟨Ne.symm hq_ne_41, h41_U⟩
    have hU12_41_sub : insert 41 U12 ⊆ U := Finset.insert_subset h41_U hU12_sub
    have hS_b := prod_sub_fs2_le hS5
    have hU_b :
        (((41 ^ 5 - 1) * ∏ r ∈ U12.erase q, (r ^ 5 - 1)) * (if q ∈ U12 then q + 1 else 1)) *
          ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) ≤
        (((41 - 1) * 41 ^ 4) * ∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1) *
          ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1)) := by
      have hsub : insert 41 (U12.erase q) ⊆ U.erase q :=
        Finset.insert_subset h41_er (Finset.erase_subset_erase q hU12_sub)
      have hsb := prod_sub_ft4_le hsub (fun r hr => hU_ge r (Finset.mem_erase.mp hr).2)
      have h41_not_er : (41 : ℕ) ∉ U12.erase q :=
        fun h => h41_not_U12 (Finset.mem_erase.mp h).2
      rw [Finset.prod_insert h41_not_er, Finset.prod_insert h41_not_er] at hsb
      by_cases hq12 : q ∈ U12
      · have hqU : q ∈ U := hU12_sub hq12
        simp only [hq12, hqU, ↓reduceIte]
        have := Nat.mul_le_mul_right (q * (q + 1)) hsb; linarith
      · simp only [hq12, ↓reduceIte]
        by_cases hqU : q ∈ U
        · simp only [hqU, ↓reduceIte]
          have := Nat.mul_le_mul hsb (show q ≤ q + 1 by omega); linarith
        · simp only [hqU, ↓reduceIte]; simpa using hsb
    have h41_swap := fs2_41_le_ft4_41
    have h_pos_core_U_den :
        0 < (∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1) := by
      refine Nat.mul_pos (Finset.prod_pos (fun r hr => ?_)) (by split_ifs <;> omega)
      have hr2 := hU_ge r (hU12_sub (Finset.mem_erase.mp hr).2)
      exact Nat.mul_pos (by omega) (by positivity)
    have hS5_41_n : ∏ p ∈ S5_41, (p ^ 2 + p + 1) = (41 ^ 2 + 41 + 1) * ∏ p ∈ S5, (p ^ 2 + p + 1) := by
      rw [hS5_41_eq, Finset.prod_insert h41_not_S5]
    have hS5_41_d : ∏ p ∈ S5_41, p ^ 2 = 41 ^ 2 * ∏ p ∈ S5, p ^ 2 := by
      rw [hS5_41_eq, Finset.prod_insert h41_not_S5]
    have hU_chain :
        (((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) * (41 ^ 2 + 41 + 1)) *
          ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) ≤
        ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * 41 ^ 2) *
          ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1)) := by
      have h1 : (((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) * (41 ^ 2 + 41 + 1)) *
          (((41 - 1) * 41 ^ 4) * ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1))) ≤
          ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * 41 ^ 2) *
          (((41 ^ 5 - 1) * (∏ r ∈ U12.erase q, (r ^ 5 - 1))) * (if q ∈ U12 then q + 1 else 1)) := by
        have := Nat.mul_le_mul h_core_U h41_swap
        linarith
      have h2 := Nat.mul_le_mul_right ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1)) h1
      have h3 := Nat.mul_le_mul_left ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * 41 ^ 2) hU_b
      have h_pos_fac : 0 < ((41 - 1) * 41 ^ 4) *
          ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1)) :=
        Nat.mul_pos (by norm_num) h_pos_core_U_den
      have h4 : ((((13 + 1) * ∏ r ∈ U12.erase 13, (r ^ 5 - 1)) * (41 ^ 2 + 41 + 1)) *
            ((∏ r ∈ U.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U then q else 1))) *
            (((41 - 1) * 41 ^ 4) * ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1))) ≤
          (((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * 41 ^ 2) *
            ((∏ r ∈ U.erase q, (r ^ 5 - 1)) * (if q ∈ U then q + 1 else 1))) *
            (((41 - 1) * 41 ^ 4) * ((∏ r ∈ U12.erase q, ((r - 1) * r ^ 4)) * (if q ∈ U12 then q else 1))) := by
        nlinarith
      exact Nat.le_of_mul_le_mul_right h4 h_pos_fac
    have hfull := combine_le_mul hU_chain hS_b
    rw [hS5_41_n, hS5_41_d] at h_gt2
    have h_mul_gt := Nat.mul_lt_mul_of_pos_right h_gt2 (Nat.mul_pos h_pos_U_den h_pos_S2_den)
    have h_mul_le := Nat.mul_le_mul_left
      ((13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * (41 ^ 2 * ∏ p ∈ S5, p ^ 2)) h_abundance_le_two
    have hpos_all : 0 < (13 * ∏ r ∈ U12.erase 13, ((r - 1) * r ^ 4)) * (41 ^ 2 * ∏ p ∈ S5, p ^ 2) := by
      rw [← hS5_41_d]; exact Nat.mul_pos h_pos_U12_den h_pos_S5_41_den
    nlinarith

end RedBT4SixToTenElimination
