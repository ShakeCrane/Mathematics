import CriticalScaleSquareEnergy.Defs

open Finset

namespace CriticalScaleSquareEnergy

/-- Lemma 2.1 (forward & uniqueness): Every sorted nontrivial square collision
    `a² + d² = b² + c²` (`a < b ≤ c < d`) has unique positive parameters `(k, u, v)`
    with `u ≤ v`, `2k ∣ uv`, `b = a + u + 2k`, `c = a + v + 2k`, `d = a + u + v + 2k`,
    and `uv = 2k(a + k)`. -/
theorem param_forward {a b c d : ℕ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : a ^ 2 + d ^ 2 = b ^ 2 + c ^ 2) :
    ∃! p : ℕ × ℕ × ℕ,
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧
      (2 * p.1) ∣ (p.2.1 * p.2.2) ∧
      b = a + p.2.1 + 2 * p.1 ∧
      c = a + p.2.2 + 2 * p.1 ∧
      d = a + p.2.1 + p.2.2 + 2 * p.1 ∧
      p.2.1 * p.2.2 = 2 * p.1 * (a + p.1) := by
  have hba_gt_dc : d - c < b - a := by
    have h1 : (d - c) * (d + c) = (b - a) * (b + a) := by
      zify [le_of_lt hab, le_of_lt hcd]
      have hz : (a : ℤ) ^ 2 + (d : ℤ) ^ 2 = (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by exact_mod_cast heq
      nlinarith
    have h2 : b + a < d + c := by omega
    have h3 : 0 < d - c := by omega
    nlinarith
  set q := (b - a) - (d - c)
  have hq_pos : 0 < q := by omega
  have hq_even : 2 ∣ q := by
    have hsq : ∀ x : ℕ, x ^ 2 % 2 = x % 2 := fun x => by
      rw [sq, Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    have h1 : (a + d) % 2 = (b + c) % 2 := by
      have hL : (a ^ 2 + d ^ 2) % 2 = (a + d) % 2 := by
        rw [Nat.add_mod, hsq a, hsq d, ← Nat.add_mod]
      have hR : (b ^ 2 + c ^ 2) % 2 = (b + c) % 2 := by
        rw [Nat.add_mod, hsq b, hsq c, ← Nat.add_mod]
      rw [← hL, ← hR, heq]
    omega
  rcases hq_even with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by omega
  set u := d - c
  set v := d - b
  have hu_pos : 1 ≤ u := by omega
  have huv : u ≤ v := by omega
  have hb : b = a + u + 2 * k := by omega
  have hc : c = a + v + 2 * k := by omega
  have hd : d = a + u + v + 2 * k := by omega
  have hmul : u * v = 2 * k * (a + k) := by
    have hz : (a : ℤ) ^ 2 + (d : ℤ) ^ 2 = (b : ℤ) ^ 2 + (c : ℤ) ^ 2 := by exact_mod_cast heq
    have hbz : (b : ℤ) = a + u + 2 * k := by exact_mod_cast hb
    have hcz : (c : ℤ) = a + v + 2 * k := by exact_mod_cast hc
    have hdz : (d : ℤ) = a + u + v + 2 * k := by exact_mod_cast hd
    have hmz : (u : ℤ) * v = 2 * k * (a + k) := by nlinarith
    exact_mod_cast hmz
  refine ⟨(k, u, v), ⟨hk_pos, hu_pos, huv, ⟨a + k, hmul⟩, hb, hc, hd, hmul⟩, ?_⟩
  rintro ⟨k', u', v'⟩ ⟨_, _, _, _, hb', hc', hd', _⟩
  dsimp only at hb' hc' hd'
  ext <;> dsimp only <;> omega

/-- Lemma 2.1 (converse): Positive `(k, u, v)` with `2k ∣ uv` and `uv ≥ 2k(k + 1)`
    produce a valid positive integer square collision. -/
theorem param_converse {k u v a : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hmul : u * v = 2 * k * (a + k)) :
    let b := a + u + 2 * k
    let c := a + v + 2 * k
    let d := a + u + v + 2 * k
    a < b ∧ a < c ∧ b < d ∧ c < d ∧ a ^ 2 + d ^ 2 = b ^ 2 + c ^ 2 := by
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  zify
  have hmz : (u : ℤ) * v = 2 * k * (a + k) := by exact_mod_cast hmul
  nlinarith

/-- Any nontrivial ordered quadruple of indices `(x₁, x₂, x₃, x₄)` with `x₁² + x₂² = x₃² + x₄²`
    and `x₁ ≠ x₃, x₁ ≠ x₄` maps onto a unique ordered parameter triple `(k, u, v)` with
    4-to-1 multiplicity. -/
lemma collision_ordering {x₁ x₂ x₃ x₄ : ℕ}
    (heq : x₁ ^ 2 + x₂ ^ 2 = x₃ ^ 2 + x₄ ^ 2) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) :
    (min x₁ x₂ < min x₃ x₄ ∧ max x₃ x₄ < max x₁ x₂) ∨
    (min x₃ x₄ < min x₁ x₂ ∧ max x₁ x₂ < max x₃ x₄) := by
  have h23 : x₂ ≠ x₃ := by
    intro h; subst h
    have : x₁ ^ 2 = x₄ ^ 2 := by omega
    exact h14 (by nlinarith)
  have h24 : x₂ ≠ x₄ := by
    intro h; subst h
    have : x₁ ^ 2 = x₃ ^ 2 := by omega
    exact h13 (by nlinarith)
  rcases lt_trichotomy (min x₁ x₂) (min x₃ x₄) with hlt | heq_min | hgt
  · left
    refine ⟨hlt, ?_⟩
    by_contra hle
    push Not at hle
    have h1 : (min x₁ x₂) ^ 2 + (max x₁ x₂) ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
      rcases le_total x₁ x₂ with h | h <;> simp [h, add_comm]
    have h2 : (min x₃ x₄) ^ 2 + (max x₃ x₄) ^ 2 = x₃ ^ 2 + x₄ ^ 2 := by
      rcases le_total x₃ x₄ with h | h <;> simp [h, add_comm]
    have hsq1 : (min x₁ x₂) ^ 2 < (min x₃ x₄) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
    have hsq2 : (max x₁ x₂) ^ 2 ≤ (max x₃ x₄) ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  · exfalso
    rcases le_total x₁ x₂ with h1 | h1 <;> rcases le_total x₃ x₄ with h2 | h2 <;>
      simp [h1, h2] at heq_min <;> omega
  · right
    refine ⟨hgt, ?_⟩
    by_contra hle
    push Not at hle
    have h1 : (min x₁ x₂) ^ 2 + (max x₁ x₂) ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
      rcases le_total x₁ x₂ with h | h <;> simp [h, add_comm]
    have h2 : (min x₃ x₄) ^ 2 + (max x₃ x₄) ^ 2 = x₃ ^ 2 + x₄ ^ 2 := by
      rcases le_total x₃ x₄ with h | h <;> simp [h, add_comm]
    have hsq1 : (min x₃ x₄) ^ 2 < (min x₁ x₂) ^ 2 := Nat.pow_lt_pow_left hgt (by norm_num)
    have hsq2 : (max x₃ x₄) ^ 2 ≤ (max x₁ x₂) ^ 2 := Nat.pow_le_pow_left hle 2
    omega

/-- Critical-scale threshold (2.2): if `1 ≤ n`, `k ≥ 1`, `u, v ≥ 1`, `2k ∣ uv`,
    `n + k ≤ uv/(2k)`, and `uv/(2k) + u + v + k ≤ n + H_n`, then `8k < λ²`. -/
theorem critical_scale_bound {lam : ℝ} (hlam : 0 < lam) {n k u v : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ k) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hdvd : (2 * k) ∣ (u * v))
    (hlo : n + k ≤ u * v / (2 * k))
    (hhi : u * v / (2 * k) + u + v + k ≤ n + windowHeight lam n) :
    (8 * k : ℝ) < lam ^ 2 := by
  set a := u * v / (2 * k) - k
  have ha_ge : n ≤ a := by omega
  have hmul : u * v = 2 * k * (a + k) := by
    have h1 : 2 * k * (u * v / (2 * k)) = u * v := Nat.mul_div_cancel' hdvd
    have h2 : a + k = u * v / (2 * k) := by omega
    rw [h2, h1]
  have hH_ge : u + v + 2 * k ≤ windowHeight lam n := by omega
  have hH_le : (windowHeight lam n : ℝ) ≤ lam * Real.sqrt (n : ℝ) :=
    Nat.floor_le (by positivity)
  have hsum_le : (u : ℝ) + (v : ℝ) + 2 * (k : ℝ) ≤ lam * Real.sqrt (n : ℝ) := by
    have : ((u + v + 2 * k : ℕ) : ℝ) ≤ (windowHeight lam n : ℝ) := by exact_mod_cast hH_ge
    push_cast at this
    linarith
  have hamgm : 4 * (u : ℝ) * (v : ℝ) ≤ ((u : ℝ) + (v : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ((u : ℝ) - (v : ℝ))]
  have hmulR : (u : ℝ) * (v : ℝ) = 2 * (k : ℝ) * ((a : ℝ) + (k : ℝ)) := by exact_mod_cast hmul
  have haR : (n : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_ge
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have huv_lt : (u : ℝ) + (v : ℝ) < lam * Real.sqrt (n : ℝ) := by linarith
  have hsq : ((u : ℝ) + (v : ℝ)) ^ 2 < (lam * Real.sqrt (n : ℝ)) ^ 2 := by
    have hnn : 0 ≤ (u : ℝ) + (v : ℝ) := by positivity
    nlinarith
  have hnsq : (lam * Real.sqrt (n : ℝ)) ^ 2 = lam ^ 2 * (n : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hnsq] at hsq
  have h8kn : 8 * (k : ℝ) * (n : ℝ) < 4 * (u : ℝ) * (v : ℝ) := by
    have h4uv : 4 * (u : ℝ) * (v : ℝ) = 4 * ((u : ℝ) * (v : ℝ)) := by ring
    rw [h4uv, hmulR]
    nlinarith
  have hfin : 8 * (k : ℝ) * (n : ℝ) < lam ^ 2 * (n : ℝ) := by linarith
  nlinarith

/-- The finite set of active ordered parameter triples `(k, (u, v))` for window `[n, n + H_n]`. -/
noncomputable def activeParams (lam : ℝ) (n : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  (kRange lam ×ˢ (Finset.Icc 1 (windowHeight lam n) ×ˢ Finset.Icc 1 (windowHeight lam n))).filter
    (fun p =>
      let k := p.1
      let u := p.2.1
      let v := p.2.2
      (2 * k) ∣ (u * v) ∧
      n + k ≤ u * v / (2 * k) ∧
      u * v / (2 * k) + u + v + k ≤ n + windowHeight lam n)

/-- Lemma 2.2 (Exact energy count, Eq. 2.1):
    For every `λ > 0` and `n ≥ 1`, `E*(A_n(λ)) = 4 · #activeParams(λ, n)`. -/
theorem exact_energy_count {lam : ℝ} (hlam : 0 < lam) {n : ℕ} (hn : 1 ≤ n) :
    nontrivialEnergy (squareInterval lam n) = 4 * (activeParams lam n).card := by
  rw [nontrivialEnergy_eq_card_nontrivial]
  set H := windowHeight lam n
  set I := Finset.Icc n (n + H)
  -- Transfer from squares in `A_n(λ)` to indices in `I = [n, n + H]` via injectivity of `j ↦ j^2`.
  let QuadIdx := (((I ×ˢ I) ×ˢ (I ×ˢ I)).filter (fun q =>
    q.1.1 ^ 2 + q.1.2 ^ 2 = q.2.1 ^ 2 + q.2.2 ^ 2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2))
  have hsq_inj : ∀ x y : ℕ, x ^ 2 = y ^ 2 → x = y := fun x y h => by nlinarith
  have hquad_eq :
      (((squareInterval lam n ×ˢ squareInterval lam n) ×ˢ
        (squareInterval lam n ×ˢ squareInterval lam n)).filter
        (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2)).card =
      QuadIdx.card := by
    have himg :
        ((squareInterval lam n ×ˢ squareInterval lam n) ×ˢ
          (squareInterval lam n ×ˢ squareInterval lam n)).filter
          (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2) =
        QuadIdx.image (fun q => ((q.1.1 ^ 2, q.1.2 ^ 2), (q.2.1 ^ 2, q.2.2 ^ 2))) := by
      ext ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
      simp only [QuadIdx, squareInterval, I, H, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨j1, hj1, rfl⟩, ⟨j2, hj2, rfl⟩⟩, ⟨⟨j3, hj3, rfl⟩, ⟨j4, hj4, rfl⟩⟩⟩, hsum, h13, h14⟩
        refine ⟨((j1, j2), (j3, j4)), ⟨⟨⟨hj1, hj2⟩, ⟨hj3, hj4⟩⟩, hsum, ?_, ?_⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · intro h; dsimp only at h; subst h; exact h13 rfl
        · intro h; dsimp only at h; subst h; exact h14 rfl
      · rintro ⟨⟨⟨j1, j2⟩, ⟨j3, j4⟩⟩, ⟨⟨⟨hj1, hj2⟩, ⟨hj3, hj4⟩⟩, hsum, h13, h14⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        refine ⟨⟨⟨⟨j1, hj1, rfl⟩, ⟨j2, hj2, rfl⟩⟩, ⟨⟨j3, hj3, rfl⟩, ⟨j4, hj4, rfl⟩⟩⟩, hsum, ?_, ?_⟩
        · intro h; exact h13 (hsq_inj _ _ h)
        · intro h; exact h14 (hsq_inj _ _ h)
    rw [himg]
    refine Finset.card_image_of_injective _ ?_
    rintro ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩ ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rw [hsq_inj _ _ h1, hsq_inj _ _ h2, hsq_inj _ _ h3, hsq_inj _ _ h4]
  rw [hquad_eq]
  -- Biject `QuadIdx` with `(Fin 4) ×ˢ activeParams lam n`:
  -- A quadruple `((x₁, x₂), (x₃, x₄))` has two flags:
  --   side ∈ {0, 1}: whether the outer pair `(a, d)` is on the left (`x₁, x₂`) or right (`x₃, x₄`),
  --   flip ∈ {0, 1}: whether the outer pair is `(a, d)` or `(d, a)`.
  -- Once side and flip are fixed, the inner pair `(b, c)` is ordered!
  -- Wait: if `b = c` (`u = v`), `(b, c)` has 1 ordering, while if `b < c` (`u < v`), `(b, c)` has 2 orderings
  -- corresponding to `(u, v)` and `(v, u)`!
  -- Thus the map `((side, flip), (k, (u, v))) ↦ quadruple` is an EXACT bijection
  -- from `(Bool ×ˢ Bool) ×ˢ activeParams lam n` to `QuadIdx`!
  let Φ : (Bool × Bool) × (ℕ × (ℕ × ℕ)) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun ⟨⟨side, flip⟩, ⟨k, ⟨u, v⟩⟩⟩ =>
      let a := u * v / (2 * k) - k
      let b := a + u + 2 * k
      let c := a + v + 2 * k
      let d := a + u + v + 2 * k
      let outer := if flip then (d, a) else (a, d)
      let inner := (b, c)
      if side then (inner, outer) else (outer, inner)
  have hbij : QuadIdx = ((Finset.univ : Finset (Bool × Bool)) ×ˢ activeParams lam n).image Φ := by
    ext ⟨⟨x1, x2⟩, ⟨x3, x4⟩⟩
    simp only [QuadIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩, heq, h13, h14⟩
      simp only [I, Finset.mem_Icc] at hx1 hx2 hx3 hx4
      rcases collision_ordering heq h13 h14 with ⟨hmin, hmax⟩ | ⟨hmin, hmax⟩
      · -- Outer pair is `(x1, x2)`, inner pair is `(x3, x4)` (side = false).
        set a := min x1 x2
        set d := max x1 x2
        set b := min x3 x4
        set c := max x3 x4
        have hab : a < b := hmin
        have hbc : b ≤ c := min_le_max
        have hcd : c < d := hmax
        have heq' : a ^ 2 + d ^ 2 = b ^ 2 + c ^ 2 := by
          have h1 : a ^ 2 + d ^ 2 = x1 ^ 2 + x2 ^ 2 := by
            rcases le_total x1 x2 with h | h <;> simp [a, d, min_eq_left, max_eq_right, min_eq_right, max_eq_left, h, add_comm]
          have h2 : b ^ 2 + c ^ 2 = x3 ^ 2 + x4 ^ 2 := by
            rcases le_total x3 x4 with h | h <;> simp [b, c, min_eq_left, max_eq_right, min_eq_right, max_eq_left, h, add_comm]
          omega
        rcases (param_forward hab hbc hcd heq').exists with ⟨⟨k, u0, v0⟩, hk1, hu0, huv0, hdvd0, hb0, hc0, hd0, hmul0⟩
        dsimp only at hk1 hu0 huv0 hdvd0 hb0 hc0 hd0 hmul0
        -- Choose `(u, v)` matching the order of `(x3, x4)`:
        -- if `x3 ≤ x4` then `(u, v) = (u0, v0)` (so `b = x3, c = x4`);
        -- else `(u, v) = (v0, u0)` (so `a+u+2k = c = x3, a+v+2k = b = x4`).
        let u := if x3 ≤ x4 then u0 else v0
        let v := if x3 ≤ x4 then v0 else u0
        let flip := decide (x2 < x1)
        have huv_mul : u * v = 2 * k * (a + k) := by
          by_cases h34 : x3 ≤ x4 <;> simp [u, v, h34, hmul0, mul_comm]
        have hdvd : (2 * k) ∣ (u * v) := ⟨a + k, huv_mul⟩
        have hdiv : u * v / (2 * k) = a + k := by
          rw [huv_mul, Nat.mul_div_right _ (by omega)]
        have ha_lo : n ≤ a := le_min hx1.1 hx2.1
        have hd_hi : d ≤ n + H := max_le hx1.2 hx2.2
        have hlo : n + k ≤ u * v / (2 * k) := by omega
        have hhi : u * v / (2 * k) + u + v + k ≤ n + H := by
          have : d = a + u + v + 2 * k := by
            by_cases h34 : x3 ≤ x4 <;> simp [u, v, h34, hd0] <;> omega
          omega
        have hu1 : 1 ≤ u := by by_cases h34 : x3 ≤ x4 <;> simp [u, h34] <;> omega
        have hv1 : 1 ≤ v := by by_cases h34 : x3 ≤ x4 <;> simp [v, h34] <;> omega
        have hk_lt : (8 * k : ℝ) < lam ^ 2 :=
          critical_scale_bound hlam hn hk1 hu1 hv1 hdvd hlo hhi
        refine ⟨((false, flip), (k, (u, v))), ?_, ?_⟩
        · simp only [activeParams, Finset.mem_filter, Finset.mem_product, mem_kRange, Finset.mem_Icc]
          refine ⟨⟨⟨hk1, hk_lt⟩, ⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩⟩, hdvd, hlo, hhi⟩
        · dsimp only [Φ]
          have ha_eq : u * v / (2 * k) - k = a := by omega
          rw [ha_eq]
          have houter : (if flip then (a + u + v + 2 * k, a) else (a, a + u + v + 2 * k)) = (x1, x2) := by
            have hd_eq : a + u + v + 2 * k = d := by
              by_cases h34 : x3 ≤ x4 <;> simp [u, v, h34, hd0] <;> omega
            rw [hd_eq]
            by_cases h21 : x2 < x1
            · simp [flip, h21, a, d, min_eq_right (le_of_lt h21), max_eq_left (le_of_lt h21)]
            · push_neg at h21
              simp [flip, not_lt.mpr h21, a, d, min_eq_left h21, max_eq_right h21]
          have hinner : (a + u + 2 * k, a + v + 2 * k) = (x3, x4) := by
            by_cases h34 : x3 ≤ x4
            · simp [u, v, h34, ← hb0, ← hc0, b, c, min_eq_left h34, max_eq_right h34]
            · push_neg at h34
              simp [u, v, not_le.mpr h34, ← hb0, ← hc0, b, c, min_eq_right (le_of_lt h34), max_eq_left (le_of_lt h34)]
          simp [houter, hinner]
      · -- Outer pair is `(x3, x4)`, inner pair is `(x1, x2)` (side = true).
        set a := min x3 x4
        set d := max x3 x4
        set b := min x1 x2
        set c := max x1 x2
        have hab : a < b := hmin
        have hbc : b ≤ c := min_le_max
        have hcd : c < d := hmax
        have heq' : a ^ 2 + d ^ 2 = b ^ 2 + c ^ 2 := by
          have h1 : b ^ 2 + c ^ 2 = x1 ^ 2 + x2 ^ 2 := by
            rcases le_total x1 x2 with h | h <;> simp [b, c, min_eq_left, max_eq_right, min_eq_right, max_eq_left, h, add_comm]
          have h2 : a ^ 2 + d ^ 2 = x3 ^ 2 + x4 ^ 2 := by
            rcases le_total x3 x4 with h | h <;> simp [a, d, min_eq_left, max_eq_right, min_eq_right, max_eq_left, h, add_comm]
          omega
        rcases (param_forward hab hbc hcd heq').exists with ⟨⟨k, u0, v0⟩, hk1, hu0, huv0, hdvd0, hb0, hc0, hd0, hmul0⟩
        dsimp only at hk1 hu0 huv0 hdvd0 hb0 hc0 hd0 hmul0
        let u := if x1 ≤ x2 then u0 else v0
        let v := if x1 ≤ x2 then v0 else u0
        let flip := decide (x4 < x3)
        have huv_mul : u * v = 2 * k * (a + k) := by
          by_cases h12 : x1 ≤ x2 <;> simp [u, v, h12, hmul0, mul_comm]
        have hdvd : (2 * k) ∣ (u * v) := ⟨a + k, huv_mul⟩
        have hdiv : u * v / (2 * k) = a + k := by
          rw [huv_mul, Nat.mul_div_right _ (by omega)]
        have ha_lo : n ≤ a := le_min hx3.1 hx4.1
        have hd_hi : d ≤ n + H := max_le hx3.2 hx4.2
        have hlo : n + k ≤ u * v / (2 * k) := by omega
        have hhi : u * v / (2 * k) + u + v + k ≤ n + H := by
          have : d = a + u + v + 2 * k := by
            by_cases h12 : x1 ≤ x2 <;> simp [u, v, h12, hd0] <;> omega
          omega
        have hu1 : 1 ≤ u := by by_cases h12 : x1 ≤ x2 <;> simp [u, h12] <;> omega
        have hv1 : 1 ≤ v := by by_cases h12 : x1 ≤ x2 <;> simp [v, h12] <;> omega
        have hk_lt : (8 * k : ℝ) < lam ^ 2 :=
          critical_scale_bound hlam hn hk1 hu1 hv1 hdvd hlo hhi
        refine ⟨((true, flip), (k, (u, v))), ?_, ?_⟩
        · simp only [activeParams, Finset.mem_filter, Finset.mem_product, mem_kRange, Finset.mem_Icc]
          refine ⟨⟨⟨hk1, hk_lt⟩, ⟨⟨hu1, by omega⟩, ⟨hv1, by omega⟩⟩⟩, hdvd, hlo, hhi⟩
        · dsimp only [Φ]
          have ha_eq : u * v / (2 * k) - k = a := by omega
          rw [ha_eq]
          have houter : (if flip then (a + u + v + 2 * k, a) else (a, a + u + v + 2 * k)) = (x3, x4) := by
            have hd_eq : a + u + v + 2 * k = d := by
              by_cases h12 : x1 ≤ x2 <;> simp [u, v, h12, hd0] <;> omega
            rw [hd_eq]
            by_cases h43 : x4 < x3
            · simp [flip, h43, a, d, min_eq_right (le_of_lt h43), max_eq_left (le_of_lt h43)]
            · push_neg at h43
              simp [flip, not_lt.mpr h43, a, d, min_eq_left h43, max_eq_right h43]
          have hinner : (a + u + 2 * k, a + v + 2 * k) = (x1, x2) := by
            by_cases h12 : x1 ≤ x2
            · simp [u, v, h12, ← hb0, ← hc0, b, c, min_eq_left h12, max_eq_right h12]
            · push_neg at h12
              simp [u, v, not_le.mpr h12, ← hb0, ← hc0, b, c, min_eq_right (le_of_lt h12), max_eq_left (le_of_lt h12)]
          simp [houter, hinner]
    · rintro ⟨⟨⟨side, flip⟩, ⟨k, ⟨u, v⟩⟩⟩, hmem, hphi⟩
      simp only [activeParams, Finset.mem_filter, Finset.mem_product, mem_kRange, Finset.mem_Icc] at hmem
      rcases hmem with ⟨⟨⟨hk1, _⟩, ⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩⟩, hdvd, hlo, hhi⟩
      set a := u * v / (2 * k) - k
      have hmul : u * v = 2 * k * (a + k) := by
        have h1 : 2 * k * (u * v / (2 * k)) = u * v := Nat.mul_div_cancel' hdvd
        have h2 : a + k = u * v / (2 * k) := by omega
        rw [h2, h1]
      have hconv := param_converse hk1 hu1 hv1 hmul
      have hsqeq : a ^ 2 + (a + u + v + 2 * k) ^ 2 = (a + u + 2 * k) ^ 2 + (a + v + 2 * k) ^ 2 :=
        hconv.2.2.2.2
      dsimp only [Φ] at hphi
      rcases side with _ | _ <;> rcases flip with _ | _ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hphi <;>
        rcases hphi with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ <;>
        simp only [I, Finset.mem_Icc] <;>
        refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩⟩, ?_, by omega, by omega⟩ <;>
        linarith [hsqeq]
  rw [hbij, Finset.card_image_of_injOn]
  · rw [Finset.card_product]
    simp [Fintype.card_prod]
  · -- Injectivity of `Φ` on `(Bool × Bool) × activeParams lam n`:
    rintro ⟨⟨s1, f1⟩, ⟨k1, ⟨u1, v1⟩⟩⟩ h1 ⟨⟨s2, f2⟩, ⟨k2, ⟨u2, v2⟩⟩⟩ h2 hEq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and, activeParams,
      Finset.mem_filter, mem_kRange, Finset.mem_Icc] at h1 h2
    rcases h1 with ⟨⟨⟨hk1, _⟩, ⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩⟩, _, hlo1, _⟩
    rcases h2 with ⟨⟨⟨hk2, _⟩, ⟨⟨hu2, _⟩, ⟨hv2, _⟩⟩⟩, _, hlo2, _⟩
    dsimp only [Φ] at hEq
    -- Determine `s1 = s2` by comparing min of left pair vs min of right pair:
    have hs : s1 = s2 := by
      cases s1 <;> cases s2 <;> cases f1 <;> cases f2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq <;>
        try rfl
      all_goals omega
    subst hs
    have hf : f1 = f2 := by
      cases s1 <;> cases f1 <;> cases f2 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq <;>
        try rfl
      all_goals omega
    subst hf
    cases s1 <;> cases f1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hEq <;>
      rcases hEq with ⟨⟨hA, hB⟩, ⟨hC, hD⟩⟩ <;>
      ext <;> dsimp only <;> omega

/-- Below or at the Sidon threshold `λ ≤ √8`, the nontrivial energy vanishes identically. -/
theorem vanishing_below_threshold {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam ≤ Real.sqrt 8)
    {n : ℕ} (hn : 1 ≤ n) :
    nontrivialEnergy (squareInterval lam n) = 0 := by
  rw [exact_energy_count hlam0 hn]
  have hempty : kRange lam = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro k hk
    rw [mem_kRange] at hk
    have hsq : lam ^ 2 ≤ 8 := by
      have := mul_self_le_mul_self hlam0.le hlam
      rwa [← sq, Real.mul_self_sqrt (by norm_num)] at this
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
    linarith
  simp [activeParams, hempty]

end CriticalScaleSquareEnergy
