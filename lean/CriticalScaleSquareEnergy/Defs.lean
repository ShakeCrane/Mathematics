import Mathlib

open Finset

namespace CriticalScaleSquareEnergy

/-- Window height `H_n = ⌊λ √n⌋`. -/
noncomputable def windowHeight (lam : ℝ) (n : ℕ) : ℕ :=
  Nat.floor (lam * Real.sqrt (n : ℝ))

/-- The short interval of squares `A_n(λ) = {j^2 : n ≤ j ≤ n + ⌊λ √n⌋}`. -/
noncomputable def squareInterval (lam : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc n (n + windowHeight lam n)).image (fun j => j ^ 2)

/-- Ordered additive energy `E_+(A) = #{(x₁,x₂,x₃,x₄) ∈ A⁴ : x₁+x₂ = x₃+x₄}`. -/
def additiveEnergy (A : Finset ℕ) : ℕ :=
  (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)).card

/-- Nontrivial ordered additive energy `E*(A) = E_+(A) - (2|A|² - |A|)`. -/
def nontrivialEnergy (A : Finset ℕ) : ℕ :=
  additiveEnergy A - (2 * A.card ^ 2 - A.card)

/-- Dyadic-block sum `E_λ(X) = ∑_{X ≤ n < 2X} E*(A_n(λ))`. -/
noncomputable def dyadicEnergy (lam : ℝ) (X : ℕ) : ℕ :=
  ∑ n ∈ Finset.Ico X (2 * X), nontrivialEnergy (squareInterval lam n)

/-- Divisor weight `W_0(q) = ∑_{d ∣ q} φ(d)/d`. -/
noncomputable def divisorWeight (q : ℕ) : ℝ :=
  ∑ d ∈ q.divisors, (Nat.totient d : ℝ) / (d : ℝ)

/-- CRT zero-product congruence density `ρ(q) = (1/q) ∑_{d ∣ q} φ(d)/d`. -/
noncomputable def crtDensity (q : ℕ) : ℝ :=
  divisorWeight q / (q : ℝ)

/-- Active integer parameter set `{k ≥ 1 : 8k < λ²}`. -/
noncomputable def kRange (lam : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (lam ^ 2 / 8))).filter (fun k => (8 * k : ℝ) < lam ^ 2)

/-- Main asymptotic constant `C(λ)` from Theorem 5.1. -/
noncomputable def mainConstant (lam : ℝ) : ℝ :=
  (16 / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
    ∑ k ∈ kRange lam,
      divisorWeight (2 * k) *
        (lam * Real.arcosh (lam / Real.sqrt (8 * (k : ℝ))) - Real.sqrt (lam ^ 2 - 8 * (k : ℝ)))

/-- The integrand `F_{q,λ}(s, t) = max(0, λ √(st/q) - s - t) · 1_{q ≤ st ≤ 2q}`. -/
noncomputable def weightF (q lam s t : ℝ) : ℝ :=
  if q ≤ s * t ∧ s * t ≤ 2 * q then
    max 0 (lam * Real.sqrt (s * t / q) - s - t)
  else 0

/-- The integral formula `I(q, λ)` from Lemma 4.1. -/
noncomputable def mainIntegralFormula (q lam : ℝ) : ℝ :=
  (4 * q / 3 : ℝ) * (2 * Real.sqrt 2 - 1) *
    (lam * Real.arcosh (lam / (2 * Real.sqrt q)) - Real.sqrt (lam ^ 2 - 4 * q))

lemma mem_kRange {lam : ℝ} {k : ℕ} :
    k ∈ kRange lam ↔ 1 ≤ k ∧ (8 * k : ℝ) < lam ^ 2 := by
  simp only [kRange, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hk1, _⟩, hlt⟩; exact ⟨hk1, hlt⟩
  · rintro ⟨hk1, hlt⟩
    refine ⟨⟨hk1, ?_⟩, hlt⟩
    exact Nat.le_floor (by linarith)

/-- Trivial ordered additive quadruples in `A` have exact cardinality `2|A|² - |A|`. -/
lemma card_trivial_quadruples (A : Finset ℕ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = p.2.2))).card =
    2 * A.card ^ 2 - A.card := by
  let S := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let T1 := S.filter (fun p => p.1.1 = p.2.1 ∧ p.1.2 = p.2.2)
  let T2 := S.filter (fun p => p.1.1 = p.2.2 ∧ p.1.2 = p.2.1)
  have hunion : S.filter (fun p =>
      p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = p.2.2)) = T1 ∪ T2 := by
    ext p
    simp only [T1, T2, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hsum, h1 | h2⟩
      · left; exact ⟨hp, h1, by omega⟩
      · right; exact ⟨hp, h2, by omega⟩
    · rintro (⟨hp, h1, h2⟩ | ⟨hp, h1, h2⟩)
      · exact ⟨hp, by omega, Or.inl h1⟩
      · exact ⟨hp, by omega, Or.inr h1⟩
  have hT1 : T1.card = A.card ^ 2 := by
    have hbij : T1 = (A ×ˢ A).image (fun p => (p, p)) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [T1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, ⟨_, _⟩⟩, rfl, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hx, hy⟩⟩, rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_product, sq]
  have hT2 : T2.card = A.card ^ 2 := by
    have hbij : T2 = (A ×ˢ A).image (fun p => (p, (p.2, p.1))) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [T2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, ⟨_, _⟩⟩, rfl, rfl⟩
        exact ⟨(a, b), ⟨ha, hb⟩, rfl, ⟨rfl, rfl⟩⟩
      · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩, rfl, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
      Finset.card_product, sq]
  have hinter : (T1 ∩ T2).card = A.card := by
    have hbij : T1 ∩ T2 = A.image (fun a => ((a, a), (a, a))) := by
      ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
      simp only [T1, T2, S, Finset.mem_inter, Finset.mem_filter, Finset.mem_product,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨ha, _⟩, _⟩, rfl, rfl⟩, ⟨_, h1, _⟩⟩
        subst h1
        exact ⟨a, ha, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · rintro ⟨x, hx, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact ⟨⟨⟨⟨hx, hx⟩, ⟨hx, hx⟩⟩, rfl, rfl⟩, ⟨⟨⟨hx, hx⟩, ⟨hx, hx⟩⟩, rfl, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1)]
  rw [hunion]
  have hcu := Finset.card_union_add_card_inter T1 T2
  rw [hT1, hT2, hinter] at hcu
  omega

/-- `E*(A)` equals the exact cardinality of nontrivial ordered additive quadruples in `A`. -/
theorem nontrivialEnergy_eq_card_nontrivial (A : Finset ℕ) :
    nontrivialEnergy A =
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun p =>
      p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2)).card := by
  let S := (A ×ˢ A) ×ˢ (A ×ˢ A)
  let All := S.filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2)
  let Triv := S.filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ (p.1.1 = p.2.1 ∨ p.1.1 = p.2.2))
  let NonTriv := S.filter (fun p => p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ p.1.1 ≠ p.2.1 ∧ p.1.1 ≠ p.2.2)
  have hdisj : Disjoint Triv NonTriv := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Triv, NonTriv, Finset.mem_filter] at hp1 hp2
    rcases hp1.2.2 with h | h
    · exact hp2.2.2.1 h
    · exact hp2.2.2.2 h
  have hunion : All = Triv ∪ NonTriv := by
    ext p
    simp only [All, Triv, NonTriv, Finset.mem_filter, Finset.mem_union]
    tauto
  have hcard : All.card = Triv.card + NonTriv.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have htriv : Triv.card = 2 * A.card ^ 2 - A.card := card_trivial_quadruples A
  unfold nontrivialEnergy additiveEnergy
  change All.card - (2 * A.card ^ 2 - A.card) = NonTriv.card
  omega

end CriticalScaleSquareEnergy
