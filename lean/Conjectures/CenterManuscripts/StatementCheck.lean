import Conjectures.CenterManuscripts

-- Public Goldbach Proofs task types (23 December 2026); see the Family 008 verification record.
example : (by
  classical
  exact ∀ n : ℕ, 0 < n → (¬10 ∣ n) → (Set.Infinite {m | (fun n m : ℕ => 0 < m ∧ ¬10 ∣ m ∧ ∃ x k : ℕ, 10^k ≤ x ∧ ¬10 ∣ x ∧ n*x=m*10^k ∧ (Nat.digits 10 x).Perm (Nat.digits 10 m ++ Nat.digits 10 n)) n m} ↔ (n%3 ≠ 1 ∧ ∃ p : ℕ, (p=2 ∨ p=5) ∧ p^(2*(Nat.digits 10 n).length-1) ∣ n))) := Conjectures.CenterManuscripts.FractionClassification

example : (by
  classical
  exact ∀ x y : ℕ, 0<x → 0<y → x≠y → (x+y).Prime → (Even x ↔ Odd y)) := Conjectures.CenterManuscripts.PyramidNeighbourParity

example : (by
  classical
  exact ∀ a b : ℝ, 1 ≤ |a-b| → |a-b| ≤ 2 → ∃ u v : ℝ, ∀ z : ℝ, 1 ≤ |a-z| → |a-z| ≤ 2 → 1 ≤ |b-z| → |b-z| ≤ 2 → z=u ∨ z=v) := Conjectures.CenterManuscripts.BookCommonNeighbours

example : (by
  classical
  exact ¬ (fun t : ℝ => ∃ x : Fin 5 → ℝ, Function.Injective x ∧ ∀ i j, i ≠ j → (i.val < 2 ∨ j.val < 2) → 1 ≤ |x i-x j| ∧ |x i-x j| ≤ t) 2 ∧ ∀ t : ℝ, 2 < t → (fun t : ℝ => ∃ x : Fin 5 → ℝ, Function.Injective x ∧ ∀ i j, i ≠ j → (i.val < 2 ∨ j.val < 2) → 1 ≤ |x i-x j| ∧ |x i-x j| ≤ t) t) := Conjectures.CenterManuscripts.BookCriticalFailure

example : (by
  classical
  exact ∀ p q a b n : ℕ, 0 < q → 0 < b → 0 < a → p.Coprime q → (p:ℝ)/q=(a:ℝ)/b → a+2≤n → p+2≤n) := Conjectures.CenterManuscripts.CriticalNumeratorBound

example : (by
  classical
  exact ∀ (k m : ℕ), 0 < m → ∀ G : SimpleGraph (Fin (2*k+1) ⊕ Fin m), (∀ i j, i ≠ j → G.Adj (.inl i) (.inl j)) → (∀ i j, ¬ G.Adj (.inr i) (.inr j)) → (∀ i j, G.Adj (.inl i) (.inr j)) → G.chromaticNumber = ↑(2*k+2 : ℕ)) := Conjectures.CenterManuscripts.DistanceJoinColors

example : (by
  classical
  exact ∀ (S : Set ℝ) (D E : Finset ℝ), D.card = E.card → (∀ t ∈ D, t ∈ S) → (∀ t ∈ E, t ∈ S) → (∀ x ∈ S, x ∉ D → ∀ y ∈ D, x < y) → (∀ x ∈ S, x ∉ E → ∀ y ∈ E, x < y) → D = E) := Conjectures.CenterManuscripts.LargestDistinctUnique

example : (by
  classical
  exact ∀ E O : ℕ → ℝ, (∀ᶠ n in Filter.atTop, 0 < O n) → Filter.Tendsto (fun n => E n / O n) Filter.atTop (nhds 1) → Filter.Tendsto (fun n => E n / (E n + O n)) Filter.atTop (nhds (1/2))) := Conjectures.CenterManuscripts.TreeParityFraction

example : (by
  classical
  exact ∀ (I : Type) (s : Finset I) (p q f : I → ℝ) (M : ℝ), (∀ i ∈ s, |f i| ≤ M) → |(∑ i ∈ s, p i * f i) - ∑ i ∈ s, q i * f i| ≤ M * ∑ i ∈ s, |p i - q i|) := Conjectures.CenterManuscripts.TreeResidualTestBound

example : (by
  classical
  exact ∀ (p E O : ℕ → ℝ) (L : ℝ), Filter.Tendsto p Filter.atTop (nhds (1/2)) → Filter.Tendsto (fun n => p n * E n + (1-p n) * O n) Filter.atTop (nhds L) → Filter.Tendsto (fun n => E n - O n) Filter.atTop (nhds 0) → Filter.Tendsto E Filter.atTop (nhds L) ∧ Filter.Tendsto O Filter.atTop (nhds L)) := Conjectures.CenterManuscripts.TreeConditionalTest

example : (by
  classical
  exact ∀ a b c d A B C D W V : ℝ, 0<V → 0<a-b-c-d → a≤A → B≤b → C≤c → D≤d → A-B-C-D ≤ W/V → 0<W) := Conjectures.CenterManuscripts.GlobalCellMass

example : (by
  classical
  exact let A := MvPolynomial (Fin 2) ℚ; ∀ p : A, Irreducible p → ∃ i : Fin 2, ¬ p ∣ MvPolynomial.pderiv i p) := Conjectures.CenterManuscripts.EliminationTransverse

example : (by
  classical
  exact ∀ (D : Set ℕ) (test : ℕ → ℕ → Bool), Computable₂ test → (∀ x ∈ D, ∃ n, test x n = true) → ∃ pick : ℕ →. ℕ, Partrec pick ∧ ∀ x ∈ D, ∃ n ∈ pick x, test x n = true ∧ ∀ m < n, test x m = false) := Conjectures.CenterManuscripts.MordellModelSearch
