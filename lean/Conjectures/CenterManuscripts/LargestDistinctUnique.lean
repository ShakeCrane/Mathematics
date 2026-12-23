import Mathlib

theorem Conjectures.CenterManuscripts.LargestDistinctUnique : (by
  classical
  exact ∀ (S : Set ℝ) (D E : Finset ℝ), D.card = E.card → (∀ t ∈ D, t ∈ S) → (∀ t ∈ E, t ∈ S) → (∀ x ∈ S, x ∉ D → ∀ y ∈ D, x < y) → (∀ x ∈ S, x ∉ E → ∀ y ∈ E, x < y) → D = E) := by
  intro S D E hcard hD hE hmaxD hmaxE
  by_contra hne
  have hexD : ∃ y ∈ D, y ∉ E := by
    by_contra h
    push_neg at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  have hexE : ∃ x ∈ E, x ∉ D := by
    by_contra h
    push_neg at h
    exact hne (Finset.eq_of_subset_of_card_le h hcard.le).symm
  obtain ⟨y, hyD, hyE⟩ := hexD
  obtain ⟨x, hxE, hxD⟩ := hexE
  have h1 : x < y := hmaxD x (hE x hxE) hxD y hyD
  have h2 : y < x := hmaxE y (hD y hyD) hyE x hxE
  linarith
