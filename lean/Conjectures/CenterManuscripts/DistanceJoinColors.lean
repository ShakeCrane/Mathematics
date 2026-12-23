import Mathlib

theorem Conjectures.CenterManuscripts.DistanceJoinColors : (by
  classical
  exact ∀ (k m : ℕ), 0 < m → ∀ G : SimpleGraph (Fin (2*k+1) ⊕ Fin m), (∀ i j, i ≠ j → G.Adj (.inl i) (.inl j)) → (∀ i j, ¬ G.Adj (.inr i) (.inr j)) → (∀ i j, G.Adj (.inl i) (.inr j)) → G.chromaticNumber = ↑(2*k+2 : ℕ)) := by
  intro k m hm G hcl hind hjoin
  have hcol : G.Colorable (2 * k + 2) := by
    refine ⟨{ toFun := fun v => match v with
                | .inl i => i.castSucc
                | .inr _ => Fin.last (2 * k + 1)
              map_rel' := by
                intro a b hab
                cases a with
                | inl i =>
                  cases b with
                  | inl j =>
                    intro heq
                    exact G.loopless.irrefl _ (Fin.castSucc_injective _ heq ▸ hab)
                  | inr j => exact Fin.castSucc_ne_last i
                | inr i =>
                  cases b with
                  | inl j => exact (Fin.castSucc_ne_last j).symm
                  | inr j => exact (hind i j hab).elim }⟩
  apply le_antisymm
  · simpa [Fintype.card_fin] using hcol.chromaticNumber_le
  · by_contra hlt
    push Not at hlt
    have hlt' : G.chromaticNumber ≤ ↑(2 * k + 1 : ℕ) := by
      rw [show (↑(2 * k + 2 : ℕ) : ℕ∞) = ↑(2 * k + 1 : ℕ) + 1 by norm_cast] at hlt
      exact Order.le_of_lt_add_one hlt
    have hcol' : G.Colorable (2 * k + 1) := by
      exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hlt'
    obtain ⟨col⟩ := hcol'
    let S : Finset (Fin (2*k+1) ⊕ Fin m) :=
      Finset.image Sum.inl Finset.univ ∪ {.inr ⟨0, hm⟩}
    have hcard : S.card = 2 * k + 2 := by
      have hdisj : Disjoint (Finset.image (Sum.inl : Fin (2*k+1) → Fin (2*k+1) ⊕ Fin m) Finset.univ)
          {.inr ⟨0, hm⟩} := by
        simp [Finset.disjoint_singleton_right]
      rw [Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    have hinj : Set.InjOn col (S : Set (Fin (2*k+1) ⊕ Fin m)) := by
      intro a ha b hb heq
      by_contra hab
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at ha hb
      have hadj : G.Adj a b := by
        rcases ha with ⟨i, rfl⟩ | rfl <;> rcases hb with ⟨j, rfl⟩ | rfl
        · exact hcl i j fun h => hab (by rw [h])
        · exact hjoin i ⟨0, hm⟩
        · exact (hjoin j ⟨0, hm⟩).symm
        · exact (hab rfl).elim
      exact col.map_rel' hadj heq
    have hle := Finset.card_le_card_of_injOn col (fun a _ => Finset.mem_univ (col a)) hinj
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hle
    omega
