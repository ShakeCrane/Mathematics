-- SPDX-License-Identifier: Apache-2.0
import ForestCover.F5B8
import ForestCover.F5K44All
import ForestCover.F5K44Valid
import ForestCover.F5K44Ham

/- The cycle need not be induced. Each parity class must be independent. -/
section CycleAbsorption

open ForestCoverBipartiteF5B8

theorem cycle8_absorption
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Fin 8 → V} (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 8, G.Adj (c i) (c (i + 1)))
    (hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx, ¬ G.Adj (c i) (c j))
    (hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx, ¬ G.Adj (c i) (c j))
    (hno5_ind : ∀ I : Finset V, I.card = 5 → ¬ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    (hno6 : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic)
    {k : ℕ} (hk : k ≤ 4)
    (u w : Fin k → V) (q : ∀ j : Fin k, G.Walk (u j) (w j))
    (hq : ∀ j : Fin k, (q j).IsPath)
    (hdisj_q : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      Disjoint (q j₁).support.toFinset (q j₂).support.toFinset)
    (hout_q : ∀ j : Fin k, ∀ i : Fin 8, c i ∉ (q j).support.toFinset)
    (hcov : ∀ v : V, (∀ i : Fin 8, v ≠ c i) → ∃ j : Fin k, v ∈ (q j).support.toFinset)
    (hind_u : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ¬ G.Adj (u j₁) (u j₂)) :
    ∃ a b : V, ∃ r : G.Walk a b, r.IsPath ∧ r.support.toFinset = Finset.univ := by
  classical
  have hu_mem : ∀ j : Fin k, u j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).start_mem_support
  have hw_mem : ∀ j : Fin k, w j ∈ (q j).support.toFinset := fun j =>
    List.mem_toFinset.mpr (q j).end_mem_support
  have hu_out : ∀ j : Fin k, ∀ i : Fin 8, u j ≠ c i := fun j i heq =>
    hout_q j i (heq ▸ hu_mem j)
  have hw_out : ∀ j : Fin k, ∀ i : Fin 8, w j ≠ c i := fun j i heq =>
    hout_q j i (heq ▸ hw_mem j)
  have hu_ne : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → u j₁ ≠ u j₂ := fun j₁ j₂ hne heq =>
    Finset.disjoint_left.mp (hdisj_q j₁ j₂ hne) (hu_mem j₁) (by rw [heq]; exact hu_mem j₂)
  let nb : V → Finset (Fin 8) := fun v => Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))
  have hno5 : ∀ I : Finset V, I.card = 5 → ¬ G.IsIndepSet (I : Set V) := by
    intro I hI h
    apply hno5_ind I hI
    intro a ha b hb hab
    exact h ha hb hab.ne hab
  have hv := fun v (hout : ∀ i : Fin 8, v ≠ c i) =>
    ForestCoverBipartiteF5K44All.k44_ext_valid0 G hc_inj hc_even hc_odd hno6
      (fun _ _ ha hi => ForestCoverBipartiteF5K44Valid.k44_ext_hit_indep G ha hi hno5)
      (fun _ _ _ hi => ForestCoverBipartiteF5K44Valid.isAcyclic_indep_plus_leaf_and_center G hi)
      hout
  obtain ⟨σ, hσ_inj, hσ_mem⟩ :=
    ForestCoverBipartiteF5K44Ham.k44_hall_matching_of_ext_cover G hc_inj hc_even hc_odd
      hno5_ind hno6 hk u w hu_out hu_ne hind_u
      (fun j => hv _ (hu_out j)) (fun j => hv _ (hw_out j))
  let T : Fin 8 → Finset V := fun i =>
    if h : ∃ j : Fin k, σ j = i then (q (Classical.choose h)).support.toFinset else ∅
  have hT_eq' : ∀ j : Fin k, T (σ j) = (q j).support.toFinset := fun j => by
    have h : ∃ j' : Fin k, σ j' = σ j := ⟨j, rfl⟩
    change (if h' : ∃ j' : Fin k, σ j' = σ j then (q (Classical.choose h')).support.toFinset else ∅) = _
    rw [dif_pos h]
    have hch : Classical.choose h = j := hσ_inj (Classical.choose_spec h)
    rw [hch]
  have hg : ∀ i : Fin 8, EdgeGadget G (c i) (c (i + 1)) (T i) := fun i => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]
      set j := Classical.choose h
      have hj : σ j = i := Classical.choose_spec h
      have hgood : GoodEdge (nb (u j)) (nb (w j)) i := by
        have := hσ_mem j; rw [hj] at this; exact (Finset.mem_filter.mp this).2
      have hne_c : c i ≠ c (i + 1) := (hc_adj i).ne
      rcases hgood with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact edgeGadget_splice G (q j) (hq j) (hout_q j i) (hout_q j (i + 1))
          hne_c (Finset.mem_filter.mp h1).2.symm (Finset.mem_filter.mp h2).2
      · have hrev_supp : (q j).reverse.support.toFinset = (q j).support.toFinset := by
          ext z; simp [SimpleGraph.Walk.support_reverse]
        rw [← hrev_supp]
        exact edgeGadget_splice G (q j).reverse (hq j).reverse
          (hrev_supp.symm ▸ hout_q j i) (hrev_supp.symm ▸ hout_q j (i + 1))
          hne_c (Finset.mem_filter.mp h2).2.symm (Finset.mem_filter.mp h1).2
    · simp only [T, dif_neg h]
      exact edgeGadget_direct G (hc_adj i)
  have hdisj_c : ∀ i : Fin 8, ∀ l : Fin 8, c l ∉ T i := fun i l => by
    by_cases h : ∃ j : Fin k, σ j = i
    · simp only [T, dif_pos h]; exact hout_q _ l
    · simp only [T, dif_neg h]; exact Finset.notMem_empty _
  have hdisj_T : ∀ i₁ i₂ : Fin 8, i₁ ≠ i₂ → Disjoint (T i₁) (T i₂) := fun i₁ i₂ hne => by
    by_cases h1 : ∃ j : Fin k, σ j = i₁ <;> by_cases h2 : ∃ j : Fin k, σ j = i₂
    · simp only [T, dif_pos h1, dif_pos h2]
      have hjne : Classical.choose h1 ≠ Classical.choose h2 := fun heq =>
        hne ((Classical.choose_spec h1).symm.trans (by rw [heq]; exact Classical.choose_spec h2))
      exact hdisj_q _ _ hjne
    · simp only [T, dif_pos h1, dif_neg h2, Finset.disjoint_empty_right]
    · simp only [T, dif_neg h1, dif_pos h2, Finset.disjoint_empty_left]
    · simp only [T, dif_neg h1, dif_neg h2, Finset.disjoint_empty_left]
  obtain ⟨a, b, r, hr, hrs⟩ := splice_eight_cycle_to_path G hc_inj T hg hdisj_c hdisj_T
  refine ⟨a, b, r, hr, ?_⟩
  rw [hrs]
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  by_cases hv : ∃ i : Fin 8, v = c i
  · obtain ⟨i, rfl⟩ := hv
    exact Or.inl ⟨i, rfl⟩
  · push Not at hv
    obtain ⟨j, hj⟩ := hcov v hv
    exact Or.inr ⟨σ j, by rwa [hT_eq' j]⟩

end CycleAbsorption
