module
public import Mathlib
public import QuartileTwoDomination.Q3Boundary

@[expose] public section

namespace QuartileQ3Balanced

open QuartileQ3Boundary

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every connected `q3_boundary` graph (`|V| = 24, m = 2, a = 4, γ_2 = 14`) admits a
    **balanced Max-Cut** `(S, Sᶜ)` with `S.card = 12` (and `Sᶜ.card = 12`). -/
theorem q3_boundary_exists_balanced_maxCut
    (hconn : G.Connected) (hn : Fintype.card V = 24)
    (hm : ∀ k : ℕ, (Finset.univ.filter (fun v : V => G.degree v = k)).card ≤ 2)
    (ha : (lowDegSet G).card = 4) (hγ : gamma2 G = 14) :
    ∃ S : Finset V, (∀ T : Finset V, cutSize G T ≤ cutSize G S) ∧ S.card = 12 := by
  have heq : 2 * gamma2 G = Fintype.card V + (lowDegSet G).card := by omega
  have hflip_in : ∀ (S : Finset V), (∀ T : Finset V, cutSize G T ≤ cutSize G S) →
      ∀ v : V, v ∉ S → G.degree v = 2 →
      (∀ T : Finset V, cutSize G T ≤ cutSize G (insert v S)) ∧
      (insert v S).card = S.card + 1 := by
    intro S hmax v hv hvdeg
    have hmax_c : ∀ T : Finset V, cutSize G T ≤ cutSize G Sᶜ := by
      intro T; rw [cutSize_compl]; exact hmax T
    have hsplit := deg_two_split_of_two_mul_gamma2_eq G hmax_c heq hvdeg
    have hv_c : v ∈ Sᶜ := Finset.mem_compl.mpr hv
    have hcut := flip_deg_two_preserves_cutSize G hv_c hsplit
    have hins_eq : (Sᶜ.erase v)ᶜ = insert v S := by
      ext u; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_insert]; tauto
    refine ⟨?_, Finset.card_insert_of_notMem hv⟩
    intro T
    rw [← hins_eq, cutSize_compl, hcut, cutSize_compl]
    exact hmax T
  let deg2 : Finset V := Finset.univ.filter (fun v : V => G.degree v = 2)
  have hdeg2_card : deg2.card = 2 :=
    (q3_boundary_exact_low_degs G hconn (by omega) hm ha).2
  have hdeg2_sub : deg2 ⊆ lowDegSet G := by
    intro v hv
    simp only [deg2, lowDegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    omega
  have hfrom_le12 : ∀ (S : Finset V), (∀ T : Finset V, cutSize G T ≤ cutSize G S) →
      S.card ≤ 12 →
      ∃ S' : Finset V, (∀ T : Finset V, cutSize G T ≤ cutSize G S') ∧ S'.card = 12 := by
    intro S hmax hle12
    have hhi := (q3_boundary_high_side_cards_eq_ten G hn ha hγ hmax).1
    have hsp := Finset.card_sdiff_add_card_inter S (lowDegSet G)
    have h10 : 10 ≤ S.card := by omega
    by_cases h12 : S.card = 12
    · exact ⟨S, hmax, h12⟩
    · by_cases h11 : S.card = 11
      · have hint1 : (S ∩ lowDegSet G).card = 1 := by omega
        have hle_deg2 : (S ∩ deg2).card ≤ 1 :=
          le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hdeg2_sub)) (by omega)
        have hne : (deg2 \ S).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : deg2 ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have heq_int : S ∩ deg2 = deg2 := Finset.inter_eq_right.mpr hsub
          rw [heq_int] at hle_deg2
          omega
        obtain ⟨v, hv⟩ := hne
        have hv2 : v ∈ deg2 := (Finset.mem_sdiff.mp hv).1
        have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
        have hvdeg : G.degree v = 2 := (Finset.mem_filter.mp hv2).2
        obtain ⟨hmax1, hc1⟩ := hflip_in S hmax v hvS hvdeg
        exact ⟨insert v S, hmax1, by omega⟩
      · have hcard10 : S.card = 10 := by omega
        have hint0 : (S ∩ lowDegSet G).card = 0 := by omega
        have hdisj_deg2 : ∀ v ∈ deg2, v ∉ S := by
          intro v hv2 hvS
          have hmem : v ∈ S ∩ lowDegSet G := Finset.mem_inter.mpr ⟨hvS, hdeg2_sub hv2⟩
          have hpos : 0 < (S ∩ lowDegSet G).card := Finset.card_pos.mpr ⟨v, hmem⟩
          omega
        obtain ⟨v₁, hv₁, v₂, hv₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < deg2.card)
        have hv₁_deg : G.degree v₁ = 2 := (Finset.mem_filter.mp hv₁).2
        have hv₂_deg : G.degree v₂ = 2 := (Finset.mem_filter.mp hv₂).2
        obtain ⟨hmax1, hc1⟩ := hflip_in S hmax v₁ (hdisj_deg2 v₁ hv₁) hv₁_deg
        have hv₂_not : v₂ ∉ insert v₁ S := by
          simp only [Finset.mem_insert, not_or]
          exact ⟨hne12.symm, hdisj_deg2 v₂ hv₂⟩
        obtain ⟨hmax2, hc2⟩ := hflip_in (insert v₁ S) hmax1 v₂ hv₂_not hv₂_deg
        exact ⟨insert v₂ (insert v₁ S), hmax2, by omega⟩
  obtain ⟨S₀, _, hmax₀_mem⟩ := Finset.exists_max_image (Finset.univ : Finset (Finset V))
    (cutSize G) Finset.univ_nonempty
  have hmax₀ : ∀ T : Finset V, cutSize G T ≤ cutSize G S₀ :=
    fun T => hmax₀_mem T (Finset.mem_univ T)
  have hcard₀ : S₀.card + S₀ᶜ.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl, Finset.card_univ]
  by_cases hle : S₀.card ≤ 12
  · exact hfrom_le12 S₀ hmax₀ hle
  · have hmax₀_c : ∀ T : Finset V, cutSize G T ≤ cutSize G S₀ᶜ := by
      intro T; rw [cutSize_compl]; exact hmax₀ T
    exact hfrom_le12 S₀ᶜ hmax₀_c (by omega)

end QuartileQ3Balanced
