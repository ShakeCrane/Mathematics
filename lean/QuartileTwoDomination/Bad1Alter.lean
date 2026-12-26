module
public import Mathlib
public import QuartileTwoDomination.Core

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Bad1Alter

open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Vertices outside `T0` with `0` neighbors in `T0`. -/
def bad0 (T0 : Finset V) : Finset V :=
  (Finset.univ \ T0).filter (fun v => (T0.filter (G.Adj v)).card = 0)

/-- Vertices outside `T0` with exactly `1` neighbor in `T0`. -/
def bad1 (T0 : Finset V) : Finset V :=
  (Finset.univ \ T0).filter (fun v => (T0.filter (G.Adj v)).card = 1)

/-- Drop any subset `K ⊆ bad1 G T0` such that every `u ∈ K` has a neighbor in
    `bad0 G T0 ∪ (bad1 G T0 \ K)`. -/
theorem gamma2_le_drop_bad1_subset
    (T0 K : Finset V)
    (hK_sub : K ⊆ bad1 G T0)
    (hK_hit : ∀ u ∈ K, ∃ v ∈ bad0 G T0 ∪ (bad1 G T0 \ K), G.Adj u v) :
    gamma2 G ≤ T0.card + (bad0 G T0).card + (bad1 G T0).card - K.card := by
  let B0 : Finset V := bad0 G T0
  let B1 : Finset V := bad1 G T0
  let R1 : Finset V := B1 \ K
  let D : Finset V := T0 ∪ (B0 ∪ R1)
  have hD : IsTwoDom G D := by
    intro u hu
    have huT0 : u ∉ T0 := fun h => hu (Finset.mem_union_left _ h)
    have huB0 : u ∉ B0 := fun h => hu (Finset.mem_union_right _ (Finset.mem_union_left _ h))
    have huR1 : u ∉ R1 := fun h => hu (Finset.mem_union_right _ (Finset.mem_union_right _ h))
    by_cases huK : u ∈ K
    · obtain ⟨v, hvB, huv⟩ := hK_hit u huK
      have hvD : v ∈ D.filter (G.Adj u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hvB, huv⟩
      have hvnot : v ∉ T0.filter (G.Adj u) := by
        intro hvT
        have hvT0 : v ∈ T0 := (Finset.mem_filter.mp hvT).1
        rcases Finset.mem_union.mp hvB with hv0 | hv1
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv0).1).2 hvT0
        · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1).1).1).2 hvT0
      have hsub : T0.filter (G.Adj u) ⊆ D.filter (G.Adj u) :=
        Finset.filter_subset_filter _ Finset.subset_union_left
      have hcard := Finset.card_le_card (Finset.insert_subset hvD hsub)
      rw [Finset.card_insert_of_notMem hvnot] at hcard
      have hu1 : (T0.filter (G.Adj u)).card = 1 := (Finset.mem_filter.mp (hK_sub huK)).2
      omega
    · have huB1 : u ∉ B1 := fun h => huR1 (Finset.mem_sdiff.mpr ⟨h, huK⟩)
      have hu_mem : u ∈ Finset.univ \ T0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huT0⟩
      have hne0 : (T0.filter (G.Adj u)).card ≠ 0 :=
        fun h0 => huB0 (Finset.mem_filter.mpr ⟨hu_mem, h0⟩)
      have hne1 : (T0.filter (G.Adj u)).card ≠ 1 :=
        fun h1 => huB1 (Finset.mem_filter.mpr ⟨hu_mem, h1⟩)
      calc 2 ≤ (T0.filter (G.Adj u)).card := by omega
        _ ≤ (D.filter (G.Adj u)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left)
  have hcard_R1 : R1.card + K.card = B1.card := Finset.card_sdiff_add_card_eq_card hK_sub
  have hcard_D : D.card ≤ T0.card + B0.card + R1.card := by
    calc D.card ≤ T0.card + (B0 ∪ R1).card := Finset.card_union_le T0 (B0 ∪ R1)
      _ ≤ T0.card + (B0.card + R1.card) := Nat.add_le_add_left (Finset.card_union_le B0 R1) _
      _ = T0.card + B0.card + R1.card := by omega
  have hle := gamma2_le_card G hD
  change R1.card + K.card = (bad1 G T0).card at hcard_R1
  change D.card ≤ T0.card + (bad0 G T0).card + R1.card at hcard_D
  omega

/-- Simultaneously drop ALL vertices in `bad1 G T0` that have at least one neighbor in `bad0 G T0`. -/
theorem gamma2_le_drop_bad1_of_adj_bad0 (T0 : Finset V) :
    gamma2 G ≤ T0.card + (bad0 G T0).card + (bad1 G T0).card -
      ((bad1 G T0).filter (fun u => ∃ v ∈ bad0 G T0, G.Adj u v)).card := by
  let K := (bad1 G T0).filter (fun u => ∃ v ∈ bad0 G T0, G.Adj u v)
  refine gamma2_le_drop_bad1_subset G T0 K (Finset.filter_subset _ _) ?_
  intro u hu
  obtain ⟨v, hv0, huv⟩ := (Finset.mem_filter.mp hu).2
  exact ⟨v, Finset.mem_union_left _ hv0, huv⟩

/-- Drop a single `u ∈ bad1 G T0` whenever `u` is adjacent to any `v ∈ bad0 G T0 ∪ bad1 G T0`. -/
theorem gamma2_le_drop_bad1_of_edge
    (T0 : Finset V) (u v : V)
    (hu : u ∈ bad1 G T0)
    (hv : v ∈ bad0 G T0 ∪ bad1 G T0)
    (huv : G.Adj u v) :
    gamma2 G ≤ T0.card + (bad0 G T0).card + (bad1 G T0).card - 1 := by
  have hne : v ≠ u := fun h => by subst h; exact G.loopless.irrefl v huv
  have h := gamma2_le_drop_bad1_subset G T0 {u}
    (Finset.singleton_subset_iff.mpr hu)
    (by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      refine ⟨v, ?_, huv⟩
      rcases Finset.mem_union.mp hv with hv0 | hv1
      · exact Finset.mem_union_left _ hv0
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv1, by simp [hne]⟩))
  simpa using h

end WrittenOnTheWall.QuartileTwoDomination.Bad1Alter
