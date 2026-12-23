module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Reciprocal

@[expose] public section

open Finset BigOperators WrittenOnTheWall.QuartileTwoDomination.Core

namespace WrittenOnTheWall.QuartileTwoDomination.ForcedVertex

section Q16A1AndLeafRepair

open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem q16_a1_mult_le_nine (hn : 2 < Fintype.card V) (h4 : 4 ∣ Fintype.card V)
    (ha : lowDegCount G = 1) (hq : quartileDeg G = 16)
    (hfail : ¬ (gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G))) :
    maxDegMult G ≤ 9 := by
  have hp5 := Reciprocal.universal_p1k_gamma2_bound G 5 (by norm_num)
  have hub := card_le_four_mul_lowDeg_add_mult G hn h4 (by omega)
  rw [ha] at hp5 hub hfail
  rw [hq] at hub hfail
  nlinarith

/-- Leaf-forced Bernoulli repair: force `u ∈ S`, then repair all vertices with `< 2` neighbors in `insert u S`. -/
def bernRepairLeaf (u : V) (S : Finset V) : Finset V :=
  insert u (S ∪ (univ : Finset V).filter (fun v => (G.neighborFinset v ∩ insert u S).card < 2))

/-- `bernRepairLeaf G u S` is ALWAYS a 2-dominating set of `G`. -/
theorem bernRepairLeaf_isTwoDom (u : V) (S : Finset V) : IsTwoDom G (bernRepairLeaf G u S) := by
  intro v hv
  have hsub : insert u S ⊆ bernRepairLeaf G u S := by
    intro x hx
    simp only [bernRepairLeaf, mem_insert, mem_union] at hx ⊢
    rcases hx with rfl | hS
    · left; rfl
    · right; left; exact hS
  have hge2 : 2 ≤ (G.neighborFinset v ∩ insert u S).card := by
    by_contra hlt
    push Not at hlt
    apply hv
    simp only [bernRepairLeaf, mem_insert, mem_union, mem_filter, mem_univ, true_and]
    right; right; exact hlt
  exact le_trans hge2 (card_le_card (fun x hx => by
    rw [mem_filter]
    exact ⟨hsub (mem_inter.mp hx).2, (G.mem_neighborFinset v x).mp (mem_inter.mp hx).1⟩))

/-- Exact weighted sum over `S ⊆ univ` avoiding a subset `A`: `∑_{S ⊆ univ \ A} w1k k univ S = (k-1)^|A| * k^(|V|-|A|)`. -/
private lemma sum_w1k_disjoint (k : ℕ) (hk : 1 ≤ k) (A : Finset V) :
    ∑ S ∈ (univ : Finset V).powerset.filter (fun S => Disjoint S A), Reciprocal.w1k k univ S =
      (k - 1) ^ A.card * k ^ (Fintype.card V - A.card) := by
  have hfe : (univ : Finset V).powerset.filter (fun S => Disjoint S A) =
      ((univ : Finset V) \ A).powerset := by
    ext S
    simp only [mem_filter, mem_powerset, subset_univ, true_and]
    exact ⟨fun hd x hx => mem_sdiff.mpr ⟨mem_univ x, Finset.disjoint_left.mp hd hx⟩,
      fun hsub => Finset.disjoint_left.mpr (fun x hx hA => (mem_sdiff.mp (hsub hx)).2 hA)⟩
  rw [hfe]
  have hcard_sdiff : ((univ : Finset V) \ A).card = Fintype.card V - A.card := by
    rw [card_sdiff_of_subset (subset_univ A), card_univ]
  have hA_le : A.card ≤ Fintype.card V := card_le_univ A
  have hrew : ∀ S ∈ ((univ : Finset V) \ A).powerset,
      Reciprocal.w1k k univ S = (k - 1) ^ A.card * Reciprocal.w1k k (univ \ A) S := by
    intro S hS
    have hle : S.card ≤ ((univ : Finset V) \ A).card := card_le_card (mem_powerset.mp hS)
    simp only [Reciprocal.w1k, card_univ]
    rw [hcard_sdiff] at hle ⊢
    have hsub : Fintype.card V - S.card = A.card + (Fintype.card V - A.card - S.card) := by omega
    rw [hsub, pow_add]
  rw [sum_congr rfl hrew, ← mul_sum, Reciprocal.sum_w1k_powerset k hk (univ \ A), hcard_sdiff]

/-- Exact weighted sum over `S ⊆ univ` with `w ∈ S`: `∑_{S : w ∈ S} w1k k univ S = k^(|V| - 1)`. -/
private lemma sum_w1k_mem (k : ℕ) (hk : 1 ≤ k) (w : V) :
    ∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ S), Reciprocal.w1k k univ S =
      k ^ (Fintype.card V - 1) := by
  have hcard_erase : ((univ : Finset V).erase w).card = Fintype.card V - 1 := by
    rw [card_erase_of_mem (mem_univ w), card_univ]
  have hbij :
      ∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ S), Reciprocal.w1k k univ S =
        ∑ T ∈ ((univ : Finset V).erase w).powerset, Reciprocal.w1k k ((univ : Finset V).erase w) T := by
    apply Finset.sum_nbij (fun S => S.erase w)
    · intro S hS
      rw [mem_powerset]
      intro x hx
      exact mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : w ∈ S₁ := (mem_filter.mp hS₁).2
      have h2 : w ∈ S₂ := (mem_filter.mp hS₂).2
      dsimp only at heq
      rw [← insert_erase h1, ← insert_erase h2, heq]
    · intro T hT
      have hwT : w ∉ T := fun h => (mem_erase.mp (mem_powerset.mp hT h)).1 rfl
      refine ⟨insert w T, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), mem_insert_self w T⟩, ?_⟩
      exact erase_insert hwT
    · intro S hS
      have hwS : w ∈ S := (mem_filter.mp hS).2
      have hle : (S.erase w).card ≤ ((univ : Finset V).erase w).card :=
        card_le_card (erase_subset_erase w (subset_univ S))
      simp only [Reciprocal.w1k, card_univ, card_erase_of_mem hwS, hcard_erase]
      have hpos : 1 ≤ S.card := card_pos.mpr ⟨w, hwS⟩
      have hsub : Fintype.card V - S.card = Fintype.card V - 1 - (S.card - 1) := by omega
      rw [hsub]
  rw [hbij, Reciprocal.sum_w1k_powerset k hk ((univ : Finset V).erase w), hcard_erase]

theorem vertex_weight1k_leaf_neighbor_div_eq (k : ℕ) (hk : 2 ≤ k) {u w : V} (hadj : G.Adj u w) :
    ((∑ S ∈ (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairLeaf G u S),
        Reciprocal.w1k k univ S : ℕ) : ℚ) / (k : ℚ) ^ Fintype.card V =
      1 / (k : ℚ) + (((k : ℚ) - 1) / (k : ℚ)) ^ G.degree w := by
  have hk1 : 1 ≤ k := by omega
  have hne : u ≠ w := G.ne_of_adj hadj
  let A : Finset V := insert w ((G.neighborFinset w).erase u)
  have huN : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr hadj.symm
  have hw_not_er : w ∉ (G.neighborFinset w).erase u := fun h =>
    G.loopless.irrefl w ((G.mem_neighborFinset w w).mp (mem_erase.mp h).2)
  have hA_card : A.card = G.degree w := by
    simp only [A, card_insert_of_notMem hw_not_er, card_erase_of_mem huN, SimpleGraph.card_neighborFinset_eq_degree]
    have hd1 : 1 ≤ G.degree w := card_pos.mpr ⟨u, huN⟩
    omega
  have hfilt : (univ : Finset V).powerset.filter (fun S => w ∈ bernRepairLeaf G u S) =
      (univ : Finset V).powerset.filter (fun S => w ∈ S) ∪
        (univ : Finset V).powerset.filter (fun S => Disjoint S A) := by
    ext S
    simp only [mem_union, mem_filter, mem_powerset, subset_univ, true_and, bernRepairLeaf,
      mem_insert, mem_univ, hne.symm, false_or]
    constructor
    · rintro (hS | hlt)
      · left; exact hS
      · by_cases hwS : w ∈ S
        · left; exact hwS
        · right
          rw [Finset.disjoint_left]
          intro x hxS hxA
          simp only [A, mem_insert, mem_erase] at hxA
          rcases hxA with rfl | ⟨hxne, hxN⟩
          · exact hwS hxS
          · have hpair : ({u, x} : Finset V) ⊆ G.neighborFinset w ∩ insert u S := by
              intro y hy
              simp only [mem_insert, mem_singleton] at hy
              rcases hy with hy | hy
              · rw [hy]; exact mem_inter.mpr ⟨huN, mem_insert_self u S⟩
              · rw [hy]; exact mem_inter.mpr ⟨hxN, mem_insert_of_mem hxS⟩
            have h2 := card_le_card hpair
            rw [card_pair hxne.symm] at h2
            omega
    · rintro (hS | hdisj)
      · left; exact hS
      · right
        have hsub : G.neighborFinset w ∩ insert u S ⊆ {u} := by
          intro x hx
          have hxN := (mem_inter.mp hx).1
          have hxI := (mem_inter.mp hx).2
          rcases mem_insert.mp hxI with hxu | hxS
          · exact mem_singleton.mpr hxu
          · by_contra hxu
            have hxne : x ≠ u := fun h => hxu (mem_singleton.mpr h)
            have hxA : x ∈ A := mem_insert_of_mem (mem_erase.mpr ⟨hxne, hxN⟩)
            exact Finset.disjoint_left.mp hdisj hxS hxA
        have hle := card_le_card hsub
        rw [card_singleton] at hle
        omega
  have hdisj_sets : Disjoint
      ((univ : Finset V).powerset.filter (fun S => w ∈ S))
      ((univ : Finset V).powerset.filter (fun S => Disjoint S A)) := by
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact Finset.disjoint_left.mp (mem_filter.mp h2).2 (mem_filter.mp h1).2 (mem_insert_self w _)
  rw [hfilt, sum_union hdisj_sets, sum_w1k_mem k hk1 w, sum_w1k_disjoint k hk1 A, hA_card]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkm1 : ((k - 1 : ℕ) : ℚ) = (k : ℚ) - 1 := Nat.cast_sub hk1
  have hd_le : G.degree w ≤ Fintype.card V := by
    rw [← hA_card]; exact card_le_univ A
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  push_cast
  rw [hkm1, add_div]
  congr 1
  · have : Fintype.card V = 1 + (Fintype.card V - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
    have hsub1 : 1 + (Fintype.card V - 1) - 1 = Fintype.card V - 1 := by omega
    rw [hsub1]
    field_simp [hk0]
  · have : Fintype.card V = G.degree w + (Fintype.card V - G.degree w) := by omega
    conv_lhs => rw [this, pow_add]
    have hsub2 : G.degree w + (Fintype.card V - G.degree w) - G.degree w = Fintype.card V - G.degree w := by omega
    rw [hsub2, div_pow]
    field_simp [hk0]

end Q16A1AndLeafRepair

end WrittenOnTheWall.QuartileTwoDomination.ForcedVertex
