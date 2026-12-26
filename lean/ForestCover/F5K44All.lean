-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

open Classical
open scoped Classical

namespace ForestCoverBipartiteF5K44All

def EvenIdx : Finset (Fin 8) := {0, 2, 4, 6}
def OddIdx : Finset (Fin 8) := {1, 3, 5, 7}

def Valid0 (S : Finset (Fin 8)) : Prop :=
  1 ≤ (S ∩ EvenIdx).card ∧ 1 ≤ (S ∩ OddIdx).card ∧ 4 ≤ S.card ∧
  ((S ∩ EvenIdx).card = 1 → (S ∩ OddIdx).card = 4) ∧
  ((S ∩ OddIdx).card = 1 → (S ∩ EvenIdx).card = 4)

private lemma card_eq_parts (S : Finset (Fin 8)) :
    S.card = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := by
  have hunion : S ∩ EvenIdx ∪ S ∩ OddIdx = S := by
    ext i; fin_cases i <;> simp [EvenIdx, OddIdx]
  have hdisj : Disjoint (S ∩ EvenIdx) (S ∩ OddIdx) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    have h1' := (Finset.mem_inter.mp h1).2
    have h2' := (Finset.mem_inter.mp h2).2
    fin_cases i <;> simp [EvenIdx, OddIdx] at h1' h2'
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private lemma card_part_le4 (S P : Finset (Fin 8)) (hP : P.card = 4) :
    (S ∩ P).card ≤ 4 :=
  (Finset.card_le_card Finset.inter_subset_right).trans hP.le

theorem k44_ext_valid0
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : Fin 8 → V} (hc_inj : Function.Injective c)
    (hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx, ¬ G.Adj (c i) (c j))
    (hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx, ¬ G.Adj (c i) (c j))
    (hno6_forest : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic)
    (h_hit_indep : ∀ (A : Finset V) (v : V),
      A.card = 4 → G.IsIndepSet (A : Set V) → v ∉ A → ∃ a ∈ A, G.Adj v a)
    (h_leaf_center : ∀ (A : Finset V) (v b : V),
      G.IsIndepSet (A : Set V) → ¬ G.Adj v b →
      (∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj v a1 → G.Adj v a2 → a1 = a2) →
      (G.induce ((insert v (insert b A) : Finset V) : Set V)).IsAcyclic)
    {v : V} (hv_out : ∀ i : Fin 8, v ≠ c i) :
    Valid0 (Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))) := by
  let nb : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))
  have hpart_ge1 : ∀ (P : Finset (Fin 8)), P.card = 4 →
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) → 1 ≤ (nb ∩ P).card := by
    intro P hPcard hPind
    have hAind : G.IsIndepSet ((P.image c : Finset V) : Set V) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hPind i hi j hj hadj
    have hv_not : v ∉ P.image c := fun h => by
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hv_out i hi.symm
    obtain ⟨a, ha_mem, hva⟩ :=
      h_hit_indep (P.image c) v (by rw [Finset.card_image_of_injective _ hc_inj, hPcard]) hAind hv_not
    rcases Finset.mem_image.mp ha_mem with ⟨i, hiP, rfl⟩
    exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩, hiP⟩⟩
  have hno_1_le3 : ∀ (P Q : Finset (Fin 8)),
      P.card = 4 → Q.card = 4 → Disjoint P Q →
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) →
      (nb ∩ P).card = 1 → (nb ∩ Q).card ≤ 3 → False := by
    intro P Q hPcard hQcard hdisj hPind hP1 hQ3
    have hQdiff_pos : 0 < (Q \ nb).card := by
      have hcard : (Q \ nb).card + (Q ∩ nb).card = Q.card :=
        Finset.card_sdiff_add_card_inter Q nb
      rw [Finset.inter_comm] at hcard; omega
    obtain ⟨b, hb_diff⟩ := Finset.card_pos.mp hQdiff_pos
    have hbQ : b ∈ Q := (Finset.mem_sdiff.mp hb_diff).1
    have hb_nadj : ¬ G.Adj v (c b) := fun h =>
      (Finset.mem_sdiff.mp hb_diff).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hAind : G.IsIndepSet ((P.image c : Finset V) : Set V) := by
      intro x hx y hy _ hadj
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      exact hPind i hi j hj hadj
    have hcb_not : c b ∉ P.image c := fun h => by
      rcases Finset.mem_image.mp h with ⟨i, hiP, heq⟩
      exact Finset.disjoint_left.mp hdisj hiP (hc_inj heq ▸ hbQ)
    have hv_not_ins : v ∉ insert (c b) (P.image c) := by
      simp only [Finset.mem_insert, not_or]
      refine ⟨hv_out b, fun h => ?_⟩
      rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact hv_out i hi.symm
    have hcard6 : (insert v (insert (c b) (P.image c)) : Finset V).card = 6 := by
      rw [Finset.card_insert_of_notMem hv_not_ins,
          Finset.card_insert_of_notMem hcb_not,
          Finset.card_image_of_injective _ hc_inj, hPcard]
    refine hno6_forest (insert v (insert (c b) (P.image c))) hcard6
      (h_leaf_center (P.image c) v (c b) hAind hb_nadj ?_)
    intro a1 ha1 a2 ha2 h1 h2
    rcases Finset.mem_image.mp ha1 with ⟨i1, hi1, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨i2, hi2, rfl⟩
    have hm1 : i1 ∈ nb ∩ P := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, hi1⟩
    have hm2 : i2 ∈ nb ∩ P := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, hi2⟩
    exact congrArg c (Finset.card_le_one.mp (by omega : (nb ∩ P).card ≤ 1) i1 hm1 i2 hm2)
  have hE1 : 1 ≤ (nb ∩ EvenIdx).card := hpart_ge1 EvenIdx (by decide) hc_even
  have hO1 : 1 ≤ (nb ∩ OddIdx).card := hpart_ge1 OddIdx (by decide) hc_odd
  have hE_le4 : (nb ∩ EvenIdx).card ≤ 4 := card_part_le4 nb EvenIdx (by decide)
  have hO_le4 : (nb ∩ OddIdx).card ≤ 4 := card_part_le4 nb OddIdx (by decide)
  have htot : 4 ≤ nb.card := by
    have hsum := card_eq_parts nb
    by_contra hlt
    by_cases hE_eq1 : (nb ∩ EvenIdx).card = 1
    · exact hno_1_le3 EvenIdx OddIdx (by decide) (by decide) (by decide) hc_even hE_eq1 (by omega)
    · have hO_eq1 : (nb ∩ OddIdx).card = 1 := by omega
      exact hno_1_le3 OddIdx EvenIdx (by decide) (by decide) (by decide) hc_odd hO_eq1 (by omega)
  refine ⟨hE1, hO1, htot, ?_, ?_⟩
  · intro h
    have := hno_1_le3 EvenIdx OddIdx (by decide) (by decide) (by decide) hc_even h
    change (nb ∩ OddIdx).card = 4
    by_contra hn; exact this (by omega)
  · intro h
    have := hno_1_le3 OddIdx EvenIdx (by decide) (by decide) (by decide) hc_odd h
    change (nb ∩ EvenIdx).card = 4
    by_contra hn; exact this (by omega)

end ForestCoverBipartiteF5K44All
