module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege
open Formula

private lemma mem_append_left3 {α : Type} {a : α} {l1 l2 : List α} (h : a ∈ l1) : a ∈ l1 ++ l2 := by
  induction l1 with
  | nil => cases h
  | cons x xs ih =>
      rw [List.mem_cons] at h
      rcases h with hx | hxs
      · change a ∈ x :: (xs ++ l2)
        rw [List.mem_cons]
        exact Or.inl hx
      · change a ∈ x :: (xs ++ l2)
        rw [List.mem_cons]
        exact Or.inr (ih hxs)

private lemma mem_append_right3 {α : Type} {a : α} {l1 l2 : List α} (h : a ∈ l2) : a ∈ l1 ++ l2 := by
  induction l1 with
  | nil => exact h
  | cons x xs ih =>
      change a ∈ x :: (xs ++ l2)
      rw [List.mem_cons]
      exact Or.inr ih

private lemma proof_append3 {V : Type} {π2 π1 : List (Formula V)} (h2 : IsProof π2) (h1 : IsProof π1) :
    IsProof (π2 ++ π1) := by
  induction h2 with
  | nil => simpa using h1
  | ax hπ hAx ih => exact IsProof.ax ih hAx
  | mp hπ hA hImp ih =>
      exact IsProof.mp ih (mem_append_left3 hA) (mem_append_left3 hImp)

private lemma weaken_aux {V : Type} (A : Formula V) {π : List (Formula V)} (h : IsProof π) :
    ∃ L : List (Formula V), IsProof L ∧ ∀ Y ∈ π, Formula.imp A Y ∈ L := by
  induction h with
  | nil => exact ⟨[], IsProof.nil, by simp⟩
  | ax hπ hAx ih =>
      rename_i B
      obtain ⟨L, hL, hcov⟩ := ih
      have hB : IsProof [B] := IsProof.ax IsProof.nil hAx
      have hK : fregeAxiom (Formula.imp B (Formula.imp A B)) := fregeAxiom.k B A
      have hKp : IsProof (Formula.imp B (Formula.imp A B) :: [B]) := IsProof.ax hB hK
      have hBmem : B ∈ Formula.imp B (Formula.imp A B) :: [B] := by simp
      have hKmem : Formula.imp B (Formula.imp A B) ∈ Formula.imp B (Formula.imp A B) :: [B] := by simp
      have hABp : IsProof (Formula.imp A B :: Formula.imp B (Formula.imp A B) :: [B]) := IsProof.mp hKp hBmem hKmem
      refine ⟨(Formula.imp A B :: Formula.imp B (Formula.imp A B) :: [B]) ++ L, proof_append3 hABp hL, ?_⟩
      intro Y hY
      rcases List.mem_cons.mp hY with hYB | hYπ
      · rw [hYB]
        exact mem_append_left3 (by simp)
      · exact mem_append_right3 (hcov Y hYπ)
  | mp hπ hA hImp ih =>
      rename_i X Y
      obtain ⟨L, hL, hcov⟩ := ih
      have hAX : Formula.imp A X ∈ L := hcov X hA
      have hAY : Formula.imp A (Formula.imp X Y) ∈ L := hcov (Formula.imp X Y) hImp
      let Sline : Formula V := Formula.imp (Formula.imp A X) (Formula.imp (Formula.imp A (Formula.imp X Y)) (Formula.imp A Y))
      let W1 : Formula V := Formula.imp (Formula.imp A (Formula.imp X Y)) (Formula.imp A Y)
      have hSax : fregeAxiom Sline := fregeAxiom.s A X Y
      have hSp : IsProof (Sline :: L) := IsProof.ax hL hSax
      have hAXmem : Formula.imp A X ∈ Sline :: L := by simp [hAX]
      have hSlineMem : Sline ∈ Sline :: L := by simp
      have hW1p : IsProof (W1 :: Sline :: L) := IsProof.mp hSp hAXmem hSlineMem
      have hAYmem : Formula.imp A (Formula.imp X Y) ∈ W1 :: Sline :: L := by simp [hAY]
      have hW1mem : W1 ∈ W1 :: Sline :: L := by simp
      have hABp : IsProof (Formula.imp A Y :: W1 :: Sline :: L) := IsProof.mp hW1p hAYmem hW1mem
      refine ⟨Formula.imp A Y :: W1 :: Sline :: L, hABp, ?_⟩
      intro Z hZ
      rcases List.mem_cons.mp hZ with hZY | hZπ
      · rw [hZY]; simp
      · simp [hcov Z hZπ]

theorem OG.liftProof : open PEqualNP.ProofComplexity.Frege in ∀ {V : Type} (A : Formula V) (π : List (Formula V)), IsProof π → ∃ L : List (Formula V), IsProof L ∧ ∀ Y ∈ π, Formula.imp A Y ∈ L := by
  intro V A π h
  exact weaken_aux A h

-- Compatibility with the original public name.
alias OG.Sfd688731e2a1e14f8034b9351fde4bed := OG.liftProof
