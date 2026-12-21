module
public import Mathlib
public import PureKleeneFrege.Core

public section
open PEqualNP.ProofComplexity.Frege

variable {V : Type} {A : Formula V} {p : List (Formula V)}

private theorem scheme_valid (h : fregeAxiom A) (v : V → Bool) : A.eval v = true := by
  cases h <;> simp only [Formula.eval] <;> grind

/-- Every proof line is valid, including lines other than the head. -/
theorem OG.soundness (h : IsProof p) : ∀ A ∈ p, Formula.Tautology A := by
  induction h with
  | nil => simp
  | ax _ ha ih =>
    intro B hb v
    rcases List.mem_cons.mp hb with rfl | hm
    · exact scheme_valid ha v
    · exact ih B hm v
  | mp _ hx hi ih =>
    intro B hb v
    rcases List.mem_cons.mp hb with rfl | hm
    · simpa [Formula.eval, ih _ hx v] using ih _ hi v
    · exact ih B hm v

/-- A one-line axiom proof attains this lower bound. -/
theorem OG.sizeLowerBound {s : Nat} (h : FregeSizeLE A s) : A.size ≤ s := by
  obtain ⟨q, ⟨hp, hm⟩, hs⟩ := h
  apply Nat.le_trans _ hs
  clear hp hs
  induction q with
  | nil => simp at hm
  | cons B q ih =>
    have step : proofSize (B :: q) = B.size + proofSize q := rfl
    rw [step]
    rcases List.mem_cons.mp hm with rfl | hq
    · omega
    · exact Nat.le_trans (ih hq) (Nat.le_add_left ..)

example : IsProof ([] : List (Formula Empty)) := .nil
example (A : Formula V) : A ∉ ([] : List (Formula V)) := by simp
example (A : Formula V) : bigAnd [A] = A ∧ bigOr [A] = A ∧
    bigAnd [] = (Formula.top : Formula V) ∧ bigOr [] = (Formula.bot : Formula V) := by
  simp [bigAnd, bigOr]
example (A : Formula V) : proofSize [A, A] = A.size + A.size := by simp [proofSize]
