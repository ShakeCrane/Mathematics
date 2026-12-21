module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege
open PEqualNP.ProofComplexity.Frege.Formula

theorem OG.disjunctionIntro : ∀ {V : Type} (A B : PEqualNP.ProofComplexity.Frege.Formula V),
  PEqualNP.ProofComplexity.Frege.FregeSizeLE
    (PEqualNP.ProofComplexity.Frege.Formula.imp A
      (PEqualNP.ProofComplexity.Frege.Formula.or A B))
    (2 * A.size + B.size + 2) ∧
  PEqualNP.ProofComplexity.Frege.FregeSizeLE
    (PEqualNP.ProofComplexity.Frege.Formula.imp B
      (PEqualNP.ProofComplexity.Frege.Formula.or A B))
    (A.size + 2 * B.size + 2) := by
  intro V A B
  constructor
  · refine ⟨[Formula.imp A (Formula.or A B)], ?_, ?_⟩
    · exact ⟨IsProof.ax IsProof.nil (fregeAxiom.orLeft A B), by simp⟩
    · simp [proofSize, Formula.size]
      omega
  · refine ⟨[Formula.imp B (Formula.or A B)], ?_, ?_⟩
    · exact ⟨IsProof.ax IsProof.nil (fregeAxiom.orRight A B), by simp⟩
    · simp [proofSize, Formula.size]
      omega

-- Compatibility with the original public name.
alias OG.S74abfc031325be4f1a31948fbd998275 := OG.disjunctionIntro
