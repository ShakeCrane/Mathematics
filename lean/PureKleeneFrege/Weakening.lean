module
public import Mathlib
public import PureKleeneFrege.Core

public section

theorem OG.weakening : ∀ {V : Type} (A B : PEqualNP.ProofComplexity.Frege.Formula V),
  PEqualNP.ProofComplexity.Frege.FregeSizeLE
    (PEqualNP.ProofComplexity.Frege.Formula.imp A
      (PEqualNP.ProofComplexity.Frege.Formula.imp B A))
    (2 * A.size + B.size + 2) := by
  intro V A B
  unfold PEqualNP.ProofComplexity.Frege.FregeSizeLE PEqualNP.ProofComplexity.Frege.IsFregeProof
  refine ⟨[PEqualNP.ProofComplexity.Frege.Formula.imp A (PEqualNP.ProofComplexity.Frege.Formula.imp B A)], ?_, ?_⟩
  · constructor
    · exact PEqualNP.ProofComplexity.Frege.IsProof.ax PEqualNP.ProofComplexity.Frege.IsProof.nil (PEqualNP.ProofComplexity.Frege.fregeAxiom.k A B)
    · simp
  · simp [PEqualNP.ProofComplexity.Frege.proofSize, PEqualNP.ProofComplexity.Frege.Formula.size]
    omega

-- Compatibility with the original public name.
alias OG.Sc4e3790a5e918053144767fc0ef84976 := OG.weakening
