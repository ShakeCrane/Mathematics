module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in
theorem OG.orComm : ∀ {V : Type} (A B : Formula V), FregeSizeLE (imp (or A B) (or B A)) (50 * (A.size + B.size + 1)) := by
  intro V A B
  let e : Formula V := or B A
  let P : Formula V := imp A e
  let Q : Formula V := imp B e
  let G : Formula V := imp (or A B) e
  let H : Formula V := imp Q G
  let O : Formula V := imp P H
  have hP : IsProof [P] := IsProof.ax IsProof.nil (fregeAxiom.orRight B A)
  have hQ : IsProof [Q, P] := IsProof.ax hP (fregeAxiom.orLeft B A)
  have hO : IsProof [O, Q, P] := IsProof.ax hQ (fregeAxiom.orElim A B e)
  have hH : IsProof [H, O, Q, P] := IsProof.mp (A := P) (B := H) hO (by simp) (by simp [O])
  have hG : IsProof [G, H, O, Q, P] := IsProof.mp (A := Q) (B := G) hH (by simp) (by simp [H])
  refine ⟨[G, H, O, Q, P], ⟨hG, by simp [G, e]⟩, ?_⟩
  simp [proofSize, Formula.size, G, H, O, P, Q, e]
  omega

-- Compatibility with the original public name.
alias OG.Sb574e96485621dc7005e8d0dab4ed997 := OG.orComm
