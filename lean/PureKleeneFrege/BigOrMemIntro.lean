module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula

theorem OG.bigOrMemIntro : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (xs : List (Formula V)) (A : Formula V) (s : Nat), A ∈ xs → FregeSizeLE A s → FregeSizeLE (bigOr xs) (3 * xs.length * (bigOr xs).size + s) := by
  intro V xs
  induction xs with
  | nil =>
    intro A s hmem hle
    cases hmem
  | cons B rest ih =>
    intro A s hmem hle
    cases rest with
    | nil =>
      have hAB : A = B := by simpa using hmem
      rw [hAB] at hle
      rcases hle with ⟨π, hp, hsz⟩
      refine ⟨π, hp, ?_⟩
      simp [bigOr]
      omega
    | cons C rest' =>
      rw [List.mem_cons] at hmem
      rcases hmem with hAB | hmem'
      · rw [hAB] at hle
        rcases hle with ⟨π, hp, hsz⟩
        refine ⟨or B (bigOr (C :: rest')) :: imp B (or B (bigOr (C :: rest'))) :: π, ?_, ?_⟩
        · refine ⟨?_, List.mem_cons_self⟩
          refine IsProof.mp (A := B) (B := or B (bigOr (C :: rest'))) ?_ ?_ ?_
          · exact IsProof.ax hp.1 (fregeAxiom.orLeft B (bigOr (C :: rest')))
          · exact List.Mem.tail _ hp.2
          · exact List.mem_cons_self
        · simp [proofSize, Formula.size, bigOr] at hsz ⊢
          nlinarith [hsz]
      · have hle' := ih A s hmem' hle
        rcases hle' with ⟨π, hp, hsz⟩
        refine ⟨or B (bigOr (C :: rest')) :: imp (bigOr (C :: rest')) (or B (bigOr (C :: rest'))) :: π, ?_, ?_⟩
        · refine ⟨?_, List.mem_cons_self⟩
          refine IsProof.mp (A := bigOr (C :: rest')) (B := or B (bigOr (C :: rest'))) ?_ ?_ ?_
          · exact IsProof.ax hp.1 (fregeAxiom.orRight B (bigOr (C :: rest')))
          · exact List.Mem.tail _ hp.2
          · exact List.mem_cons_self
        · simp [proofSize, Formula.size, bigOr] at hsz ⊢
          nlinarith [hsz]

-- Compatibility with the original public name.
alias OG.S130079bea596fe2610f15fbb54119e08 := OG.bigOrMemIntro
