module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula

theorem OG.bigOrTailIntro : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (A : Formula V) (rest : List (Formula V)) (s : Nat), FregeSizeLE (bigOr rest) s → FregeSizeLE (bigOr (A :: rest)) (2 * A.size + 3 * (bigOr rest).size + 3 + s) := by
  intro V A rest s h
  cases rest with
  | nil =>
      rcases h with ⟨π, ⟨hproof, hmem⟩, hsz⟩
      have hax : fregeAxiom (imp (bot : Formula V) A) := fregeAxiom.botE A
      have h1 : IsProof (imp (bot : Formula V) A :: π) := IsProof.ax hproof hax
      have hmem' : (bot : Formula V) ∈ imp (bot : Formula V) A :: π := List.mem_cons_of_mem _ hmem
      have hImp : imp (bot : Formula V) A ∈ imp (bot : Formula V) A :: π := List.mem_cons_self
      have h2 : IsProof (A :: imp (bot : Formula V) A :: π) := IsProof.mp h1 hmem' hImp
      refine ⟨A :: imp (bot : Formula V) A :: π, ⟨h2, List.mem_cons_self⟩, ?_⟩
      simp [proofSize, Formula.size, bigOr] at hsz ⊢
      omega
  | cons B rest' =>
      rcases h with ⟨π, ⟨hproof, hmem⟩, hsz⟩
      have hax : fregeAxiom (imp (bigOr (B :: rest')) (or A (bigOr (B :: rest')))) := fregeAxiom.orRight A (bigOr (B :: rest'))
      have h1 : IsProof (imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) :: π) := IsProof.ax hproof hax
      have hmem' : bigOr (B :: rest') ∈ imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) :: π := List.mem_cons_of_mem _ hmem
      have hImp : imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) ∈ imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) :: π := List.mem_cons_self
      have h2 : IsProof (or A (bigOr (B :: rest')) :: imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) :: π) := IsProof.mp h1 hmem' hImp
      refine ⟨or A (bigOr (B :: rest')) :: imp (bigOr (B :: rest')) (or A (bigOr (B :: rest'))) :: π, ⟨h2, List.mem_cons_self⟩, ?_⟩
      simp [proofSize, Formula.size] at hsz ⊢
      omega

-- Compatibility with the original public name.
alias OG.Sce1d54401c3dee768dfe9900c8ee0379 := OG.bigOrTailIntro
