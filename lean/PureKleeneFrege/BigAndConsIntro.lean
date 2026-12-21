module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula

theorem OG.bigAndConsIntro : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (A : Formula V) (rest : List (Formula V)) (s t : Nat), FregeSizeLE A s → FregeSizeLE (bigAnd rest) t → FregeSizeLE (bigAnd (A :: rest)) (4 * A.size + 5 * (bigAnd rest).size + 6 + s + t) := by
  intro V A rest s t hA hB
  have hsz_append : ∀ (l₁ l₂ : List (Formula V)), proofSize (l₁ ++ l₂) = proofSize l₁ + proofSize l₂ := by
    intro l₁ l₂
    induction l₁ with
    | nil => simp [proofSize]
    | cons x xs ih =>
      have h1 : proofSize (x :: xs) = Formula.size x + proofSize xs := rfl
      have h2 : proofSize ((x :: xs) ++ l₂) = Formula.size x + proofSize (xs ++ l₂) := rfl
      rw [h2, ih, h1]
      omega
  have append_proof : ∀ {L M : List (Formula V)} (h : IsProof L), IsProof M → IsProof (L ++ M) := by
    intro L M h
    induction h with
    | nil =>
      intro hM
      simpa using hM
    | ax hπ hax ih =>
      intro hM
      exact IsProof.ax (ih hM) hax
    | mp hπ hm1 hm2 ih =>
      intro hM
      rename_i πc Ac Bc
      exact IsProof.mp (π := πc ++ M) (A := Ac) (B := Bc) (ih hM) (by simp [hm1]) (by simp [hm2])
  cases rest with
  | nil =>
    rcases hA with ⟨πA, hpA, hszA⟩
    rcases hB with ⟨πB, hpB, hszB⟩
    refine ⟨πA, hpA, ?_⟩
    simp [bigAnd, Formula.size] at hszA ⊢
    omega
  | cons B rest' =>
    rcases hA with ⟨πA, hpA, hszA⟩
    rcases hB with ⟨πB, hpB, hszB⟩
    let C : Formula V := bigAnd (B :: rest')
    change FregeSizeLE (and A C) (4 * A.size + 5 * C.size + 6 + s + t)
    have hBC : C ∈ πB := hpB.2
    have hAin : A ∈ imp A (imp C (and A C)) :: (πA ++ πB) := by
      simp [hpA.2]
    refine ⟨and A C :: imp C (and A C) :: imp A (imp C (and A C)) :: (πA ++ πB), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have hbase : IsProof (πA ++ πB) := append_proof hpA.1 hpB.1
        have hstep1 : IsProof (imp C (and A C) :: imp A (imp C (and A C)) :: (πA ++ πB)) :=
          IsProof.mp (IsProof.ax hbase (fregeAxiom.andIntro A C)) hAin (by simp)
        have hBin : C ∈ imp C (and A C) :: imp A (imp C (and A C)) :: (πA ++ πB) := by
          simp [hBC]
        exact IsProof.mp hstep1 hBin (by simp)
      · simp
    · have heq : proofSize (and A C :: imp C (and A C) :: imp A (imp C (and A C)) :: (πA ++ πB))
            = Formula.size (and A C) + (Formula.size (imp C (and A C)) + (Formula.size (imp A (imp C (and A C))) + proofSize (πA ++ πB))) := rfl
      rw [heq, hsz_append]
      simp only [Formula.size]
      omega

-- Compatibility with the original public name.
alias OG.S50838eaed1ea5231b419fa338401aeb4 := OG.bigAndConsIntro
