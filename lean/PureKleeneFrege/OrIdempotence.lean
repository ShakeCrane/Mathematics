module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula

theorem OG.orIdempotence : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (A : Formula V) (s : Nat), FregeSizeLE (or A A) s → FregeSizeLE A (40 * A.size + 31 + s) := by
  intro V A s h
  rcases h with ⟨π, ⟨hp, hmem⟩, hsz⟩
  let ax_s : Formula V := imp (imp A (imp A A)) (imp (imp A (imp (imp A A) A)) (imp A A))
  let ax_k1 : Formula V := imp A (imp A A)
  let ax_k2 : Formula V := imp A (imp (imp A A) A)
  let r1 : Formula V := imp (imp A (imp (imp A A) A)) (imp A A)
  let r2 : Formula V := imp A A
  let ax_e : Formula V := imp (imp A A) (imp (imp A A) (imp (or A A) A))
  let r3 : Formula V := imp (imp A A) (imp (or A A) A)
  let r4 : Formula V := imp (or A A) A
  have h1 : IsProof (ax_s :: π) := IsProof.ax hp (fregeAxiom.s A (imp A A) A)
  have h2 : IsProof (ax_k1 :: ax_s :: π) := IsProof.ax h1 (fregeAxiom.k A A)
  have h3 : IsProof (ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.ax h2 (fregeAxiom.k A (imp A A))
  have h4 : IsProof (r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.mp (A := ax_k1) (B := r1) h3 (by simp) (by change ax_s ∈ ax_k2 :: ax_k1 :: ax_s :: π; simp)
  have h5 : IsProof (r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.mp (A := ax_k2) (B := r2) h4 (by simp) (by change r1 ∈ r1 :: ax_k2 :: ax_k1 :: ax_s :: π; simp)
  have h6 : IsProof (ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.ax h5 (fregeAxiom.orElim A A A)
  have h7 : IsProof (r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.mp (A := r2) (B := r3) h6 (by simp) (by change ax_e ∈ ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π; simp)
  have h8 : IsProof (r4 :: r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.mp (A := r2) (B := r4) h7 (by simp) (by change r3 ∈ r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π; simp)
  have h9 : IsProof (A :: r4 :: r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π) := IsProof.mp (A := or A A) (B := A) h8 (by simp [hmem]) (by change r4 ∈ r4 :: r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π; simp)
  refine ⟨A :: r4 :: r3 :: ax_e :: r2 :: r1 :: ax_k2 :: ax_k1 :: ax_s :: π, ⟨h9, by simp⟩, ?_⟩
  change proofSize (A :: imp (or A A) A :: imp (imp A A) (imp (or A A) A) :: imp (imp A A) (imp (imp A A) (imp (or A A) A)) :: imp A A :: imp (imp A (imp (imp A A) A)) (imp A A) :: imp A (imp (imp A A) A) :: imp A (imp A A) :: imp (imp A (imp A A)) (imp (imp A (imp (imp A A) A)) (imp A A)) :: π) ≤ 40 * A.size + 31 + s
  simp [proofSize, Formula.size] at hsz ⊢
  omega

-- Compatibility with the original public name.
alias OG.S71a355363dc031f5f46674e4b33795fc := OG.orIdempotence
