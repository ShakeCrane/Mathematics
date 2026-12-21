import PureKleeneFrege

#print axioms OG.weakening
#print axioms OG.disjunctionIntro
#print axioms OG.orIdempotence
#print axioms OG.bigOrTailIntro
#print axioms OG.bigOrMemIntro
#print axioms OG.bigAndConsIntro
#print axioms OG.orComm
#print axioms OG.excludedMiddle
#print axioms OG.liftProof
#print axioms OG.conjunctionStep
#print axioms OG.listConjunction
#print axioms OG.disjunctiveSyllogism
#print axioms OG.excludedMiddleWitness
#print axioms OG.soundness
#print axioms OG.sizeLowerBound

#print axioms OG.disjunctiveSyllogismBound
#print axioms OG.conjunctionStepBound
-- Check each original entry still resolves.
#check OG.Sc4e3790a5e918053144767fc0ef84976
#check OG.S74abfc031325be4f1a31948fbd998275
#check OG.S71a355363dc031f5f46674e4b33795fc
#check OG.Sce1d54401c3dee768dfe9900c8ee0379
#check OG.S130079bea596fe2610f15fbb54119e08
#check OG.S50838eaed1ea5231b419fa338401aeb4
#check OG.Sb574e96485621dc7005e8d0dab4ed997
#check OG.Slem_placeholder
#check OG.Sfd688731e2a1e14f8034b9351fde4bed
#check OG.Sd0f7762642723c5cae7208c805f54f6d
#check OG.S940b6d245a0b968274e863c968e49d11
#check OG.S5bbf4535694ee0a13627b483c1036d19

-- These statements spell out the manuscript contracts independently of the proofs.
open PEqualNP.ProofComplexity.Frege
variable {V : Type} (A B : Formula V) (xs : List (Formula V)) (s t : Nat)
local notation "F" => FregeSizeLE
example : F (A.imp (B.imp A)) (2*A.size+B.size+2) := OG.weakening A B
example : F (A.imp (A.or B)) (2*A.size+B.size+2) ∧
    F (B.imp (A.or B)) (A.size+2*B.size+2) := OG.disjunctionIntro A B
example : F (A.or A) s → F A (40*A.size+31+s) := OG.orIdempotence A s
example : F ((A.or B).imp (B.or A)) (50*(A.size+B.size+1)) := OG.orComm A B
example : F (A.or A.not) (1000*(A.size+1)) := OG.excludedMiddle A
example : ∃ p, IsFregeProof p (A.or A.not) ∧ proofSize p = 183*A.size+315 :=
  OG.excludedMiddleWitness A
example : F (A.or B) s → F A.not t → F B (60*A.size+96*B.size+210+s+t) :=
  OG.disjunctiveSyllogism A B s t
example : F A s → F B t → F (A.and B) (s+t+5*(A.size+B.size)+6) :=
  OG.conjunctionStep A B s t
example : F A s → F (bigAnd xs) t → F (bigAnd (A :: xs)) (4*A.size+5*(bigAnd xs).size+6+s+t) :=
  OG.bigAndConsIntro A xs s t
example (g : Formula V → Nat) : (∀ Y ∈ xs, F Y (g Y)) →
    F (bigAnd xs) ((xs.map g).sum+6*(bigAnd xs).size*(bigAnd xs).size) := OG.listConjunction g xs
example : F (bigOr xs) s → F (bigOr (A :: xs)) (2*A.size+3*(bigOr xs).size+3+s) :=
  OG.bigOrTailIntro A xs s
example : A ∈ xs → F A s → F (bigOr xs) (3*xs.length*(bigOr xs).size+s) := OG.bigOrMemIntro xs A s
example : IsProof xs → ∃ q, IsProof q ∧ ∀ Y ∈ xs, A.imp Y ∈ q := OG.liftProof A xs
example : IsProof xs → ∀ Y ∈ xs, Y.Tautology := OG.soundness
example : F A s → A.size ≤ s := OG.sizeLowerBound
example : F (A.or B) s → F A.not t → F B (55*A.size+91*B.size+202+s+t) :=
  OG.disjunctiveSyllogismBound A B s t
example : F A s → F B t → F (A.and B) (s+t+4*A.size+5*B.size+6) :=
  OG.conjunctionStepBound A B s t

-- The three optimality claims include the converse, not just the upper bounds.
example : F (A.imp (B.imp A)) s ↔ 2*A.size+B.size+2 ≤ s := by
  constructor
  · intro h
    have h' := OG.sizeLowerBound h
    simp only [Formula.size] at h'
    omega
  · intro h
    obtain ⟨p, hp, hsize⟩ := OG.weakening A B
    exact ⟨p, hp, hsize.trans h⟩
example : F (A.imp (A.or B)) s ↔ 2*A.size+B.size+2 ≤ s := by
  constructor
  · intro h
    have h' := OG.sizeLowerBound h
    simp only [Formula.size] at h'
    omega
  · intro h
    obtain ⟨p, hp, hsize⟩ := (OG.disjunctionIntro A B).1
    exact ⟨p, hp, hsize.trans h⟩
example : F (B.imp (A.or B)) s ↔ A.size+2*B.size+2 ≤ s := by
  constructor
  · intro h
    have h' := OG.sizeLowerBound h
    simp only [Formula.size] at h'
    omega
  · intro h
    obtain ⟨p, hp, hsize⟩ := (OG.disjunctionIntro A B).2
    exact ⟨p, hp, hsize.trans h⟩
