module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege
open Formula

private lemma mem_append_left2 {α : Type} {a : α} {l1 l2 : List α} (h : a ∈ l1) : a ∈ l1 ++ l2 := by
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

private lemma mem_append_right2 {α : Type} {a : α} {l1 l2 : List α} (h : a ∈ l2) : a ∈ l1 ++ l2 := by
  induction l1 with
  | nil => exact h
  | cons x xs ih =>
      change a ∈ x :: (xs ++ l2)
      rw [List.mem_cons]
      exact Or.inr ih

private lemma proof_append2 {V : Type} {π2 π1 : List (Formula V)} (h2 : IsProof π2) (h1 : IsProof π1) :
    IsProof (π2 ++ π1) := by
  induction h2 with
  | nil => simpa using h1
  | ax hπ hAx ih => exact IsProof.ax ih hAx
  | mp hπ hA hImp ih =>
      exact IsProof.mp ih (mem_append_left2 hA) (mem_append_left2 hImp)

private lemma proofSize_append2 {V : Type} (l1 l2 : List (Formula V)) :
    proofSize (l1 ++ l2) = proofSize l1 + proofSize l2 := by
  induction l1 with
  | nil => simp [proofSize]
  | cons A rest ih =>
      have h1 : proofSize (A :: (rest ++ l2)) = Formula.size A + proofSize (rest ++ l2) := by simp [proofSize]
      have h2 : proofSize (A :: rest) = Formula.size A + proofSize rest := by simp [proofSize]
      rw [List.cons_append, h1, h2, ih]
      omega

private lemma conj_size_le : ∀ {V : Type} (a b : PEqualNP.ProofComplexity.Frege.Formula V) (s1 s2 : Nat), PEqualNP.ProofComplexity.Frege.FregeSizeLE a s1 → PEqualNP.ProofComplexity.Frege.FregeSizeLE b s2 → PEqualNP.ProofComplexity.Frege.FregeSizeLE (PEqualNP.ProofComplexity.Frege.Formula.and a b) (s1 + s2 + 5 * (a.size + b.size) + 6) := by
  intro V a b s1 s2 h1 h2
  obtain ⟨πa, hIa, hsa⟩ := h1
  obtain ⟨πb, hIb, hsb⟩ := h2
  let ax : Formula V := Formula.imp a (Formula.imp b (Formula.and a b))
  let W : Formula V := Formula.imp b (Formula.and a b)
  let Z : Formula V := Formula.and a b
  let P : List (Formula V) := πa ++ πb
  have hP : IsProof P := proof_append2 hIa.1 hIb.1
  have hAp : a ∈ P := mem_append_left2 hIa.2
  have hBp : b ∈ P := mem_append_right2 hIb.2
  have hAx : fregeAxiom ax := fregeAxiom.andIntro a b
  have h1p : IsProof (ax :: P) := IsProof.ax hP hAx
  have hAmem : a ∈ ax :: P := by simp [hAp]
  have hAxmem : Formula.imp a (Formula.imp b (Formula.and a b)) ∈ ax :: P := by simp [ax]
  have h2p : IsProof (W :: ax :: P) := IsProof.mp h1p hAmem hAxmem
  have hBmem : b ∈ W :: ax :: P := by simp [hBp]
  have hWmem : W ∈ W :: ax :: P := by simp
  have h3p : IsProof (Z :: W :: ax :: P) := IsProof.mp h2p hBmem hWmem
  have hZmem : Z ∈ Z :: W :: ax :: P := by simp
  refine ⟨Z :: W :: ax :: P, ⟨h3p, ?_⟩, ?_⟩
  · exact hZmem
  · have hps : proofSize (Z :: W :: ax :: P) = proofSize πa + proofSize πb + (4 * a.size + 5 * b.size + 6) := by
      have hstep : proofSize (Z :: W :: ax :: P) = Formula.size Z + (Formula.size W + (Formula.size ax + proofSize P)) := by simp only [proofSize, List.map_cons, List.foldr_cons]
      rw [hstep, proofSize_append2]
      simp only [Z, W, ax, Formula.size]
      omega
    rw [hps]
    omega


private lemma bigAnd_aux {V : Type} (g : Formula V → Nat) (l : List (Formula V))
    (hg : ∀ A ∈ l, FregeSizeLE A (g A)) :
    FregeSizeLE (bigAnd l) ((l.map g).sum + 6 * (bigAnd l).size * (bigAnd l).size) := by
  induction l with
  | nil =>
      refine ⟨[Formula.top], ?_, ?_⟩
      · constructor
        · exact IsProof.ax IsProof.nil fregeAxiom.topI
        · simp [bigAnd]
      · have htop : bigAnd ([] : List (Formula V)) = Formula.top := by simp [bigAnd]
        rw [htop]
        simp [proofSize, Formula.size]
  | cons A rest ih =>
      cases rest with
      | nil =>
          obtain ⟨π, hI, hs⟩ := hg A (by simp)
          refine ⟨π, ?_, ?_⟩
          · simpa [bigAnd] using hI
          · have hsum1 : ((A :: []).map g).sum = g A := by simp
            have hba1 : bigAnd (A :: []) = A := by simp [bigAnd]
            rw [hsum1, hba1]
            have hnonneg : 0 ≤ 6 * A.size * A.size := by positivity
            omega
      | cons B rs =>
          have hA := hg A (by simp)
          have hst := ih (fun C hC => hg C (by simp [hC]))
          let bR : Formula V := bigAnd (B :: rs)
          let gt : Nat := ((B :: rs).map g).sum
          have hconj := conj_size_le A bR (g A) (gt + 6 * bR.size * bR.size) hA hst
          obtain ⟨π, hI, hs⟩ := hconj
          refine ⟨π, ?_, ?_⟩
          · have hba : bigAnd (A :: B :: rs) = Formula.and A bR := by simp [bigAnd, bR]
            rw [hba]
            exact hI
          · have hba : bigAnd (A :: B :: rs) = Formula.and A bR := by simp [bigAnd, bR]
            have hsum : ((A :: B :: rs).map g).sum = g A + gt := by simp [gt]
            rw [hba, hsum]
            simp only [Formula.size]
            have hx : 0 ≤ A.size := Nat.zero_le _
            have hy : 0 ≤ bR.size := Nat.zero_le _
            nlinarith

theorem OG.listConjunction : ∀ {V : Type} (g : PEqualNP.ProofComplexity.Frege.Formula V → Nat) (l : List (PEqualNP.ProofComplexity.Frege.Formula V)), (∀ A ∈ l, PEqualNP.ProofComplexity.Frege.FregeSizeLE A (g A)) → PEqualNP.ProofComplexity.Frege.FregeSizeLE (PEqualNP.ProofComplexity.Frege.bigAnd l) ((l.map g).sum + 6 * (PEqualNP.ProofComplexity.Frege.bigAnd l).size * (PEqualNP.ProofComplexity.Frege.bigAnd l).size) := by
  intro V g l hg
  exact bigAnd_aux g l hg

-- Compatibility with the original public name.
alias OG.S940b6d245a0b968274e863c968e49d11 := OG.listConjunction
