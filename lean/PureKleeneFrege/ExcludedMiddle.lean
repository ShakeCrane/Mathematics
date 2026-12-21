module
public import Mathlib
public import PureKleeneFrege.Core

public section
set_option maxHeartbeats 500000

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in
theorem OG.excludedMiddleWitness {V : Type} (A : Formula V) : ∃ p, IsFregeProof p (or A (not A)) ∧ proofSize p = 183 * A.size + 315 := by
  let n : Formula V := not A
  let L : Formula V := or A n
  let H : Formula V := not L
  let NN : Formula V := not n
  let AL : Formula V := imp A L
  let AH : Formula V := imp A H
  let NH : Formula V := imp n H
  let NL : Formula V := imp n L
  let C : Formula V := imp AH n
  let H_C : Formula V := imp H C
  let hNA : Formula V := imp H n
  let NN_ax : Formula V := imp NN A
  let H_NN_A : Formula V := imp NH NN_ax
  let NH_A : Formula V := imp NH A
  let C2 : Formula V := imp NH NN
  let M2 : Formula V := imp H_NN_A NH_A
  let notH : Formula V := not H
  let hA : Formula V := imp H A
  let N1 : Formula V := imp hNA notH
  let NI_A : Formula V := imp AL C
  let K_C : Formula V := imp C H_C
  let K_H_AH : Formula V := imp H AH
  let M1 : Formula V := imp H_C hNA
  let S1 : Formula V := imp K_H_AH M1
  let NI_n : Formula V := imp NL C2
  let K_NN_A_NH : Formula V := imp NN_ax H_NN_A
  let S2 : Formula V := imp C2 M2
  let K_H_NH : Formula V := imp H NH
  let H_NHA : Formula V := imp H NH_A
  let M3 : Formula V := imp H_NHA hA
  let S3 : Formula V := imp K_H_NH M3
  let K_NH_A_H : Formula V := imp NH_A H_NHA
  let NI_H : Formula V := imp hA N1
  let NN_L : Formula V := imp notH L
  have h1 : IsProof [AL] := IsProof.ax IsProof.nil (fregeAxiom.orLeft A n)
  have h2 : IsProof [NI_A, AL] := IsProof.ax h1 (fregeAxiom.notIntro A L)
  have h3 : IsProof [C, NI_A, AL] := IsProof.mp (A := AL) (B := C) h2 (by simp) (by simp [NI_A])
  have h4 : IsProof [K_C, C, NI_A, AL] := IsProof.ax h3 (fregeAxiom.k C H)
  have h5 : IsProof [H_C, K_C, C, NI_A, AL] := IsProof.mp (A := C) (B := H_C) h4 (by simp) (by simp [K_C])
  have h6 : IsProof [K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h5 (fregeAxiom.k H A)
  have h7 : IsProof [S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h6 (fregeAxiom.s H AH n)
  have h8 : IsProof [M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := K_H_AH) (B := M1) h7 (by simp) (by simp [S1])
  have h9 : IsProof [hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := H_C) (B := hNA) h8 (by simp) (by simp [M1])
  have h10 : IsProof [NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h9 (fregeAxiom.orRight A n)
  have h11 : IsProof [NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h10 (fregeAxiom.notIntro n L)
  have h12 : IsProof [C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := NL) (B := C2) h11 (by simp) (by simp [NI_n])
  have h13 : IsProof [NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h12 (fregeAxiom.notNot A)
  have h14 : IsProof [S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h13 (fregeAxiom.s NH NN A)
  have h15 : IsProof [K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h14 (fregeAxiom.k NN_ax NH)
  have h16 : IsProof [H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := NN_ax) (B := H_NN_A) h15 (by simp) (by simp [K_NN_A_NH])
  have h17 : IsProof [M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := C2) (B := M2) h16 (by simp) (by simp [S2])
  have h18 : IsProof [NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := H_NN_A) (B := NH_A) h17 (by simp) (by simp [M2])
  have h19 : IsProof [K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h18 (fregeAxiom.k H n)
  have h20 : IsProof [S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h19 (fregeAxiom.s H NH A)
  have h21 : IsProof [K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h20 (fregeAxiom.k NH_A H)
  have h22 : IsProof [H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := NH_A) (B := H_NHA) h21 (by simp) (by simp [K_NH_A_H])
  have h23 : IsProof [M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := K_H_NH) (B := M3) h22 (by simp) (by simp [S3])
  have h24 : IsProof [hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := H_NHA) (B := hA) h23 (by simp) (by simp [M3])
  have h25 : IsProof [NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h24 (fregeAxiom.notIntro H A)
  have h26 : IsProof [N1, NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := hA) (B := N1) h25 (by simp) (by simp [NI_H])
  have h27 : IsProof [notH, N1, NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := hNA) (B := notH) h26 (by simp) (by simp [N1])
  have h28 : IsProof [NN_L, notH, N1, NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.ax h27 (fregeAxiom.notNot L)
  have h29 : IsProof [L, NN_L, notH, N1, NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL] := IsProof.mp (A := notH) (B := L) h28 (by simp) (by simp [NN_L])
  refine ⟨[L, NN_L, notH, N1, NI_H, hA, M3, H_NHA, K_NH_A_H, S3, K_H_NH, NH_A, M2, H_NN_A, K_NN_A_NH, S2, NN_ax, C2, NI_n, NL, hNA, M1, S1, K_H_AH, H_C, K_C, C, NI_A, AL], ⟨h29, by simp [L, n]⟩, ?_⟩
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, proofSize, Formula.size, n, H, NN, AH, NH, AL, NI_A, C, K_C, H_C, K_H_AH, S1, M1, hNA, NL, NI_n, C2, NN_ax, S2, K_NN_A_NH, H_NN_A, M2, NH_A, K_H_NH, S3, K_NH_A_H, H_NHA, M3, hA, NI_H, N1, notH, NN_L, L]
  omega

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in
theorem OG.excludedMiddle {V : Type} (A : Formula V) :
    FregeSizeLE (or A (not A)) (1000 * (A.size + 1)) := by
  obtain ⟨p, hp, hs⟩ := OG.excludedMiddleWitness A
  exact ⟨p, hp, by omega⟩

-- Compatibility with the original public name.
alias OG.Slem_placeholder := OG.excludedMiddle
