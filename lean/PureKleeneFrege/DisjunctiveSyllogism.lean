module
public import Mathlib
public import PureKleeneFrege.Core

public section

open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula

theorem OG.disjunctiveSyllogismBound : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (A B : Formula V) (s t : Nat), FregeSizeLE (or A B) s → FregeSizeLE (not A) t → FregeSizeLE B (55 * A.size + 91 * B.size + 202 + s + t) := by
  intro V A B s t hH hNA
  rcases hH with ⟨πH, ⟨hHis, hHmem⟩, hHsize⟩
  rcases hNA with ⟨πN, ⟨hNis, hNmem⟩, hNsize⟩
  have append_proof : ∀ (l1 l2 : List (Formula V)), IsProof l1 → IsProof l2 → IsProof (l1 ++ l2) := by
    intro l1 l2 h1 h2
    induction h1 with
    | nil => simpa using h2
    | ax hπ hX ih => simpa using IsProof.ax ih hX
    | mp hπ hX hImp ih => simpa using IsProof.mp ih (List.mem_append_left _ hX) (List.mem_append_left _ hImp)
  have proofSize_append : ∀ (l1 l2 : List (Formula V)), proofSize (l1 ++ l2) = proofSize l1 + proofSize l2 := by
    intro l1 l2
    induction l1 with
    | nil => simp [proofSize]
    | cons a l ih =>
        have h1 : proofSize ((a :: l) ++ l2) = a.size + proofSize (l ++ l2) := by simp [proofSize]
        have h2 : proofSize (a :: l) = a.size + proofSize l := by simp [proofSize]
        rw [h1, h2, ih]
        omega
  have push : ∀ {x : Formula V} {l : List (Formula V)} (a : Formula V), x ∈ l → x ∈ a :: l := fun a hx => List.mem_cons_of_mem a hx
  let H : Formula V := Formula.or A B
  let NA : Formula V := Formula.not A
  let NB : Formula V := Formula.not B
  let NNB : Formula V := Formula.not NB
  let BB : Formula V := Formula.imp B B
  let AB : Formula V := Formula.imp A B
  let X : Formula V := Formula.imp NB A
  let Z : Formula V := Formula.imp NB NA
  let Y1 : Formula V := Formula.imp Z NNB
  let W : Formula V := Formula.imp A Z
  let A2 : Formula V := Formula.imp A NNB
  let K2f : Formula V := Formula.imp NA Z
  let KZf : Formula V := Formula.imp Z W
  let K1f : Formula V := Formula.imp A X
  let NIf : Formula V := Formula.imp X Y1
  let KNIf : Formula V := Formula.imp NIf (Formula.imp A NIf)
  let ANI : Formula V := Formula.imp A NIf
  let A1Y1 : Formula V := Formula.imp A Y1
  let S1f : Formula V := Formula.imp K1f (Formula.imp ANI A1Y1)
  let p1f : Formula V := Formula.imp ANI A1Y1
  let S2f : Formula V := Formula.imp W (Formula.imp A1Y1 A2)
  let p2f : Formula V := Formula.imp A1Y1 A2
  let NN : Formula V := Formula.imp NNB B
  let KNNf : Formula V := Formula.imp NN (Formula.imp A NN)
  let ANN : Formula V := Formula.imp A NN
  let S3f : Formula V := Formula.imp A2 (Formula.imp ANN AB)
  let p3f : Formula V := Formula.imp ANN AB
  let BK1 : Formula V := Formula.imp B (Formula.imp BB B)
  let BK2 : Formula V := Formula.imp B BB
  let BS3 : Formula V := Formula.imp BK2 (Formula.imp BK1 BB)
  let BD1 : Formula V := Formula.imp BK1 BB
  let Y0 : Formula V := Formula.imp H B
  let E : Formula V := Formula.imp AB (Formula.imp BB Y0)
  let pE1 : Formula V := Formula.imp BB Y0
  let π : List (Formula V) := πH ++ πN
  let L0 : List (Formula V) := π
  let L1 : List (Formula V) := K2f :: L0
  let L2 : List (Formula V) := Z :: L1
  let L3 : List (Formula V) := KZf :: L2
  let L4 : List (Formula V) := W :: L3
  let L5 : List (Formula V) := K1f :: L4
  let L6 : List (Formula V) := NIf :: L5
  let L7 : List (Formula V) := KNIf :: L6
  let L8 : List (Formula V) := ANI :: L7
  let L9 : List (Formula V) := S1f :: L8
  let L10 : List (Formula V) := p1f :: L9
  let L11 : List (Formula V) := A1Y1 :: L10
  let L12 : List (Formula V) := S2f :: L11
  let L13 : List (Formula V) := p2f :: L12
  let L14 : List (Formula V) := A2 :: L13
  let L15 : List (Formula V) := NN :: L14
  let L16 : List (Formula V) := KNNf :: L15
  let L17 : List (Formula V) := ANN :: L16
  let L18 : List (Formula V) := S3f :: L17
  let L19 : List (Formula V) := p3f :: L18
  let L20 : List (Formula V) := AB :: L19
  let L21 : List (Formula V) := BK1 :: L20
  let L22 : List (Formula V) := BK2 :: L21
  let L23 : List (Formula V) := BS3 :: L22
  let L24 : List (Formula V) := BD1 :: L23
  let L25 : List (Formula V) := BB :: L24
  let L26 : List (Formula V) := E :: L25
  let L27 : List (Formula V) := pE1 :: L26
  let L28 : List (Formula V) := Y0 :: L27
  let L29 : List (Formula V) := B :: L28
  have hπis : IsProof π := append_proof πH πN hHis hNis
  have hHinπ : H ∈ π := by simp [π, H, hHmem]
  have hNAinπ : NA ∈ π := by simp [π, NA, hNmem]
  have hHinL0 : H ∈ L0 := by simpa [L0] using hHinπ
  have hNAinL0 : NA ∈ L0 := by simpa [L0] using hNAinπ
  have hL1 : IsProof L1 := IsProof.ax hπis (fregeAxiom.k NA NB)
  have hNAinL1 : NA ∈ L1 := by simp [L1, L0, hNAinL0]
  have hK2inL1 : K2f ∈ L1 := by simp [L1]
  have hL2 : IsProof L2 := IsProof.mp hL1 hNAinL1 hK2inL1
  have hL3 : IsProof L3 := IsProof.ax hL2 (fregeAxiom.k Z A)
  have hZinL3 : Z ∈ L3 := by simp [L3, L2]
  have hKZinL3 : KZf ∈ L3 := by simp [L3]
  have hL4 : IsProof L4 := IsProof.mp hL3 hZinL3 hKZinL3
  have hL5 : IsProof L5 := IsProof.ax hL4 (fregeAxiom.k A NB)
  have hL6 : IsProof L6 := IsProof.ax hL5 (fregeAxiom.notIntro NB A)
  have hL7 : IsProof L7 := IsProof.ax hL6 (fregeAxiom.k NIf A)
  have hNIfinL7 : NIf ∈ L7 := by simp [L7, L6]
  have hKNIfinL7 : KNIf ∈ L7 := by simp [L7]
  have hL8 : IsProof L8 := IsProof.mp hL7 hNIfinL7 hKNIfinL7
  have hL9 : IsProof L9 := IsProof.ax hL8 (fregeAxiom.s A X Y1)
  have hK1inL5 : K1f ∈ L5 := by simp [L5]
  have hK1inL9 : K1f ∈ L9 := push S1f (push ANI (push KNIf (push NIf hK1inL5)))
  have hS1inL9 : S1f ∈ L9 := by simp [L9]
  have hL10 : IsProof L10 := IsProof.mp hL9 hK1inL9 hS1inL9
  have hANIinL10 : ANI ∈ L10 := by simp [L10, L9, L8]
  have hp1inL10 : p1f ∈ L10 := by simp [L10]
  have hL11 : IsProof L11 := IsProof.mp hL10 hANIinL10 hp1inL10
  have hL12 : IsProof L12 := IsProof.ax hL11 (fregeAxiom.s A Z NNB)
  have hWinL4 : W ∈ L4 := by simp [L4]
  have hWinL12 : W ∈ L12 := push S2f (push A1Y1 (push p1f (push S1f (push ANI (push KNIf (push NIf (push K1f hWinL4)))))))
  have hS2inL12 : S2f ∈ L12 := by simp [L12]
  have hL13 : IsProof L13 := IsProof.mp hL12 hWinL12 hS2inL12
  have hA1Y1inL13 : A1Y1 ∈ L13 := by simp [L13, L12, L11]
  have hp2inL13 : p2f ∈ L13 := by simp [L13]
  have hL14 : IsProof L14 := IsProof.mp hL13 hA1Y1inL13 hp2inL13
  have hL15 : IsProof L15 := IsProof.ax hL14 (fregeAxiom.notNot B)
  have hL16 : IsProof L16 := IsProof.ax hL15 (fregeAxiom.k NN A)
  have hNNinL16 : NN ∈ L16 := by simp [L16, L15]
  have hKNNinL16 : KNNf ∈ L16 := by simp [L16]
  have hL17 : IsProof L17 := IsProof.mp hL16 hNNinL16 hKNNinL16
  have hL18 : IsProof L18 := IsProof.ax hL17 (fregeAxiom.s A NNB B)
  have hA2inL14 : A2 ∈ L14 := by simp [L14]
  have hA2inL18 : A2 ∈ L18 := push S3f (push ANN (push KNNf (push NN hA2inL14)))
  have hS3inL18 : S3f ∈ L18 := by simp [L18]
  have hL19 : IsProof L19 := IsProof.mp hL18 hA2inL18 hS3inL18
  have hNNinL19 : ANN ∈ L19 := by simp [L19, L18, L17]
  have hp3inL19 : p3f ∈ L19 := by simp [L19]
  have hL20 : IsProof L20 := IsProof.mp hL19 hNNinL19 hp3inL19
  have hL21 : IsProof L21 := IsProof.ax hL20 (fregeAxiom.k B BB)
  have hL22 : IsProof L22 := IsProof.ax hL21 (fregeAxiom.k B B)
  have hL23 : IsProof L23 := IsProof.ax hL22 (fregeAxiom.s B BB B)
  have hBK2inL23 : BK2 ∈ L23 := by simp [L23, L22]
  have hBS3inL23 : BS3 ∈ L23 := by simp [L23]
  have hL24 : IsProof L24 := IsProof.mp hL23 hBK2inL23 hBS3inL23
  have hBK1inL21 : BK1 ∈ L21 := by simp [L21]
  have hBK1inL24 : BK1 ∈ L24 := push BD1 (push BS3 (push BK2 hBK1inL21))
  have hBD1inL24 : BD1 ∈ L24 := by simp [L24]
  have hL25 : IsProof L25 := IsProof.mp hL24 hBK1inL24 hBD1inL24
  have hL26 : IsProof L26 := IsProof.ax hL25 (fregeAxiom.orElim A B B)
  have hABinL20 : AB ∈ L20 := List.mem_cons_self
  have hABinL26 : AB ∈ L26 := push E (push BB (push BD1 (push BS3 (push BK2 (push BK1 hABinL20)))))
  have hEinL26 : E ∈ L26 := List.mem_cons_self
  have hL27 : IsProof L27 := IsProof.mp hL26 hABinL26 hEinL26
  have hBBinL25 : BB ∈ L25 := List.mem_cons_self
  have hBBinL27 : BB ∈ L27 := push pE1 (push E hBBinL25)
  have hpE1inL27 : pE1 ∈ L27 := List.mem_cons_self
  have hL28 : IsProof L28 := IsProof.mp hL27 hBBinL27 hpE1inL27
  have hY0inL28 : Y0 ∈ L28 := List.mem_cons_self
  have hHinT1 : H ∈ L1 := push K2f hHinL0
  have hHinT2 : H ∈ L2 := push Z hHinT1
  have hHinT3 : H ∈ L3 := push KZf hHinT2
  have hHinT4 : H ∈ L4 := push W hHinT3
  have hHinT5 : H ∈ L5 := push K1f hHinT4
  have hHinT6 : H ∈ L6 := push NIf hHinT5
  have hHinT7 : H ∈ L7 := push KNIf hHinT6
  have hHinT8 : H ∈ L8 := push ANI hHinT7
  have hHinT9 : H ∈ L9 := push S1f hHinT8
  have hHinT10 : H ∈ L10 := push p1f hHinT9
  have hHinT11 : H ∈ L11 := push A1Y1 hHinT10
  have hHinT12 : H ∈ L12 := push S2f hHinT11
  have hHinT13 : H ∈ L13 := push p2f hHinT12
  have hHinT14 : H ∈ L14 := push A2 hHinT13
  have hHinT15 : H ∈ L15 := push NN hHinT14
  have hHinT16 : H ∈ L16 := push KNNf hHinT15
  have hHinT17 : H ∈ L17 := push ANN hHinT16
  have hHinT18 : H ∈ L18 := push S3f hHinT17
  have hHinT19 : H ∈ L19 := push p3f hHinT18
  have hHinT20 : H ∈ L20 := push AB hHinT19
  have hHinT21 : H ∈ L21 := push BK1 hHinT20
  have hHinT22 : H ∈ L22 := push BK2 hHinT21
  have hHinT23 : H ∈ L23 := push BS3 hHinT22
  have hHinT24 : H ∈ L24 := push BD1 hHinT23
  have hHinT25 : H ∈ L25 := push BB hHinT24
  have hHinT26 : H ∈ L26 := push E hHinT25
  have hHinL27 : H ∈ L27 := push pE1 hHinT26
  have hHinL28 : H ∈ L28 := push Y0 hHinL27
  have hL29 : IsProof L29 := IsProof.mp hL28 hHinL28 hY0inL28
  refine ⟨L29, ⟨hL29, by simp [L29]⟩, ?_⟩
  have hπsize : proofSize π = proofSize πH + proofSize πN := proofSize_append πH πN
  have hp29 : proofSize L29 = B.size + proofSize L28 := by simp [proofSize, L29]
  have hp28 : proofSize L28 = Y0.size + proofSize L27 := by simp [proofSize, L28]
  have hp27 : proofSize L27 = pE1.size + proofSize L26 := by simp [proofSize, L27]
  have hp26 : proofSize L26 = E.size + proofSize L25 := by simp [proofSize, L26]
  have hp25 : proofSize L25 = BB.size + proofSize L24 := by simp [proofSize, L25]
  have hp24 : proofSize L24 = BD1.size + proofSize L23 := by simp [proofSize, L24]
  have hp23 : proofSize L23 = BS3.size + proofSize L22 := by simp [proofSize, L23]
  have hp22 : proofSize L22 = BK2.size + proofSize L21 := by simp [proofSize, L22]
  have hp21 : proofSize L21 = BK1.size + proofSize L20 := by simp [proofSize, L21]
  have hp20 : proofSize L20 = AB.size + proofSize L19 := by simp [proofSize, L20]
  have hp19 : proofSize L19 = p3f.size + proofSize L18 := by simp [proofSize, L19]
  have hp18 : proofSize L18 = S3f.size + proofSize L17 := by simp [proofSize, L18]
  have hp17 : proofSize L17 = ANN.size + proofSize L16 := by simp [proofSize, L17]
  have hp16 : proofSize L16 = KNNf.size + proofSize L15 := by simp [proofSize, L16]
  have hp15 : proofSize L15 = NN.size + proofSize L14 := by simp [proofSize, L15]
  have hp14 : proofSize L14 = A2.size + proofSize L13 := by simp [proofSize, L14]
  have hp13 : proofSize L13 = p2f.size + proofSize L12 := by simp [proofSize, L13]
  have hp12 : proofSize L12 = S2f.size + proofSize L11 := by simp [proofSize, L12]
  have hp11 : proofSize L11 = A1Y1.size + proofSize L10 := by simp [proofSize, L11]
  have hp10 : proofSize L10 = p1f.size + proofSize L9 := by simp [proofSize, L10]
  have hp9 : proofSize L9 = S1f.size + proofSize L8 := by simp [proofSize, L9]
  have hp8 : proofSize L8 = ANI.size + proofSize L7 := by simp [proofSize, L8]
  have hp7 : proofSize L7 = KNIf.size + proofSize L6 := by simp [proofSize, L7]
  have hp6 : proofSize L6 = NIf.size + proofSize L5 := by simp [proofSize, L6]
  have hp5 : proofSize L5 = K1f.size + proofSize L4 := by simp [proofSize, L5]
  have hp4 : proofSize L4 = W.size + proofSize L3 := by simp [proofSize, L4]
  have hp3 : proofSize L3 = KZf.size + proofSize L2 := by simp [proofSize, L3]
  have hp2 : proofSize L2 = Z.size + proofSize L1 := by simp [proofSize, L2]
  have hp1 : proofSize L1 = K2f.size + proofSize L0 := by simp [proofSize, L1]
  have hp0 : proofSize L0 = proofSize π := by rfl
  have hsum : proofSize L29 = proofSize π + (B.size + Y0.size + pE1.size + E.size + BB.size + BD1.size + BS3.size + BK2.size + BK1.size + AB.size + p3f.size + S3f.size + ANN.size + KNNf.size + NN.size + A2.size + p2f.size + S2f.size + A1Y1.size + p1f.size + S1f.size + ANI.size + KNIf.size + NIf.size + K1f.size + W.size + KZf.size + Z.size + K2f.size) := by
    rw [hp29, hp28, hp27, hp26, hp25, hp24, hp23, hp22, hp21, hp20, hp19, hp18, hp17, hp16, hp15, hp14, hp13, hp12, hp11, hp10, hp9, hp8, hp7, hp6, hp5, hp4, hp3, hp2, hp1, hp0]
    ring
  have hsumSizes : B.size + Y0.size + pE1.size + E.size + BB.size + BD1.size + BS3.size + BK2.size + BK1.size + AB.size + p3f.size + S3f.size + ANN.size + KNNf.size + NN.size + A2.size + p2f.size + S2f.size + A1Y1.size + p1f.size + S1f.size + ANI.size + KNIf.size + NIf.size + K1f.size + W.size + KZf.size + Z.size + K2f.size = 55 * A.size + 91 * B.size + 202 := by
    simp only [H, NA, NB, NNB, BB, AB, X, Z, Y1, W, A2, K2f, KZf, K1f, NIf, KNIf, ANI, A1Y1, S1f, p1f, S2f, p2f, NN, KNNf, ANN, S3f, p3f, BK1, BK2, BS3, BD1, Y0, E, pE1, Formula.size]
    ring
  have hsize_exact : proofSize L29 = proofSize π + (55 * A.size + 91 * B.size + 202) := by
    rw [hsum, hsumSizes]
  have hle : proofSize π + (55 * A.size + 91 * B.size + 202) ≤ 55 * A.size + 91 * B.size + 202 + s + t := by
    rw [hπsize]
    omega
  exact le_trans (le_of_eq hsize_exact) hle

theorem OG.disjunctiveSyllogism : open PEqualNP.ProofComplexity.Frege PEqualNP.ProofComplexity.Frege.Formula in ∀ {V : Type} (A B : Formula V) (s t : Nat), FregeSizeLE (or A B) s → FregeSizeLE (not A) t → FregeSizeLE B (60 * A.size + 96 * B.size + 210 + s + t) := by
  intro V A B s t ha hb
  obtain ⟨p, hp, hs⟩ := OG.disjunctiveSyllogismBound A B s t ha hb
  exact ⟨p, hp, by omega⟩

-- Compatibility with the original public name.
alias OG.S5bbf4535694ee0a13627b483c1036d19 := OG.disjunctiveSyllogism
