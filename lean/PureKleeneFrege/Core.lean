/-!
# A Frege proof system with proof size in symbols

Drafted in-house by the definitions builder (cslib1) on pnprule1-opus RULED 15:30:50Z, 17 Dec 2026,
for the pigeonhole proposal of lead-not-equal. Written in our own words from the standard textbook
definition of a Frege system (a fixed finite set of sound axiom schemes and rules, implicationally
complete, proofs measured by their number of symbols). Zero bytes of any outside text are copied.
This module only ADDS: it imports nothing and changes no existing module of the root.

WHAT THE SYSTEM IS, EXACTLY.
* Formulas: variables of an arbitrary type `V`, the constants `top` and `bot`, negation, and the
  binary connectives `and`, `or`, `imp`. Formulas are trees; nothing is shared.
* Axiom schemes, for all formulas `A`, `B`, `C` (`fregeAxiom`, twelve schemes):
    1. `A → (B → A)`
    2. `(A → B) → ((A → (B → C)) → (A → C))`
    3. `A → (B → A ∧ B)`
    4. `A ∧ B → A`            5. `A ∧ B → B`
    6. `A → A ∨ B`            7. `B → A ∨ B`
    8. `(A → C) → ((B → C) → (A ∨ B → C))`
    9. `(A → B) → ((A → ¬B) → ¬A)`
   10. `¬¬A → A`
   11. `⊤`                   12. `⊥ → A`
  Schemes 1 to 10 are the classical propositional calculus of Kleene's textbook system; 11 and 12
  give the two constants their meaning.
* The one rule: modus ponens, from `A` and `A → B` infer `B`.
* THERE IS NO SUBSTITUTION RULE and THERE ARE NO EXTENSION VARIABLES. This is a plain Frege system.
  Substitution Frege and extended Frege are different, stronger-looking systems and are not
  defined here. (The schemes are instantiated with arbitrary formulas: that is how every Frege
  system reads its axiom schemes, and it is not the substitution rule, which would let a proof
  substitute into a line it has already derived.)

PROOFS AND THEIR SIZE.
* A proof is a list of formulas written NEWEST LINE FIRST, as `IsDerivation` in
  `PEqualNP.Defs.ProofComplexity` writes resolution derivations: each line is an instance of an
  axiom scheme, or follows by modus ponens from two lines that stand after it in the list.
* `IsFregeProof π φ`: `π` is a proof and `φ` is one of its lines.
* Size: `Formula.size` counts one symbol for each variable, constant and connective occurrence.
  Brackets are not counted; a fully bracketed string has at most three times as many symbols, so
  size classes agree up to a constant factor. The size of a proof is the sum of the sizes of its
  lines (`proofSize`); its number of lines is `π.length`.

HONEST NOTES.
* Soundness and completeness of this rule set are theorems, not part of the definition. Soundness
  (every line of a proof is a tautology) is checked separately against this file; completeness is
  the classical theorem for this calculus and is not proved here.
* Any two Frege systems over complete bases polynomially simulate each other (a theorem, again not
  part of the definition), so a polynomial size bound for this one system is a bound for Frege
  proofs in the usual sense up to polynomial factors.
* `phpTaut m n` is the pigeonhole principle as one formula on the variables `(i, j)`, "pigeon `i`
  sits in hole `j`": if every pigeon sits in some hole then two different pigeons share a hole. It
  is a tautology exactly when `m > n`; the proposal's case is `m = n + 1`. The big conjunctions and
  disjunctions are nested to the right in the order of `List.finRange`; an empty one is `⊤`
  (conjunction) or `⊥` (disjunction), and a one-element one is that element.
-/

namespace PEqualNP.ProofComplexity.Frege

/-- A propositional formula over variables of type `V`. -/
inductive Formula (V : Type) : Type
  | var : V → Formula V
  | top : Formula V
  | bot : Formula V
  | not : Formula V → Formula V
  | and : Formula V → Formula V → Formula V
  | or : Formula V → Formula V → Formula V
  | imp : Formula V → Formula V → Formula V

namespace Formula

variable {V : Type}

/-- The truth value of a formula under the assignment `a`. -/
def eval (a : V → Bool) : Formula V → Bool
  | var v => a v
  | top => true
  | bot => false
  | not A => !(A.eval a)
  | and A B => A.eval a && B.eval a
  | or A B => A.eval a || B.eval a
  | imp A B => !(A.eval a) || B.eval a

/-- The number of symbols of a formula: one for each variable, constant and connective occurrence. -/
def size : Formula V → Nat
  | var _ => 1
  | top => 1
  | bot => 1
  | not A => A.size + 1
  | and A B => A.size + B.size + 1
  | or A B => A.size + B.size + 1
  | imp A B => A.size + B.size + 1

/-- Every assignment makes the formula true. -/
def Tautology (A : Formula V) : Prop :=
  ∀ a : V → Bool, A.eval a = true

end Formula

open Formula

/-- `A` is an instance of one of the twelve axiom schemes of the system. -/
inductive fregeAxiom {V : Type} : Formula V → Prop
  | k (A B : Formula V) : fregeAxiom (imp A (imp B A))
  | s (A B C : Formula V) :
      fregeAxiom (imp (imp A B) (imp (imp A (imp B C)) (imp A C)))
  | andIntro (A B : Formula V) : fregeAxiom (imp A (imp B (and A B)))
  | andLeft (A B : Formula V) : fregeAxiom (imp (and A B) A)
  | andRight (A B : Formula V) : fregeAxiom (imp (and A B) B)
  | orLeft (A B : Formula V) : fregeAxiom (imp A (or A B))
  | orRight (A B : Formula V) : fregeAxiom (imp B (or A B))
  | orElim (A B C : Formula V) :
      fregeAxiom (imp (imp A C) (imp (imp B C) (imp (or A B) C)))
  | notIntro (A B : Formula V) :
      fregeAxiom (imp (imp A B) (imp (imp A (not B)) (not A)))
  | notNot (A : Formula V) : fregeAxiom (imp (not (not A)) A)
  | topI : fregeAxiom top
  | botE (A : Formula V) : fregeAxiom (imp bot A)

/-- `IsProof π`: the list `π`, written NEWEST LINE FIRST, is a Frege proof. Each line is an axiom
instance, or follows by modus ponens from two lines that stand after it (so were derived before
it). There is no other rule: no substitution rule and no extension variables. -/
inductive IsProof {V : Type} : List (Formula V) → Prop
  | nil : IsProof []
  | ax {π : List (Formula V)} {A : Formula V} : IsProof π → fregeAxiom A → IsProof (A :: π)
  | mp {π : List (Formula V)} {A B : Formula V} :
      IsProof π → A ∈ π → imp A B ∈ π → IsProof (B :: π)

/-- `π` is a Frege proof of `φ`: a proof one of whose lines is `φ`. -/
def IsFregeProof {V : Type} (π : List (Formula V)) (φ : Formula V) : Prop :=
  IsProof π ∧ φ ∈ π

/-- The size of a proof: the total number of symbols of its lines. -/
def proofSize {V : Type} (π : List (Formula V)) : Nat :=
  (π.map Formula.size).foldr (· + ·) 0

/-- `φ` has a Frege proof of size at most `s`. -/
def FregeSizeLE {V : Type} (φ : Formula V) (s : Nat) : Prop :=
  ∃ π : List (Formula V), IsFregeProof π φ ∧ proofSize π ≤ s

/-- The conjunction of a list, nested to the right: `⊤` if empty, the element if one. -/
def bigAnd {V : Type} : List (Formula V) → Formula V
  | [] => top
  | [A] => A
  | A :: rest => and A (bigAnd rest)

/-- The disjunction of a list, nested to the right: `⊥` if empty, the element if one. -/
def bigOr {V : Type} : List (Formula V) → Formula V
  | [] => bot
  | [A] => A
  | A :: rest => or A (bigOr rest)

/-- The pigeonhole principle for `m` pigeons and `n` holes as one formula. The variable `(i, j)`
says pigeon `i` sits in hole `j`. Left of the implication: every pigeon sits in some hole. Right:
some hole `j` holds two pigeons `i < i'`. A tautology exactly when `m > n`. -/
def phpTaut (m n : Nat) : Formula (Fin m × Fin n) :=
  imp
    (bigAnd ((List.finRange m).map fun i =>
      bigOr ((List.finRange n).map fun j => var (i, j))))
    (bigOr ((List.finRange n).flatMap fun j =>
      (List.finRange m).flatMap fun i =>
        ((List.finRange m).filter fun i' => i < i').map fun i' =>
          and (var (i, j)) (var (i', j))))

end PEqualNP.ProofComplexity.Frege
