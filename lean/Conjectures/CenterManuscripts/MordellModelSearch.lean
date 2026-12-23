import Mathlib

theorem Conjectures.CenterManuscripts.MordellModelSearch : (by
  classical
  exact ∀ (D : Set ℕ) (test : ℕ → ℕ → Bool), Computable₂ test → (∀ x ∈ D, ∃ n, test x n = true) → ∃ pick : ℕ →. ℕ, Partrec pick ∧ ∀ x ∈ D, ∃ n ∈ pick x, test x n = true ∧ ∀ m < n, test x m = false) := by
  intro D test htest hex
  refine ⟨fun x => Nat.rfind (fun n => Part.some (test x n)), ?_, ?_⟩
  · exact Partrec.rfind htest.partrec
  · intro x hx
    classical
    have h := hex x hx
    let n := Nat.find h
    refine ⟨n, ?_, Nat.find_spec h, fun m hm => by simpa using Nat.find_min h hm⟩
    exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec h).symm, fun {m} hm => by
      have hf : test x m = false := by simpa using Nat.find_min h hm
      exact Part.mem_some_iff.mpr hf.symm⟩
