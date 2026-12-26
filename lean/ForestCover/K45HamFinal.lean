-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteK45TwoMatchHam

open SimpleGraph

variable {V : Type*}

def IsHamPath (G : SimpleGraph V) (S : Finset V) (p : List V) : Prop :=
  p.Nodup ∧
  (∀ v, v ∈ p ↔ v ∈ S) ∧
  (∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj))

private lemma append_adj (G : SimpleGraph V) {p q : List V}
    (hp_ne : 1 ≤ p.length) (hq_ne : 1 ≤ q.length)
    (hp : ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj))
    (hq : ∀ j (hj : j + 1 < q.length), G.Adj (q[j]'(by omega)) (q[j + 1]'hj))
    (hbridge : G.Adj (p[p.length - 1]'(by omega)) (q[0]'(by omega))) :
    ∀ j (hj : j + 1 < (p ++ q).length),
      G.Adj ((p ++ q)[j]'(by omega)) ((p ++ q)[j + 1]'hj) := by
  intro j hj
  simp only [List.length_append] at hj
  by_cases h1 : j + 1 < p.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hp j h1
  · by_cases h2 : j = p.length - 1
    · subst h2
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      simpa [show p.length - 1 + 1 - p.length = 0 by omega] using hbridge
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hstep := hq (j - p.length) (by omega)
      simpa [show j + 1 - p.length = j - p.length + 1 by omega] using hstep

private lemma adj_chain_3 (G : SimpleGraph V) {x₁ x₂ x₃ : V}
    (h1 : G.Adj x₁ x₂) (h2 : G.Adj x₂ x₃) :
    ∀ j (hj : j + 1 < [x₁, x₂, x₃].length),
      G.Adj ([x₁, x₂, x₃][j]'(by omega)) ([x₁, x₂, x₃][j + 1]'hj) := by
  intro j hj; simp only [List.length_cons, List.length_nil] at hj
  match j with | 0 => exact h1 | 1 => exact h2 | j + 2 => omega

private lemma adj_chain_4 (G : SimpleGraph V) {x₁ x₂ x₃ x₄ : V}
    (h1 : G.Adj x₁ x₂) (h2 : G.Adj x₂ x₃) (h3 : G.Adj x₃ x₄) :
    ∀ j (hj : j + 1 < [x₁, x₂, x₃, x₄].length),
      G.Adj ([x₁, x₂, x₃, x₄][j]'(by omega)) ([x₁, x₂, x₃, x₄][j + 1]'hj) := by
  intro j hj; simp only [List.length_cons, List.length_nil] at hj
  match j with | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | j + 3 => omega

private lemma adj_chain_5 (G : SimpleGraph V) {x₁ x₂ x₃ x₄ x₅ : V}
    (h1 : G.Adj x₁ x₂) (h2 : G.Adj x₂ x₃) (h3 : G.Adj x₃ x₄) (h4 : G.Adj x₄ x₅) :
    ∀ j (hj : j + 1 < [x₁, x₂, x₃, x₄, x₅].length),
      G.Adj ([x₁, x₂, x₃, x₄, x₅][j]'(by omega)) ([x₁, x₂, x₃, x₄, x₅][j + 1]'hj) := by
  intro j hj; simp only [List.length_cons, List.length_nil] at hj
  match j with | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4 | j + 4 => omega

private lemma adj_chain_6 (G : SimpleGraph V) {x₁ x₂ x₃ x₄ x₅ x₆ : V}
    (h1 : G.Adj x₁ x₂) (h2 : G.Adj x₂ x₃) (h3 : G.Adj x₃ x₄)
    (h4 : G.Adj x₄ x₅) (h5 : G.Adj x₅ x₆) :
    ∀ j (hj : j + 1 < [x₁, x₂, x₃, x₄, x₅, x₆].length),
      G.Adj ([x₁, x₂, x₃, x₄, x₅, x₆][j]'(by omega)) ([x₁, x₂, x₃, x₄, x₅, x₆][j + 1]'hj) := by
  intro j hj; simp only [List.length_cons, List.length_nil] at hj
  match j with
  | 0 => exact h1 | 1 => exact h2 | 2 => exact h3 | 3 => exact h4 | 4 => exact h5 | j + 5 => omega

theorem k45_p3_c6_splice [DecidableEq V] (G : SimpleGraph V)
    {b₁ a₁ b₂ a₂ b₃ a₃ b₄ a₄ b₅ : V}
    (hall_nd : [b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Nodup)
    (hp1 : G.Adj b₁ a₁) (hp2 : G.Adj a₁ b₂)
    (hc1 : G.Adj a₂ b₃) (hc2 : G.Adj b₃ a₃) (hc3 : G.Adj a₃ b₄)
    (hc4 : G.Adj b₄ a₄) (hc5 : G.Adj a₄ b₅) (hc6 : G.Adj b₅ a₂)
    (hb₁_hit : G.Adj b₁ a₂ ∨ G.Adj b₁ a₃ ∨ G.Adj b₁ a₄) :
    ∃ p : List V, IsHamPath G ([b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset) p := by
  have hmk : ∀ (q : List V) (hq_len : 1 ≤ q.length),
      q.Perm [a₂, b₃, a₃, b₄, a₄, b₅] →
      (∀ j (hj : j + 1 < q.length), G.Adj (q[j]'(by omega)) (q[j + 1]'hj)) →
      G.Adj b₁ (q[0]'(by omega)) →
      ∃ p : List V, IsHamPath G ([b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset) p := by
    intro q hq_len hq hcq hbridge
    have hpre : [b₂, a₁, b₁].Perm [b₁, a₁, b₂] := by
      simpa using List.reverse_perm [b₁, a₁, b₂]
    have hperm : ([b₂, a₁, b₁] ++ q).Perm [b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅] := hpre.append hq
    exact ⟨[b₂, a₁, b₁] ++ q, hperm.nodup_iff.mpr hall_nd,
      fun v => by simp only [List.mem_toFinset, hperm.mem_iff],
      append_adj G (by simp) hq_len (adj_chain_3 G hp2.symm hp1.symm) hcq hbridge⟩
  rcases hb₁_hit with h12 | h13 | h14
  · exact hmk [a₂, b₃, a₃, b₄, a₄, b₅] (by simp) (List.Perm.refl _)
      (adj_chain_6 G hc1 hc2 hc3 hc4 hc5) h12
  · have hrot : [a₃, b₄, a₄, b₅, a₂, b₃].Perm [a₂, b₃, a₃, b₄, a₄, b₅] := by
      have h : ([a₂, b₃] ++ [a₃, b₄, a₄, b₅]).Perm ([a₃, b₄, a₄, b₅] ++ [a₂, b₃]) :=
        List.perm_append_comm
      exact h.symm
    exact hmk [a₃, b₄, a₄, b₅, a₂, b₃] (by simp) hrot
      (adj_chain_6 G hc3 hc4 hc5 hc6 hc1) h13
  · have hrot : [a₄, b₅, a₂, b₃, a₃, b₄].Perm [a₂, b₃, a₃, b₄, a₄, b₅] := by
      have h : ([a₂, b₃, a₃, b₄] ++ [a₄, b₅]).Perm ([a₄, b₅] ++ [a₂, b₃, a₃, b₄]) :=
        List.perm_append_comm
      exact h.symm
    exact hmk [a₄, b₅, a₂, b₃, a₃, b₄] (by simp) hrot
      (adj_chain_6 G hc5 hc6 hc1 hc2 hc3) h14

theorem k45_p5_c4_splice [DecidableEq V] (G : SimpleGraph V)
    {b₁ a₁ b₂ a₂ b₃ a₃ b₄ a₄ b₅ : V}
    (hall_nd : [b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Nodup)
    (hp1 : G.Adj b₁ a₁) (hp2 : G.Adj a₁ b₂) (hp3 : G.Adj b₂ a₂) (hp4 : G.Adj a₂ b₃)
    (hc1 : G.Adj a₃ b₄) (hc2 : G.Adj b₄ a₄) (hc3 : G.Adj a₄ b₅) (hc4 : G.Adj b₅ a₃)
    (hb₃_deg2 : G.Adj b₃ a₁ ∨ G.Adj b₃ a₃ ∨ G.Adj b₃ a₄)
    (hhall3 : (G.Adj b₁ a₃ ∨ G.Adj b₁ a₄) ∨
              (G.Adj b₂ a₃ ∨ G.Adj b₂ a₄) ∨
              (G.Adj b₃ a₃ ∨ G.Adj b₃ a₄)) :
    ∃ p : List V, IsHamPath G ([b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset) p := by
  have hmk : ∀ (pre q : List V) (hp_len : 1 ≤ pre.length) (hq_len : 1 ≤ q.length),
      pre.Perm [b₁, a₁, b₂, a₂, b₃] →
      q.Perm [a₃, b₄, a₄, b₅] →
      (∀ j (hj : j + 1 < pre.length), G.Adj (pre[j]'(by omega)) (pre[j + 1]'hj)) →
      (∀ j (hj : j + 1 < q.length), G.Adj (q[j]'(by omega)) (q[j + 1]'hj)) →
      G.Adj (pre[pre.length - 1]'(by omega)) (q[0]'(by omega)) →
      ∃ p : List V, IsHamPath G ([b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset) p := by
    intro pre q hp_len hq_len hpre hq hcp hcq hbridge
    have hperm : (pre ++ q).Perm [b₁, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅] := hpre.append hq
    exact ⟨pre ++ q, hperm.nodup_iff.mpr hall_nd,
      fun v => by simp only [List.mem_toFinset, hperm.mem_iff],
      append_adj G hp_len hq_len hcp hcq hbridge⟩
  have hperm_rev : [b₃, a₂, b₂, a₁, b₁].Perm [b₁, a₁, b₂, a₂, b₃] := by
    simpa using List.reverse_perm [b₁, a₁, b₂, a₂, b₃]
  have hperm_rot : [a₄, b₅, a₃, b₄].Perm [a₃, b₄, a₄, b₅] := by
    have h : ([a₃, b₄] ++ [a₄, b₅]).Perm ([a₄, b₅] ++ [a₃, b₄]) := List.perm_append_comm
    exact h.symm
  have hperm_swap : [b₁, a₁, b₃, a₂, b₂].Perm [b₁, a₁, b₂, a₂, b₃] := by
    apply List.Perm.cons b₁
    apply List.Perm.cons a₁
    have h1 : [b₃, a₂, b₂].Perm [a₂, b₃, b₂] := List.Perm.swap _ _ _
    have h2 : [a₂, b₃, b₂].Perm [a₂, b₂, b₃] := List.Perm.cons a₂ (List.Perm.swap _ _ _)
    have h3 : [a₂, b₂, b₃].Perm [b₂, a₂, b₃] := List.Perm.swap _ _ _
    exact (h1.trans h2).trans h3
  by_cases h13 : G.Adj b₁ a₃
  · exact hmk [b₃, a₂, b₂, a₁, b₁] [a₃, b₄, a₄, b₅] (by simp) (by simp)
      hperm_rev (List.Perm.refl _)
      (adj_chain_5 G hp4.symm hp3.symm hp2.symm hp1.symm)
      (adj_chain_4 G hc1 hc2 hc3) h13
  by_cases h14 : G.Adj b₁ a₄
  · exact hmk [b₃, a₂, b₂, a₁, b₁] [a₄, b₅, a₃, b₄] (by simp) (by simp)
      hperm_rev hperm_rot
      (adj_chain_5 G hp4.symm hp3.symm hp2.symm hp1.symm)
      (adj_chain_4 G hc3 hc4 hc1) h14
  by_cases h33 : G.Adj b₃ a₃
  · exact hmk [b₁, a₁, b₂, a₂, b₃] [a₃, b₄, a₄, b₅] (by simp) (by simp)
      (List.Perm.refl _) (List.Perm.refl _)
      (adj_chain_5 G hp1 hp2 hp3 hp4)
      (adj_chain_4 G hc1 hc2 hc3) h33
  by_cases h34 : G.Adj b₃ a₄
  · exact hmk [b₁, a₁, b₂, a₂, b₃] [a₄, b₅, a₃, b₄] (by simp) (by simp)
      (List.Perm.refl _) hperm_rot
      (adj_chain_5 G hp1 hp2 hp3 hp4)
      (adj_chain_4 G hc3 hc4 hc1) h34
  have hb₃a₁ : G.Adj b₃ a₁ := by
    rcases hb₃_deg2 with h | h | h
    · exact h
    · exact (h33 h).elim
    · exact (h34 h).elim
  have hb₂_hit : G.Adj b₂ a₃ ∨ G.Adj b₂ a₄ := by
    rcases hhall3 with (h | h) | h | (h | h)
    · exact (h13 h).elim
    · exact (h14 h).elim
    · exact h
    · exact (h33 h).elim
    · exact (h34 h).elim
  rcases hb₂_hit with h23 | h24
  · exact hmk [b₁, a₁, b₃, a₂, b₂] [a₃, b₄, a₄, b₅] (by simp) (by simp)
      hperm_swap (List.Perm.refl _)
      (adj_chain_5 G hp1 hb₃a₁.symm hp4.symm hp3.symm)
      (adj_chain_4 G hc1 hc2 hc3) h23
  · exact hmk [b₁, a₁, b₃, a₂, b₂] [a₄, b₅, a₃, b₄] (by simp) (by simp)
      hperm_swap hperm_rot
      (adj_chain_5 G hp1 hb₃a₁.symm hp4.symm hp3.symm)
      (adj_chain_4 G hc3 hc4 hc1) h24

theorem k45_two_disjoint_matchings_imply_ham_path [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V}
    (hdisj : Disjoint A B)
    (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    (hhall_B3 : ∀ T ⊆ B, T.card = 3 → 3 ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card)
    {b₀ b_end : V} (hb₀ : b₀ ∈ B) (hb_end : b_end ∈ B) (hb_ne : b₀ ≠ b_end)
    {m₂ m₁ : V → V}
    (hm₂_bij : Set.BijOn m₂ (B.erase b_end : Set V) (A : Set V))
    (hm₁_bij : Set.BijOn m₁ (A : Set V) (B.erase b₀ : Set V))
    (hm₂_adj : ∀ b ∈ B.erase b_end, G.Adj b (m₂ b))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    (hm_disj : ∀ b ∈ B.erase b_end, m₁ (m₂ b) ≠ b) :
    ∃ p : List V, IsHamPath G (A ∪ B) p := by

  let a₁ := m₂ b₀
  have hb₀_er : b₀ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨hb_ne, hb₀⟩
  have ha₁A : a₁ ∈ A := hm₂_bij.1 hb₀_er
  have he1 : G.Adj b₀ a₁ := hm₂_adj b₀ hb₀_er
  let b₂ := m₁ a₁
  have hb₂_er0 : b₂ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₂B : b₂ ∈ B := Finset.mem_of_mem_erase hb₂_er0
  have hb₂_ne0 : b₂ ≠ b₀ := (Finset.mem_erase.mp hb₂_er0).1
  have he2 : G.Adj a₁ b₂ := hm₁_adj a₁ ha₁A
  have hdisj_ab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b := fun a ha b hb h =>
    Finset.disjoint_left.mp hdisj ha (h ▸ hb)

  have hex_other : ∀ b ∈ B, ∀ x ∈ A, ∃ y ∈ A, y ≠ x ∧ G.Adj b y := by
    intro b hb x hx
    have h2 : 2 ≤ (A.filter (fun a => G.Adj a b)).card := hdeg_B b hb
    have her : 1 ≤ ((A.filter (fun a => G.Adj a b)).erase x).card := by
      have := Finset.pred_card_le_card_erase (s := A.filter (fun a => G.Adj a b)) (a := x)
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((A.filter (fun a => G.Adj a b)).erase x).card)
    have hynx : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyf := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy)
    exact ⟨y, hyf.1, hynx, hyf.2.symm⟩

  by_cases h2end : b₂ = b_end
  · have hA_rem_card : (A.erase a₁).card = 3 := by
      rw [Finset.card_erase_of_mem ha₁A, hA_card]
    obtain ⟨a₂, ha₂_er⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₁).card)
    have ha₂A : a₂ ∈ A := Finset.mem_of_mem_erase ha₂_er
    have ha₂_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_er).1
    let b₃ := m₁ a₂
    have hb₃_er0 : b₃ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
    have hb₃B : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er0
    have hb₃_ne0 : b₃ ≠ b₀ := (Finset.mem_erase.mp hb₃_er0).1
    have hb₃_ne2 : b₃ ≠ b₂ := fun h => ha₂_ne1 (hm₁_bij.2.1 ha₂A ha₁A h)
    have hb₃_er_end : b₃ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h2end ▸ hb₃_ne2, hb₃B⟩
    let a₃ := m₂ b₃
    have ha₃A : a₃ ∈ A := hm₂_bij.1 hb₃_er_end
    have ha₃_ne1 : a₃ ≠ a₁ := fun h => hb₃_ne0 (hm₂_bij.2.1 hb₃_er_end hb₀_er h)
    have ha₃_ne2 : a₃ ≠ a₂ := fun h => hm_disj b₃ hb₃_er_end (by change m₁ a₃ = b₃; rw [h])
    let b₄ := m₁ a₃
    have hb₄_er0 : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
    have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er0
    have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er0).1
    have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₃_ne1 (hm₁_bij.2.1 ha₃A ha₁A h)
    have hb₄_ne3 : b₄ ≠ b₃ := fun h => ha₃_ne2 (hm₁_bij.2.1 ha₃A ha₂A h)
    have hb₄_er_end : b₄ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h2end ▸ hb₄_ne2, hb₄B⟩
    let a₄ := m₂ b₄
    have ha₄A : a₄ ∈ A := hm₂_bij.1 hb₄_er_end
    have ha₄_ne1 : a₄ ≠ a₁ := fun h => hb₄_ne0 (hm₂_bij.2.1 hb₄_er_end hb₀_er h)
    have ha₄_ne3 : a₄ ≠ a₃ := fun h => hb₄_ne3 (hm₂_bij.2.1 hb₄_er_end hb₃_er_end h)

    have ha₄_ne2 : a₄ ≠ a₂ := by
      intro h_eq

      have hcard4 : ({b₀, b₂, b₃, b₄} : Finset V).card ≤ 4 := Finset.card_le_four
      have hsub4 : ({b₀, b₂, b₃, b₄} : Finset V) ⊂ B := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, fun heq => by
          have := congrArg Finset.card heq; omega⟩
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      obtain ⟨b₅, hb₅B, hb₅_not⟩ := Finset.exists_of_ssubset hsub4
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₅_not
      have hb₅_er_end : b₅ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h2end ▸ hb₅_not.2.1, hb₅B⟩
      let a₅ := m₂ b₅
      have ha₅A : a₅ ∈ A := hm₂_bij.1 hb₅_er_end
      have ha₅_ne1 : a₅ ≠ a₁ := fun h => hb₅_not.1 (hm₂_bij.2.1 hb₅_er_end hb₀_er h)
      have ha₅_ne2 : a₅ ≠ a₂ := fun h => hb₅_not.2.2.2 (hm₂_bij.2.1 hb₅_er_end hb₄_er_end (h.trans h_eq.symm))
      have ha₅_ne3 : a₅ ≠ a₃ := fun h => hb₅_not.2.2.1 (hm₂_bij.2.1 hb₅_er_end hb₃_er_end h)
      have hb₅_m1 : m₁ a₅ ∈ B.erase b₀ := hm₁_bij.1 ha₅A
      have hm1_ne2 : m₁ a₅ ≠ b₂ := fun h => ha₅_ne1 (hm₁_bij.2.1 ha₅A ha₁A h)
      have hm1_ne3 : m₁ a₅ ≠ b₃ := fun h => ha₅_ne2 (hm₁_bij.2.1 ha₅A ha₂A h)
      have hm1_ne4 : m₁ a₅ ≠ b₄ := fun h => ha₅_ne3 (hm₁_bij.2.1 ha₅A ha₃A h)
      have hB_eq : B = {b₀, b₂, b₃, b₄, b₅} := by
        have hsub : ({b₀, b₂, b₃, b₄, b₅} : Finset V) ⊆ B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hnd5 : [b₀, b₂, b₃, b₄, b₅].Nodup := by
          simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm, Ne.symm hb₅_not.1,
                hb₃_ne2.symm, hb₄_ne2.symm, Ne.symm hb₅_not.2.1,
                hb₄_ne3.symm, Ne.symm hb₅_not.2.2.1, Ne.symm hb₅_not.2.2.2]
        have hc5 : ({b₀, b₂, b₃, b₄, b₅} : Finset V).card = 5 := by
          simpa using List.toFinset_card_of_nodup hnd5
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hm1_in : m₁ a₅ ∈ ({b₀, b₂, b₃, b₄, b₅} : Finset V) := by
        rw [← hB_eq]; exact Finset.mem_of_mem_erase hb₅_m1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1_in
      rcases hm1_in with h | h | h | h | h
      · exact (Finset.mem_erase.mp hb₅_m1).1 h
      · exact hm1_ne2 h
      · exact hm1_ne3 h
      · exact hm1_ne4 h
      · exact hm_disj b₅ hb₅_er_end h

    let b₅ := m₁ a₄
    have hb₅_er0 : b₅ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
    have hb₅B : b₅ ∈ B := Finset.mem_of_mem_erase hb₅_er0
    have hb₅_ne0 : b₅ ≠ b₀ := (Finset.mem_erase.mp hb₅_er0).1
    have hb₅_ne2 : b₅ ≠ b₂ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
    have hb₅_ne3 : b₅ ≠ b₃ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
    have hb₅_ne4 : b₅ ≠ b₄ := fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h)
    have hb₅_er_end : b₅ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h2end ▸ hb₅_ne2, hb₅B⟩
    have hm₂_b₅ : m₂ b₅ = a₂ := by
      have hA_eq : A = {a₁, a₂, a₃, a₄} := by
        have hsub : ({a₁, a₂, a₃, a₄} : Finset V) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hnd4 : [a₁, a₂, a₃, a₄].Nodup := by
          simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm,
                ha₃_ne2.symm, ha₄_ne2.symm, ha₄_ne3.symm]
        have hc4 : ({a₁, a₂, a₃, a₄} : Finset V).card = 4 := by
          simpa using List.toFinset_card_of_nodup hnd4
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hin : m₂ b₅ ∈ ({a₁, a₂, a₃, a₄} : Finset V) := by
        rw [← hA_eq]; exact hm₂_bij.1 hb₅_er_end
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h | h | h | h
      · exact (hb₅_ne0 (hm₂_bij.2.1 hb₅_er_end hb₀_er h)).elim
      · exact h
      · exact (hb₅_ne3 (hm₂_bij.2.1 hb₅_er_end hb₃_er_end h)).elim
      · exact (hb₅_ne4 (hm₂_bij.2.1 hb₅_er_end hb₄_er_end h)).elim
    have hnd9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Nodup := by
      have hndB : [b₀, b₂, b₃, b₄, b₅].Nodup := by
        simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm, hb₅_ne0.symm,
              hb₃_ne2.symm, hb₄_ne2.symm, hb₅_ne2.symm,
              hb₄_ne3.symm, hb₅_ne3.symm, hb₅_ne4.symm]
      have hndA : [a₁, a₂, a₃, a₄].Nodup := by
        simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm,
              ha₃_ne2.symm, ha₄_ne2.symm, ha₄_ne3.symm]
      have hp : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Perm ([a₁, a₂, a₃, a₄] ++ [b₀, b₂, b₃, b₄, b₅]) := by
        simp only [List.perm_iff_count]
        intro v; simp only [List.count_cons, List.count_nil, List.count_append]; omega
      exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hndA, hndB, fun a ha b hb => hdisj_ab a
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> assumption) b
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption)⟩)
    have hset_eq : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset = A ∪ B := by
      have hsub : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset ⊆ A ∪ B := by
        intro x hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ hb₀
        · exact Finset.mem_union_left _ ha₁A
        · exact Finset.mem_union_right _ hb₂B
        · exact Finset.mem_union_left _ ha₂A
        · exact Finset.mem_union_right _ hb₃B
        · exact Finset.mem_union_left _ ha₃A
        · exact Finset.mem_union_right _ hb₄B
        · exact Finset.mem_union_left _ ha₄A
        · exact Finset.mem_union_right _ hb₅B
      have hcard9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset.card = 9 := by
        simpa using List.toFinset_card_of_nodup hnd9
      have hcardAB : (A ∪ B).card = 9 := by
        rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨y, hyA, hyn1, hby⟩ := hex_other b₀ hb₀ a₁ ha₁A
    have hA_eq : A = {a₁, a₂, a₃, a₄} := by
      have hsub : ({a₁, a₂, a₃, a₄} : Finset V) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hnd4 : [a₁, a₂, a₃, a₄].Nodup := by
        simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm,
              ha₃_ne2.symm, ha₄_ne2.symm, ha₄_ne3.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by
        have : ({a₁, a₂, a₃, a₄} : Finset V).card = 4 := by simpa using List.toFinset_card_of_nodup hnd4
        omega)).symm
    have hhit : G.Adj b₀ a₂ ∨ G.Adj b₀ a₃ ∨ G.Adj b₀ a₄ := by
      rw [hA_eq] at hyA
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
      rcases hyA with rfl | rfl | rfl | rfl
      · exact (hyn1 rfl).elim
      · exact Or.inl hby
      · exact Or.inr (Or.inl hby)
      · exact Or.inr (Or.inr hby)
    rw [← hset_eq]
    exact k45_p3_c6_splice G hnd9 he1 he2
      (hm₁_adj a₂ ha₂A) (hm₂_adj b₃ hb₃_er_end)
      (hm₁_adj a₃ ha₃A) (hm₂_adj b₄ hb₄_er_end)
      (hm₁_adj a₄ ha₄A) (hm₂_b₅ ▸ hm₂_adj b₅ hb₅_er_end) hhit

  · have hb₂_er_end : b₂ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h2end, hb₂B⟩
    let a₂ := m₂ b₂
    have ha₂A : a₂ ∈ A := hm₂_bij.1 hb₂_er_end
    have ha₂_ne1 : a₂ ≠ a₁ := fun h => hb₂_ne0 (hm₂_bij.2.1 hb₂_er_end hb₀_er h)
    have he3 : G.Adj b₂ a₂ := hm₂_adj b₂ hb₂_er_end
    let b₃ := m₁ a₂
    have hb₃_er0 : b₃ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
    have hb₃B : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er0
    have hb₃_ne0 : b₃ ≠ b₀ := (Finset.mem_erase.mp hb₃_er0).1
    have hb₃_ne2 : b₃ ≠ b₂ := fun h => ha₂_ne1 (hm₁_bij.2.1 ha₂A ha₁A h)
    have he4 : G.Adj a₂ b₃ := hm₁_adj a₂ ha₂A

    by_cases h3end : b₃ = b_end
    · have hA_rem_card : ({a₁, a₂} : Finset V).card = 2 := Finset.card_pair ha₂_ne1.symm
      have hA_ssub : ({a₁, a₂} : Finset V) ⊂ A := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption, fun heq => by
          have := congrArg Finset.card heq; omega⟩
      obtain ⟨a₃, ha₃A, ha₃_not⟩ := Finset.exists_of_ssubset hA_ssub
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha₃_not
      let b₄ := m₁ a₃
      have hb₄_er0 : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
      have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er0
      have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er0).1
      have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₃_not.1 (hm₁_bij.2.1 ha₃A ha₁A h)
      have hb₄_ne3 : b₄ ≠ b₃ := fun h => ha₃_not.2 (hm₁_bij.2.1 ha₃A ha₂A h)
      have hb₄_er_end : b₄ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h3end ▸ hb₄_ne3, hb₄B⟩
      let a₄ := m₂ b₄
      have ha₄A : a₄ ∈ A := hm₂_bij.1 hb₄_er_end
      have ha₄_ne1 : a₄ ≠ a₁ := fun h => hb₄_ne0 (hm₂_bij.2.1 hb₄_er_end hb₀_er h)
      have ha₄_ne2 : a₄ ≠ a₂ := fun h => hb₄_ne2 (hm₂_bij.2.1 hb₄_er_end hb₂_er_end h)
      have ha₄_ne3 : a₄ ≠ a₃ := fun h => hm_disj b₄ hb₄_er_end (by change m₁ a₄ = b₄; rw [h])
      let b₅ := m₁ a₄
      have hb₅_er0 : b₅ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
      have hb₅B : b₅ ∈ B := Finset.mem_of_mem_erase hb₅_er0
      have hb₅_ne0 : b₅ ≠ b₀ := (Finset.mem_erase.mp hb₅_er0).1
      have hb₅_ne2 : b₅ ≠ b₂ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
      have hb₅_ne3 : b₅ ≠ b₃ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
      have hb₅_ne4 : b₅ ≠ b₄ := fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h)
      have hb₅_er_end : b₅ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h3end ▸ hb₅_ne3, hb₅B⟩
      have hA_eq : A = {a₁, a₂, a₃, a₄} := by
        have hsub : ({a₁, a₂, a₃, a₄} : Finset V) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
        have hnd4 : [a₁, a₂, a₃, a₄].Nodup := by
          simp [ha₂_ne1.symm, Ne.symm ha₃_not.1, ha₄_ne1.symm,
                Ne.symm ha₃_not.2, ha₄_ne2.symm, ha₄_ne3.symm]
        exact (Finset.eq_of_subset_of_card_le hsub (by
          have : ({a₁, a₂, a₃, a₄} : Finset V).card = 4 := by simpa using List.toFinset_card_of_nodup hnd4
          omega)).symm
      have hm₂_b₅ : m₂ b₅ = a₃ := by
        have hin : m₂ b₅ ∈ ({a₁, a₂, a₃, a₄} : Finset V) := by
          rw [← hA_eq]; exact hm₂_bij.1 hb₅_er_end
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with h | h | h | h
        · exact (hb₅_ne0 (hm₂_bij.2.1 hb₅_er_end hb₀_er h)).elim
        · exact (hb₅_ne2 (hm₂_bij.2.1 hb₅_er_end hb₂_er_end h)).elim
        · exact h
        · exact (hb₅_ne4 (hm₂_bij.2.1 hb₅_er_end hb₄_er_end h)).elim
      have hnd9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Nodup := by
        have hndB : [b₀, b₂, b₃, b₄, b₅].Nodup := by
          simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm, hb₅_ne0.symm,
                hb₃_ne2.symm, hb₄_ne2.symm, hb₅_ne2.symm,
                hb₄_ne3.symm, hb₅_ne3.symm, hb₅_ne4.symm]
        have hndA : [a₁, a₂, a₃, a₄].Nodup := by
          simp [ha₂_ne1.symm, Ne.symm ha₃_not.1, ha₄_ne1.symm,
                Ne.symm ha₃_not.2, ha₄_ne2.symm, ha₄_ne3.symm]
        have hp : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Perm ([a₁, a₂, a₃, a₄] ++ [b₀, b₂, b₃, b₄, b₅]) := by
          simp only [List.perm_iff_count]
          intro v; simp only [List.count_cons, List.count_nil, List.count_append]; omega
        exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hndA, hndB, fun a ha b hb => hdisj_ab a
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl <;> assumption) b
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption)⟩)
      have hset_eq : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset = A ∪ B := by
        have hsub : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset ⊆ A ∪ B := by
          intro x hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ hb₀
          · exact Finset.mem_union_left _ ha₁A
          · exact Finset.mem_union_right _ hb₂B
          · exact Finset.mem_union_left _ ha₂A
          · exact Finset.mem_union_right _ hb₃B
          · exact Finset.mem_union_left _ ha₃A
          · exact Finset.mem_union_right _ hb₄B
          · exact Finset.mem_union_left _ ha₄A
          · exact Finset.mem_union_right _ hb₅B
        have hcard9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset.card = 9 := by
          simpa using List.toFinset_card_of_nodup hnd9
        have hcardAB : (A ∪ B).card = 9 := by
          rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      obtain ⟨y, hyA, hyn2, hby⟩ := hex_other b₃ hb₃B a₂ ha₂A
      have hb₃_deg2 : G.Adj b₃ a₁ ∨ G.Adj b₃ a₃ ∨ G.Adj b₃ a₄ := by
        rw [hA_eq] at hyA; simp only [Finset.mem_insert, Finset.mem_singleton] at hyA
        rcases hyA with rfl | rfl | rfl | rfl
        · exact Or.inl hby
        · exact (hyn2 rfl).elim
        · exact Or.inr (Or.inl hby)
        · exact Or.inr (Or.inr hby)
      have hhall3 : (G.Adj b₀ a₃ ∨ G.Adj b₀ a₄) ∨
                    (G.Adj b₂ a₃ ∨ G.Adj b₂ a₄) ∨
                    (G.Adj b₃ a₃ ∨ G.Adj b₃ a₄) := by
        let T : Finset V := {b₀, b₂, b₃}
        have hT_sub : T ⊆ B := by
          intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hT_card : T.card = 3 := by
          have hnd3 : [b₀, b₂, b₃].Nodup := by simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₃_ne2.symm]
          simpa [T] using List.toFinset_card_of_nodup hnd3
        have h3 := hhall_B3 T hT_sub hT_card
        by_contra hnone
        push Not at hnone
        have hsub2 : A.filter (fun a => ∃ b ∈ T, G.Adj a b) ⊆ {a₁, a₂} := by
          intro a ha
          obtain ⟨haA, b, hbT, hab⟩ := Finset.mem_filter.mp ha
          rw [hA_eq] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA
          simp only [T, Finset.mem_insert, Finset.mem_singleton] at hbT
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases haA with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · rcases hbT with rfl | rfl | rfl
            · exact (hnone.1.1 hab.symm).elim
            · exact (hnone.2.1.1 hab.symm).elim
            · exact (hnone.2.2.1 hab.symm).elim
          · rcases hbT with rfl | rfl | rfl
            · exact (hnone.1.2 hab.symm).elim
            · exact (hnone.2.1.2 hab.symm).elim
            · exact (hnone.2.2.2 hab.symm).elim
        have hle2 := Finset.card_le_card hsub2
        have hp2 : ({a₁, a₂} : Finset V).card = 2 := Finset.card_pair ha₂_ne1.symm
        omega
      rw [← hset_eq]
      exact k45_p5_c4_splice G hnd9 he1 he2 he3 he4
        (hm₁_adj a₃ ha₃A) (hm₂_adj b₄ hb₄_er_end)
        (hm₁_adj a₄ ha₄A) (hm₂_b₅ ▸ hm₂_adj b₅ hb₅_er_end) hb₃_deg2 hhall3

    · have hb₃_er_end : b₃ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h3end, hb₃B⟩
      let a₃ := m₂ b₃
      have ha₃A : a₃ ∈ A := hm₂_bij.1 hb₃_er_end
      have ha₃_ne1 : a₃ ≠ a₁ := fun h => hb₃_ne0 (hm₂_bij.2.1 hb₃_er_end hb₀_er h)
      have ha₃_ne2 : a₃ ≠ a₂ := fun h => hb₃_ne2 (hm₂_bij.2.1 hb₃_er_end hb₂_er_end h)
      let b₄ := m₁ a₃
      have hb₄_er0 : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
      have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er0
      have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er0).1
      have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₃_ne1 (hm₁_bij.2.1 ha₃A ha₁A h)
      have hb₄_ne3 : b₄ ≠ b₃ := fun h => ha₃_ne2 (hm₁_bij.2.1 ha₃A ha₂A h)

      have hb₄_ne_end : b₄ ≠ b_end := by
        intro h4end
        have hsub4 : ({b₀, b₂, b₃, b₄} : Finset V) ⊂ B := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl <;> assumption, fun heq => by
            have := congrArg Finset.card heq
            have := Finset.card_le_four (a := b₀) (b := b₂) (c := b₃) (d := b₄)
            omega⟩
        obtain ⟨b₅, hb₅B, hb₅_not⟩ := Finset.exists_of_ssubset hsub4
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₅_not
        have hb₅_er_end : b₅ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨h4end ▸ hb₅_not.2.2.2, hb₅B⟩
        let a₄ := m₂ b₅
        have ha₄A : a₄ ∈ A := hm₂_bij.1 hb₅_er_end
        have ha₄_ne1 : a₄ ≠ a₁ := fun h => hb₅_not.1 (hm₂_bij.2.1 hb₅_er_end hb₀_er h)
        have ha₄_ne2 : a₄ ≠ a₂ := fun h => hb₅_not.2.1 (hm₂_bij.2.1 hb₅_er_end hb₂_er_end h)
        have ha₄_ne3 : a₄ ≠ a₃ := fun h => hb₅_not.2.2.1 (hm₂_bij.2.1 hb₅_er_end hb₃_er_end h)
        have hm1_er0 : m₁ a₄ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
        have hm1_ne2 : m₁ a₄ ≠ b₂ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
        have hm1_ne3 : m₁ a₄ ≠ b₃ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
        have hm1_ne4 : m₁ a₄ ≠ b₄ := fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h)
        have hB_eq : B = {b₀, b₂, b₃, b₄, b₅} := by
          have hsub : ({b₀, b₂, b₃, b₄, b₅} : Finset V) ⊆ B := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
          have hnd5 : [b₀, b₂, b₃, b₄, b₅].Nodup := by
            simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm, Ne.symm hb₅_not.1,
                  hb₃_ne2.symm, hb₄_ne2.symm, Ne.symm hb₅_not.2.1,
                  hb₄_ne3.symm, Ne.symm hb₅_not.2.2.1, Ne.symm hb₅_not.2.2.2]
          exact (Finset.eq_of_subset_of_card_le hsub (by
            have : ({b₀, b₂, b₃, b₄, b₅} : Finset V).card = 5 := by simpa using List.toFinset_card_of_nodup hnd5
            omega)).symm
        have hin : m₁ a₄ ∈ ({b₀, b₂, b₃, b₄, b₅} : Finset V) := by
          rw [← hB_eq]; exact Finset.mem_of_mem_erase hm1_er0
        simp only [Finset.mem_insert, Finset.mem_singleton] at hin
        rcases hin with h | h | h | h | h
        · exact (Finset.mem_erase.mp hm1_er0).1 h
        · exact hm1_ne2 h
        · exact hm1_ne3 h
        · exact hm1_ne4 h
        · exact hm_disj b₅ hb₅_er_end h
      have hb₄_er_end : b₄ ∈ B.erase b_end := Finset.mem_erase.mpr ⟨hb₄_ne_end, hb₄B⟩
      let a₄ := m₂ b₄
      have ha₄A : a₄ ∈ A := hm₂_bij.1 hb₄_er_end
      have ha₄_ne1 : a₄ ≠ a₁ := fun h => hb₄_ne0 (hm₂_bij.2.1 hb₄_er_end hb₀_er h)
      have ha₄_ne2 : a₄ ≠ a₂ := fun h => hb₄_ne2 (hm₂_bij.2.1 hb₄_er_end hb₂_er_end h)
      have ha₄_ne3 : a₄ ≠ a₃ := fun h => hb₄_ne3 (hm₂_bij.2.1 hb₄_er_end hb₃_er_end h)
      let b₅ := m₁ a₄
      have hb₅_er0 : b₅ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
      have hb₅B : b₅ ∈ B := Finset.mem_of_mem_erase hb₅_er0
      have hb₅_ne0 : b₅ ≠ b₀ := (Finset.mem_erase.mp hb₅_er0).1
      have hb₅_ne2 : b₅ ≠ b₂ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
      have hb₅_ne3 : b₅ ≠ b₃ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
      have hb₅_ne4 : b₅ ≠ b₄ := fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h)
      have hnd9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Nodup := by
        have hndB : [b₀, b₂, b₃, b₄, b₅].Nodup := by
          simp [hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm, hb₅_ne0.symm,
                hb₃_ne2.symm, hb₄_ne2.symm, hb₅_ne2.symm,
                hb₄_ne3.symm, hb₅_ne3.symm, hb₅_ne4.symm]
        have hndA : [a₁, a₂, a₃, a₄].Nodup := by
          simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm,
                ha₃_ne2.symm, ha₄_ne2.symm, ha₄_ne3.symm]
        have hp : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].Perm ([a₁, a₂, a₃, a₄] ++ [b₀, b₂, b₃, b₄, b₅]) := by
          simp only [List.perm_iff_count]
          intro v; simp only [List.count_cons, List.count_nil, List.count_append]; omega
        exact hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hndA, hndB, fun a ha b hb => hdisj_ab a
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
              rcases ha with rfl | rfl | rfl | rfl <;> assumption) b
          (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
              rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption)⟩)
      have hset_eq : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset = A ∪ B := by
        have hsub : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset ⊆ A ∪ B := by
          intro x hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact Finset.mem_union_right _ hb₀
          · exact Finset.mem_union_left _ ha₁A
          · exact Finset.mem_union_right _ hb₂B
          · exact Finset.mem_union_left _ ha₂A
          · exact Finset.mem_union_right _ hb₃B
          · exact Finset.mem_union_left _ ha₃A
          · exact Finset.mem_union_right _ hb₄B
          · exact Finset.mem_union_left _ ha₄A
          · exact Finset.mem_union_right _ hb₅B
        have hcard9 : [b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅].toFinset.card = 9 := by
          simpa using List.toFinset_card_of_nodup hnd9
        have hcardAB : (A ∪ B).card = 9 := by
          rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      refine ⟨[b₀, a₁, b₂, a₂, b₃, a₃, b₄, a₄, b₅], hnd9,
        fun v => by rw [← hset_eq, List.mem_toFinset], ?_⟩
      intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      match j with
      | 0 => exact he1
      | 1 => exact he2
      | 2 => exact he3
      | 3 => exact he4
      | 4 => exact hm₂_adj b₃ hb₃_er_end
      | 5 => exact hm₁_adj a₃ ha₃A
      | 6 => exact hm₂_adj b₄ hb₄_er_end
      | 7 => exact hm₁_adj a₄ ha₄A
      | j + 8 => omega

end ForestCoverBipartiteK45TwoMatchHam

namespace ForestCoverBipartiteK45TwoRegSplice

variable {V : Type*} [DecidableEq V]

theorem k45_c8_plus_b0_ham_path (G : SimpleGraph V)
    {b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V}
    (hnd : [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].Nodup)
    (h01 : G.Adj b₀ a₁)
    (e1 : G.Adj a₁ b₁) (e2 : G.Adj b₁ a₂)
    (e3 : G.Adj a₂ b₂) (e4 : G.Adj b₂ a₃)
    (e5 : G.Adj a₃ b₃) (e6 : G.Adj b₃ a₄)
    (e7 : G.Adj a₄ b₄) :
    ∃ p : List V, p.Nodup ∧
      (∀ v, v ∈ p ↔ v ∈ [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].toFinset) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  refine ⟨[b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄], hnd,
    fun v => by simp, ?_⟩
  intro j hj
  simp only [List.length_cons, List.length_nil] at hj
  match j with
  | 0 => exact h01
  | 1 => exact e1
  | 2 => exact e2
  | 3 => exact e3
  | 4 => exact e4
  | 5 => exact e5
  | 6 => exact e6
  | 7 => exact e7
  | j + 8 => omega

theorem k45_c4_c4_plus_b0_ham_path (G : SimpleGraph V)
    {b₀ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : V}
    (hnd : [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].Nodup)
    (h01 : G.Adj b₀ a₁)
    (c1 : G.Adj a₁ b₁) (c2 : G.Adj b₁ a₂) (c3 : G.Adj a₂ b₂) (c4 : G.Adj b₂ a₁)
    (d1 : G.Adj a₃ b₃) (d2 : G.Adj b₃ a₄) (d3 : G.Adj a₄ b₄) (d4 : G.Adj b₄ a₃)
    (hbridge : (G.Adj b₀ a₃ ∨ G.Adj b₀ a₄) ∨
               (G.Adj b₁ a₃ ∨ G.Adj b₁ a₄) ∨
               (G.Adj b₂ a₃ ∨ G.Adj b₂ a₄)) :
    ∃ p : List V, p.Nodup ∧
      (∀ v, v ∈ p ↔ v ∈ [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].toFinset) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  have mk : ∀ (p : List V),
      p.Perm [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄] →
      (∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj)) →
      ∃ q : List V, q.Nodup ∧
        (∀ v, v ∈ q ↔ v ∈ [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].toFinset) ∧
        ∀ j (hj : j + 1 < q.length), G.Adj (q[j]'(by omega)) (q[j + 1]'hj) := by
    intro p hp hadj
    exact ⟨p, hp.nodup_iff.mpr hnd, fun v => by rw [List.mem_toFinset]; exact hp.mem_iff, hadj⟩
  have perm_tac : ∀ (p : List V),
      (∀ v, p.count v = [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄].count v) →
      p.Perm [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄] :=
    fun p h => List.perm_iff_count.mpr h
  rcases hbridge with (hb | hb) | (hb | hb) | (hb | hb)
  ·
    refine mk [b₂, a₂, b₁, a₁, b₀, a₃, b₃, a₄, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]; omega) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact c3.symm | 1 => exact c2.symm | 2 => exact c1.symm | 3 => exact h01.symm
    | 4 => exact hb | 5 => exact d1 | 6 => exact d2 | 7 => exact d3 | j + 8 => omega
  ·
    refine mk [b₂, a₂, b₁, a₁, b₀, a₄, b₃, a₃, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]; omega) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact c3.symm | 1 => exact c2.symm | 2 => exact c1.symm | 3 => exact h01.symm
    | 4 => exact hb | 5 => exact d2.symm | 6 => exact d1.symm | 7 => exact d4.symm | j + 8 => omega
  ·
    refine mk [b₀, a₁, b₂, a₂, b₁, a₃, b₃, a₄, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]; omega) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact h01 | 1 => exact c4.symm | 2 => exact c3.symm | 3 => exact c2.symm
    | 4 => exact hb | 5 => exact d1 | 6 => exact d2 | 7 => exact d3 | j + 8 => omega
  ·
    refine mk [b₀, a₁, b₂, a₂, b₁, a₄, b₃, a₃, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]; omega) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact h01 | 1 => exact c4.symm | 2 => exact c3.symm | 3 => exact c2.symm
    | 4 => exact hb | 5 => exact d2.symm | 6 => exact d1.symm | 7 => exact d4.symm | j + 8 => omega
  ·
    refine mk [b₀, a₁, b₁, a₂, b₂, a₃, b₃, a₄, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact h01 | 1 => exact c1 | 2 => exact c2 | 3 => exact c3
    | 4 => exact hb | 5 => exact d1 | 6 => exact d2 | 7 => exact d3 | j + 8 => omega
  ·
    refine mk [b₀, a₁, b₁, a₂, b₂, a₄, b₃, a₃, b₄] (perm_tac _ fun v => by
      simp only [List.count_cons, List.count_nil]; omega) ?_
    intro j hj; simp only [List.length_cons, List.length_nil] at hj
    match j with
    | 0 => exact h01 | 1 => exact c1 | 2 => exact c2 | 3 => exact c3
    | 4 => exact hb | 5 => exact d2.symm | 6 => exact d1.symm | 7 => exact d4.symm | j + 8 => omega

theorem k45_two_disjoint_perfect_matchings_imply_ham_path
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_B : ∀ b ∈ B, 1 ≤ (A.filter (fun a => G.Adj a b)).card)
    (hhall_B3 : ∀ T ⊆ B, T.card = 3 → 3 ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card)
    {b₀ : V} (hb₀ : b₀ ∈ B)
    (m₁ m₂ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₂_bij : Set.BijOn m₂ ((B.erase b₀) : Set V) (A : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    (hm₂_adj : ∀ b ∈ B.erase b₀, G.Adj b (m₂ b))
    (hm_disj : ∀ b ∈ B.erase b₀, m₁ (m₂ b) ≠ b) :
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ A ∪ B) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  have hdisj_ab : ∀ a ∈ A, ∀ b ∈ B, a ≠ b :=
    fun a ha b hb h => (Finset.disjoint_left.mp hdisj ha) (h ▸ hb)
  obtain ⟨a₁, ha₁_flt⟩ := Finset.card_pos.mp (by have := hdeg_B b₀ hb₀; omega : 0 < (A.filter (fun a => G.Adj a b₀)).card)
  obtain ⟨ha₁A, h01'⟩ := Finset.mem_filter.mp ha₁_flt
  have h01 : G.Adj b₀ a₁ := h01'.symm
  let b₁ := m₁ a₁
  have hb₁_er : b₁ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₁B : b₁ ∈ B := Finset.mem_of_mem_erase hb₁_er
  have hb₁_ne0 : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).1
  let a₂ := m₂ b₁
  have ha₂A : a₂ ∈ A := hm₂_bij.1 hb₁_er
  have ha₂_ne1 : a₂ ≠ a₁ := fun h => hm_disj b₁ hb₁_er (by change m₁ a₂ = b₁; rw [h])
  let b₂ := m₁ a₂
  have hb₂_er : b₂ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
  have hb₂B : b₂ ∈ B := Finset.mem_of_mem_erase hb₂_er
  have hb₂_ne0 : b₂ ≠ b₀ := (Finset.mem_erase.mp hb₂_er).1
  have hb₂_ne1 : b₂ ≠ b₁ := fun h => ha₂_ne1 (hm₁_bij.2.1 ha₂A ha₁A h)
  let a₃ := m₂ b₂
  have ha₃A : a₃ ∈ A := hm₂_bij.1 hb₂_er
  have ha₃_ne2 : a₃ ≠ a₂ := fun h => hm_disj b₂ hb₂_er (by change m₁ a₃ = b₂; rw [h])

  have mk_nd9 : ∀ {x1 x2 x3 x4 : V} {y0 y1 y2 y3 y4 : V},
      x1 ∈ A → x2 ∈ A → x3 ∈ A → x4 ∈ A →
      y0 ∈ B → y1 ∈ B → y2 ∈ B → y3 ∈ B → y4 ∈ B →
      [x1, x2, x3, x4].Nodup → [y0, y1, y2, y3, y4].Nodup →
      [y0, x1, y1, x2, y2, x3, y3, x4, y4].Nodup ∧
      [y0, x1, y1, x2, y2, x3, y3, x4, y4].toFinset = A ∪ B := by
    intro x1 x2 x3 x4 y0 y1 y2 y3 y4 hx1 hx2 hx3 hx4 hy0 hy1 hy2 hy3 hy4 hndA hndB
    have hp : [y0, x1, y1, x2, y2, x3, y3, x4, y4].Perm ([x1, x2, x3, x4] ++ [y0, y1, y2, y3, y4]) := by
      simp only [List.perm_iff_count]; intro v
      simp only [List.count_cons, List.count_nil, List.count_append]; omega
    have hnd9 : [y0, x1, y1, x2, y2, x3, y3, x4, y4].Nodup :=
      hp.nodup_iff.mpr (List.nodup_append.mpr ⟨hndA, hndB, fun a ha b hb => hdisj_ab a
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
            rcases ha with rfl | rfl | rfl | rfl <;> assumption) b
        (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption)⟩)
    refine ⟨hnd9, ?_⟩
    have hsub : [y0, x1, y1, x2, y2, x3, y3, x4, y4].toFinset ⊆ A ∪ B := by
      intro x hx; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_union_right _ hy0
      · exact Finset.mem_union_left _ hx1
      · exact Finset.mem_union_right _ hy1
      · exact Finset.mem_union_left _ hx2
      · exact Finset.mem_union_right _ hy2
      · exact Finset.mem_union_left _ hx3
      · exact Finset.mem_union_right _ hy3
      · exact Finset.mem_union_left _ hx4
      · exact Finset.mem_union_right _ hy4
    have hcard9 : [y0, x1, y1, x2, y2, x3, y3, x4, y4].toFinset.card = 9 := by
      simpa using List.toFinset_card_of_nodup hnd9
    have hcardAB : (A ∪ B).card = 9 := by
      rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  by_cases h3eq1 : a₃ = a₁
  ·
    have hA_ssub : ({a₁, a₂} : Finset V) ⊂ A :=
      Finset.ssubset_iff_subset_ne.mpr ⟨by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption, fun heq => by
        have := congrArg Finset.card heq
        have := Finset.card_pair ha₂_ne1.symm; omega⟩
    obtain ⟨c₃, hc₃A, hc₃_not⟩ := Finset.exists_of_ssubset hA_ssub
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₃_not
    let d₃ := m₁ c₃
    have hd₃_er : d₃ ∈ B.erase b₀ := hm₁_bij.1 hc₃A
    have hd₃B : d₃ ∈ B := Finset.mem_of_mem_erase hd₃_er
    have hd₃_ne0 : d₃ ≠ b₀ := (Finset.mem_erase.mp hd₃_er).1
    have hd₃_ne1 : d₃ ≠ b₁ := fun h => hc₃_not.1 (hm₁_bij.2.1 hc₃A ha₁A h)
    have hd₃_ne2 : d₃ ≠ b₂ := fun h => hc₃_not.2 (hm₁_bij.2.1 hc₃A ha₂A h)
    let c₄ := m₂ d₃
    have hc₄A : c₄ ∈ A := hm₂_bij.1 hd₃_er
    have hc₄_ne1 : c₄ ≠ a₁ := fun h => hd₃_ne2 (hm₂_bij.2.1 hd₃_er hb₂_er (h.trans h3eq1.symm))
    have hc₄_ne2 : c₄ ≠ a₂ := fun h => hd₃_ne1 (hm₂_bij.2.1 hd₃_er hb₁_er h)
    have hc₄_ne3 : c₄ ≠ c₃ := fun h => hm_disj d₃ hd₃_er (by change m₁ c₄ = d₃; rw [h])
    let d₄ := m₁ c₄
    have hd₄_er : d₄ ∈ B.erase b₀ := hm₁_bij.1 hc₄A
    have hd₄B : d₄ ∈ B := Finset.mem_of_mem_erase hd₄_er
    have hd₄_ne0 : d₄ ≠ b₀ := (Finset.mem_erase.mp hd₄_er).1
    have hd₄_ne1 : d₄ ≠ b₁ := fun h => hc₄_ne1 (hm₁_bij.2.1 hc₄A ha₁A h)
    have hd₄_ne2 : d₄ ≠ b₂ := fun h => hc₄_ne2 (hm₁_bij.2.1 hc₄A ha₂A h)
    have hd₄_ne3 : d₄ ≠ d₃ := fun h => hc₄_ne3 (hm₁_bij.2.1 hc₄A hc₃A h)
    have hndA : [a₁, a₂, c₃, c₄].Nodup := by
      simp [ha₂_ne1.symm, Ne.symm hc₃_not.1, hc₄_ne1.symm,
            Ne.symm hc₃_not.2, hc₄_ne2.symm, hc₄_ne3.symm]
    have hndB : [b₀, b₁, b₂, d₃, d₄].Nodup := by
      simp [hb₁_ne0.symm, hb₂_ne0.symm, hd₃_ne0.symm, hd₄_ne0.symm,
            hb₂_ne1.symm, hd₃_ne1.symm, hd₄_ne1.symm,
            hd₃_ne2.symm, hd₄_ne2.symm, hd₄_ne3.symm]
    have hA_eq : A = {a₁, a₂, c₃, c₄} := by
      have hsub : ({a₁, a₂, c₃, c₄} : Finset V) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({a₁, a₂, c₃, c₄} : Finset V).card = 4 := by
        simpa using List.toFinset_card_of_nodup hndA
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hm₂_d₄ : m₂ d₄ = c₃ := by
      have hin : m₂ d₄ ∈ ({a₁, a₂, c₃, c₄} : Finset V) := by
        rw [← hA_eq]; exact hm₂_bij.1 hd₄_er
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h | h | h | h
      · exact (hd₄_ne2 (hm₂_bij.2.1 hd₄_er hb₂_er (h.trans h3eq1.symm))).elim
      · exact (hd₄_ne1 (hm₂_bij.2.1 hd₄_er hb₁_er h)).elim
      · exact h
      · exact (hd₄_ne3 (hm₂_bij.2.1 hd₄_er hd₃_er h)).elim
    have ⟨hnd9, hset_eq⟩ := mk_nd9 ha₁A ha₂A hc₃A hc₄A hb₀ hb₁B hb₂B hd₃B hd₄B hndA hndB
    have hbridge : (G.Adj b₀ c₃ ∨ G.Adj b₀ c₄) ∨
                   (G.Adj b₁ c₃ ∨ G.Adj b₁ c₄) ∨
                   (G.Adj b₂ c₃ ∨ G.Adj b₂ c₄) := by
      let T : Finset V := {b₀, b₁, b₂}
      have hT_sub : T ⊆ B := by
        intro x hx; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hT_card : T.card = 3 := by
        have hnd3 : [b₀, b₁, b₂].Nodup := by simp [hb₁_ne0.symm, hb₂_ne0.symm, hb₂_ne1.symm]
        simpa [T] using List.toFinset_card_of_nodup hnd3
      have h3 := hhall_B3 T hT_sub hT_card
      by_contra hnone; push Not at hnone
      have hsub2 : A.filter (fun a => ∃ b ∈ T, G.Adj a b) ⊆ {a₁, a₂} := by
        intro a ha
        obtain ⟨haA, b, hbT, hab⟩ := Finset.mem_filter.mp ha
        rw [hA_eq] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hbT
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases haA with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rcases hbT with rfl | rfl | rfl
          · exact (hnone.1.1 hab.symm).elim
          · exact (hnone.2.1.1 hab.symm).elim
          · exact (hnone.2.2.1 hab.symm).elim
        · rcases hbT with rfl | rfl | rfl
          · exact (hnone.1.2 hab.symm).elim
          · exact (hnone.2.1.2 hab.symm).elim
          · exact (hnone.2.2.2 hab.symm).elim
      have hle2 := Finset.card_le_card hsub2
      have hp2 : ({a₁, a₂} : Finset V).card = 2 := Finset.card_pair ha₂_ne1.symm
      omega
    rw [← hset_eq]
    exact k45_c4_c4_plus_b0_ham_path G hnd9 h01
      (hm₁_adj a₁ ha₁A) (hm₂_adj b₁ hb₁_er) (hm₁_adj a₂ ha₂A) (h3eq1 ▸ hm₂_adj b₂ hb₂_er)
      (hm₁_adj c₃ hc₃A) (hm₂_adj d₃ hd₃_er) (hm₁_adj c₄ hc₄A) (hm₂_d₄ ▸ hm₂_adj d₄ hd₄_er)
      hbridge
  ·
    let b₃ := m₁ a₃
    have hb₃_er : b₃ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
    have hb₃B : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er
    have hb₃_ne0 : b₃ ≠ b₀ := (Finset.mem_erase.mp hb₃_er).1
    have hb₃_ne1 : b₃ ≠ b₁ := fun h => h3eq1 (hm₁_bij.2.1 ha₃A ha₁A h)
    have hb₃_ne2 : b₃ ≠ b₂ := fun h => ha₃_ne2 (hm₁_bij.2.1 ha₃A ha₂A h)
    let a₄ := m₂ b₃
    have ha₄A : a₄ ∈ A := hm₂_bij.1 hb₃_er
    have ha₄_ne2 : a₄ ≠ a₂ := fun h => hb₃_ne1 (hm₂_bij.2.1 hb₃_er hb₁_er h)
    have ha₄_ne3 : a₄ ≠ a₃ := fun h => hb₃_ne2 (hm₂_bij.2.1 hb₃_er hb₂_er h)
    have ha₄_ne1 : a₄ ≠ a₁ := by
      intro h_eq

      have hsub4 : ({b₀, b₁, b₂, b₃} : Finset V) ⊂ B :=
        Finset.ssubset_iff_subset_ne.mpr ⟨by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> assumption, fun heq => by
          have := congrArg Finset.card heq
          have := Finset.card_le_four (a := b₀) (b := b₁) (c := b₂) (d := b₃)
          omega⟩
      obtain ⟨b₄, hb₄B, hb₄_not⟩ := Finset.exists_of_ssubset hsub4
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb₄_not
      have hb₄_er : b₄ ∈ B.erase b₀ := Finset.mem_erase.mpr ⟨hb₄_not.1, hb₄B⟩
      let a₄' := m₂ b₄
      have ha₄'A : a₄' ∈ A := hm₂_bij.1 hb₄_er
      have ha₄'_ne1 : a₄' ≠ a₁ := fun h => hb₄_not.2.2.2 (hm₂_bij.2.1 hb₄_er hb₃_er (h.trans h_eq.symm))
      have ha₄'_ne2 : a₄' ≠ a₂ := fun h => hb₄_not.2.1 (hm₂_bij.2.1 hb₄_er hb₁_er h)
      have ha₄'_ne3 : a₄' ≠ a₃ := fun h => hb₄_not.2.2.1 (hm₂_bij.2.1 hb₄_er hb₂_er h)
      have hm1_er : m₁ a₄' ∈ B.erase b₀ := hm₁_bij.1 ha₄'A
      have hnd5 : [b₀, b₁, b₂, b₃, b₄].Nodup := by
        simp [hb₁_ne0.symm, hb₂_ne0.symm, hb₃_ne0.symm, Ne.symm hb₄_not.1,
              hb₂_ne1.symm, hb₃_ne1.symm, Ne.symm hb₄_not.2.1,
              hb₃_ne2.symm, Ne.symm hb₄_not.2.2.1, Ne.symm hb₄_not.2.2.2]
      have hB_eq : B = {b₀, b₁, b₂, b₃, b₄} := by
        have hsub : ({b₀, b₁, b₂, b₃, b₄} : Finset V) ⊆ B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hc5 : ({b₀, b₁, b₂, b₃, b₄} : Finset V).card = 5 := by
          simpa using List.toFinset_card_of_nodup hnd5
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      have hin : m₁ a₄' ∈ ({b₀, b₁, b₂, b₃, b₄} : Finset V) := by
        rw [← hB_eq]; exact Finset.mem_of_mem_erase hm1_er
      simp only [Finset.mem_insert, Finset.mem_singleton] at hin
      rcases hin with h | h | h | h | h
      · exact (Finset.mem_erase.mp hm1_er).1 h
      · exact ha₄'_ne1 (hm₁_bij.2.1 ha₄'A ha₁A h)
      · exact ha₄'_ne2 (hm₁_bij.2.1 ha₄'A ha₂A h)
      · exact ha₄'_ne3 (hm₁_bij.2.1 ha₄'A ha₃A h)
      · exact hm_disj b₄ hb₄_er h
    let b₄ := m₁ a₄
    have hb₄_er : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
    have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er
    have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er).1
    have hb₄_ne1 : b₄ ≠ b₁ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
    have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
    have hb₄_ne3 : b₄ ≠ b₃ := fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h)
    have hndA : [a₁, a₂, a₃, a₄].Nodup := by
      simp [ha₂_ne1.symm, Ne.symm h3eq1, ha₄_ne1.symm,
            ha₃_ne2.symm, ha₄_ne2.symm, ha₄_ne3.symm]
    have hndB : [b₀, b₁, b₂, b₃, b₄].Nodup := by
      simp [hb₁_ne0.symm, hb₂_ne0.symm, hb₃_ne0.symm, hb₄_ne0.symm,
            hb₂_ne1.symm, hb₃_ne1.symm, hb₄_ne1.symm,
            hb₃_ne2.symm, hb₄_ne2.symm, hb₄_ne3.symm]
    have ⟨hnd9, hset_eq⟩ := mk_nd9 ha₁A ha₂A ha₃A ha₄A hb₀ hb₁B hb₂B hb₃B hb₄B hndA hndB
    rw [← hset_eq]
    exact k45_c8_plus_b0_ham_path G hnd9 h01
      (hm₁_adj a₁ ha₁A) (hm₂_adj b₁ hb₁_er)
      (hm₁_adj a₂ ha₂A) (hm₂_adj b₂ hb₂_er)
      (hm₁_adj a₃ ha₃A) (hm₂_adj b₃ hb₃_er)
      (hm₁_adj a₄ ha₄A)

end ForestCoverBipartiteK45TwoRegSplice

namespace ForestCoverBipartiteK45TwoMatchClosure

variable {V : Type*} [DecidableEq V]

theorem k45_matching_with_hall_complement_implies_ham_path
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    (hhall_B3 : ∀ T ⊆ B, T.card = 3 → 3 ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card)
    {b₀ : V} (hb₀ : b₀ ∈ B)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    (hhall_rem : ∀ S ⊆ A, S.card ≤ (B.filter (fun b => ∃ a ∈ S, G.Adj a b ∧ m₁ a ≠ b)).card) :
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ A ∪ B) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  let t : A → Finset V := fun a => B.filter (fun b => G.Adj a.1 b ∧ m₁ a.1 ≠ b)
  have hhall' : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    let S : Finset V := s.image Subtype.val
    have hS_sub : S ⊆ A := by
      intro x hx
      obtain ⟨⟨a, ha⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact ha
    have hS_card : S.card = s.card :=
      Finset.card_image_of_injective s Subtype.val_injective
    have hbiU : s.biUnion t = B.filter (fun b => ∃ a ∈ S, G.Adj a b ∧ m₁ a ≠ b) := by
      ext b
      simp only [Finset.mem_biUnion, Finset.mem_filter, t, S, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨a, ha, hs, hbB, hab, hne⟩
        exact ⟨hbB, a, ⟨a, ha, hs, rfl⟩, hab, hne⟩
      · rintro ⟨hbB, a, ⟨a', ha', hs, rfl⟩, hab, hne⟩
        exact ⟨a', ha', hs, hbB, hab, hne⟩
    rw [hbiU, ← hS_card]
    exact hhall_rem S hS_sub
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall'
  let imgB : Finset V := Finset.univ.image f
  have himg_sub : imgB ⊆ B := by
    intro b hb
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    exact (Finset.mem_filter.mp (hf_mem a)).1
  have himg_card : imgB.card = 4 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe, hA_card]
  have himg_ssub : imgB ⊂ B :=
    Finset.ssubset_iff_subset_ne.mpr ⟨himg_sub, fun heq => by
      have := congrArg Finset.card heq; omega⟩
  obtain ⟨b_end, hb_endB, hb_end_not⟩ := Finset.exists_of_ssubset himg_ssub
  have himg_eq : imgB = B.erase b_end := by
    have hsub : imgB ⊆ B.erase b_end := by
      intro b hb
      exact Finset.mem_erase.mpr ⟨fun heq => hb_end_not (heq ▸ hb), himg_sub hb⟩
    have hc : (B.erase b_end).card = 4 := by
      rw [Finset.card_erase_of_mem hb_endB, hB_card]
    exact Finset.eq_of_subset_of_card_le hsub (by omega)

  have hinv_ex : ∀ b : V, ∃ a : V, (b ∈ B.erase b_end → ∃ ha : a ∈ A, f ⟨a, ha⟩ = b) := by
    intro b
    by_cases hb : b ∈ B.erase b_end
    · rw [← himg_eq] at hb
      obtain ⟨⟨a, ha⟩, _, hfa⟩ := Finset.mem_image.mp hb
      exact ⟨a, fun _ => ⟨ha, hfa⟩⟩
    · exact ⟨b, fun h => (hb h).elim⟩
  classical
  let m₂ : V → V := fun b => Classical.choose (hinv_ex b)
  have hm₂_spec : ∀ b ∈ B.erase b_end, ∃ ha : m₂ b ∈ A, f ⟨m₂ b, ha⟩ = b :=
    fun b hb => Classical.choose_spec (hinv_ex b) hb
  have hm₂_bij : Set.BijOn m₂ ((B.erase b_end) : Set V) (A : Set V) := by
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      exact (hm₂_spec b hb).1
    · intro b₁ hb₁ b₂ hb₂ heq
      obtain ⟨ha₁, hf₁⟩ := hm₂_spec b₁ hb₁
      obtain ⟨ha₂, hf₂⟩ := hm₂_spec b₂ hb₂
      have : f ⟨m₂ b₁, ha₁⟩ = f ⟨m₂ b₂, ha₂⟩ := congrArg f (Subtype.ext heq)
      exact hf₁.symm.trans (this.trans hf₂)
    · intro a ha
      have hfa_er : f ⟨a, ha⟩ ∈ B.erase b_end := by
        rw [← himg_eq]
        exact Finset.mem_image_of_mem f (Finset.mem_univ (⟨a, ha⟩ : A))
      refine ⟨f ⟨a, ha⟩, hfa_er, ?_⟩
      obtain ⟨ha', hf'⟩ := hm₂_spec (f ⟨a, ha⟩) hfa_er
      exact congrArg Subtype.val (hf_inj hf')
  have hm₂_adj : ∀ b ∈ B.erase b_end, G.Adj b (m₂ b) := by
    intro b hb
    obtain ⟨ha, hfb⟩ := hm₂_spec b hb
    have hmem := hf_mem ⟨m₂ b, ha⟩
    rw [hfb] at hmem
    exact (Finset.mem_filter.mp hmem).2.1.symm
  have hm_disj : ∀ b ∈ B.erase b_end, m₁ (m₂ b) ≠ b := by
    intro b hb
    obtain ⟨ha, hfb⟩ := hm₂_spec b hb
    have hmem := hf_mem ⟨m₂ b, ha⟩
    rw [hfb] at hmem
    exact (Finset.mem_filter.mp hmem).2.2
  by_cases hsame : b_end = b₀
  · subst hsame
    exact ForestCoverBipartiteK45TwoRegSplice.k45_two_disjoint_perfect_matchings_imply_ham_path
      G hdisj hA_card hB_card
      (fun b hb => le_trans (by omega : 1 ≤ 2) (hdeg_B b hb))
      hhall_B3 hb₀ m₁ m₂ hm₁_bij hm₂_bij hm₁_adj hm₂_adj hm_disj
  · exact ForestCoverBipartiteK45TwoMatchHam.k45_two_disjoint_matchings_imply_ham_path
      G hdisj hA_card hB_card hdeg_B hhall_B3 hb₀ hb_endB (Ne.symm hsame)
      hm₂_bij hm₁_bij hm₂_adj hm₁_adj hm_disj

end ForestCoverBipartiteK45TwoMatchClosure

namespace ForestCoverBipartiteK45Close

variable {V : Type*} [DecidableEq V]

def resN (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) (m₁ : V → V) (S : Finset V) : Finset V :=
  B.filter (fun b => ∃ a ∈ S, G.Adj a b ∧ m₁ a ≠ b)

def hallRes (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) (m₁ : V → V) : Prop :=
  ∀ S ⊆ A, S.card ≤ (resN G B m₁ S).card

lemma mem_resN (G : SimpleGraph V) [DecidableRel G.Adj] {B : Finset V} {m₁ : V → V}
    {S : Finset V} {a b : V} (hbB : b ∈ B) (haS : a ∈ S) (hab : G.Adj a b) (hne : m₁ a ≠ b) :
    b ∈ resN G B m₁ S :=
  Finset.mem_filter.mpr ⟨hbB, a, haS, hab, hne⟩

lemma resN_card_ge_one (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (m₁ : V → V) {a : V} (ha : a ∈ A) :
    1 ≤ (resN G B m₁ {a}).card := by
  have hsub : (B.filter (fun b => G.Adj a b)).erase (m₁ a) ⊆ resN G B m₁ {a} := by
    intro b hb
    obtain ⟨hne, hb_flt⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb_flt
    exact mem_resN G hbB (Finset.mem_singleton_self a) hab (Ne.symm hne)
  have hle := Finset.card_le_card hsub
  have her := Finset.pred_card_le_card_erase (s := B.filter (fun b => G.Adj a b)) (a := m₁ a)
  have := hdeg_A a ha
  omega

lemma resN_full_card_ge_four (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hB_card : B.card = 5)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    {b₀ : V} (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V)) :
    4 ≤ (resN G B m₁ A).card := by
  have hsub : B ⊆ resN G B m₁ A := by
    intro b hbB
    have h2 := hdeg_B b hbB
    by_cases h_ex : ∃ a ∈ A, G.Adj a b ∧ m₁ a ≠ b
    · exact Finset.mem_filter.mpr ⟨hbB, h_ex⟩
    · push Not at h_ex
      have hflt_card : (A.filter (fun a => G.Adj a b)).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
        obtain ⟨ha₁A, h1⟩ := Finset.mem_filter.mp ha₁
        obtain ⟨ha₂A, h2⟩ := Finset.mem_filter.mp ha₂
        exact hm₁_bij.2.1 ha₁A ha₂A ((h_ex a₁ ha₁A h1).trans (h_ex a₂ ha₂A h2).symm)
      omega
  have := Finset.card_le_card hsub; omega

lemma shift_one_bij {A B : Finset V} {b₀ a₁ : V} (hb₀ : b₀ ∈ B) (ha₁A : a₁ ∈ A)
    {m₁ : V → V} (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V)) :
    Set.BijOn (Function.update m₁ a₁ b₀) (A : Set V) ((B.erase (m₁ a₁)) : Set V) := by
  have hb₁_er : m₁ a₁ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₁_ne0 : m₁ a₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).1
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    by_cases h : a = a₁
    · subst h; simp only [Function.update_self, Finset.mem_coe, Finset.mem_erase]
      exact ⟨hb₁_ne0.symm, hb₀⟩
    · simp only [Function.update_of_ne h, Finset.mem_coe, Finset.mem_erase]
      have hma := Finset.mem_erase.mp (hm₁_bij.1 ha)
      exact ⟨fun heq => h (hm₁_bij.2.1 ha ha₁A heq), hma.2⟩
  · intro x hx y hy heq
    by_cases h1 : x = a₁ <;> by_cases h2 : y = a₁
    · exact h1.trans h2.symm
    · simp only [h1, Function.update_self, Function.update_of_ne h2] at heq
      exact ((Finset.mem_erase.mp (hm₁_bij.1 hy)).1 heq.symm).elim
    · simp only [h2, Function.update_self, Function.update_of_ne h1] at heq
      exact ((Finset.mem_erase.mp (hm₁_bij.1 hx)).1 heq).elim
    · simp only [Function.update_of_ne h1, Function.update_of_ne h2] at heq
      exact hm₁_bij.2.1 hx hy heq
  · intro b hb
    obtain ⟨hne1, hbB⟩ := Finset.mem_erase.mp hb
    by_cases h0 : b = b₀
    · subst h0
      exact ⟨a₁, ha₁A, Function.update_self a₁ b m₁⟩
    · obtain ⟨a, haA, hma⟩ := hm₁_bij.2.2 (Finset.mem_erase.mpr ⟨h0, hbB⟩)
      have ha_ne : a ≠ a₁ := fun heq => hne1 (hma.symm.trans (congrArg m₁ heq))
      exact ⟨a, haA, by simp [Function.update_of_ne ha_ne, hma]⟩

lemma shift_two_bij {A B : Finset V} {b₀ a₁ astar : V}
    (hb₀ : b₀ ∈ B) (ha₁A : a₁ ∈ A) (hastarA : astar ∈ A) (hne : a₁ ≠ astar)
    {m₁ : V → V} (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V)) :
    let m' := Function.update (Function.update m₁ astar b₀) a₁ (m₁ astar)
    Set.BijOn m' (A : Set V) ((B.erase (m₁ a₁)) : Set V) := by
  intro m'
  have hm1_bij' := shift_one_bij hb₀ hastarA hm₁_bij
  have hbm := hm₁_bij.1 hastarA
  have hres := shift_one_bij (Finset.mem_of_mem_erase hbm) ha₁A hm1_bij'
  have hval : Function.update m₁ astar b₀ a₁ = m₁ a₁ := Function.update_of_ne hne _ _
  rw [hval] at hres
  exact hres

lemma adj_of_resN_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    {m₁ : V → V} {a₁ a₂ bstar : V} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A)
    (hres : resN G B m₁ {a₁, a₂} = {bstar}) :
    G.Adj a₁ bstar ∧ G.Adj a₂ bstar := by
  have go : ∀ a ∈ ({a₁, a₂} : Finset V), a ∈ A → G.Adj a bstar := by
    intro a haS haA
    have h2 := hdeg_A a haA
    have hne : ((B.filter (fun b => G.Adj a b)).erase (m₁ a)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.pred_card_le_card_erase (s := B.filter (fun b => G.Adj a b)) (a := m₁ a)
      omega
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hbn, hb_flt⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb_flt
    have hmem : b ∈ resN G B m₁ {a₁, a₂} := mem_resN G hbB haS hab (Ne.symm hbn)
    rw [hres, Finset.mem_singleton] at hmem
    rwa [← hmem]
  exact ⟨go a₁ (by simp) ha₁A, go a₂ (by simp) ha₂A⟩

lemma decompose_four {A : Finset V} (hA_card : A.card = 4)
    {a₁ a₂ : V} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (ha₁₂ : a₁ ≠ a₂) :
    ∃ a₃ a₄ : V,
      a₃ ∈ A ∧ a₄ ∈ A ∧ a₃ ≠ a₄ ∧
      a₃ ≠ a₁ ∧ a₃ ≠ a₂ ∧ a₄ ≠ a₁ ∧ a₄ ≠ a₂ ∧
      A = {a₁, a₂, a₃, a₄} := by
  have hrem_card : ((A.erase a₁).erase a₂).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha₁₂.symm, ha₂A⟩),
        Finset.card_erase_of_mem ha₁A, hA_card]
  obtain ⟨a₃, a₄, ha₃₄, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
  have ha₃_mem : a₃ ∈ (A.erase a₁).erase a₂ := hrem_eq ▸ Finset.mem_insert_self a₃ {a₄}
  have ha₄_mem : a₄ ∈ (A.erase a₁).erase a₂ := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₄)
  have ha₃_ne2 : a₃ ≠ a₂ := (Finset.mem_erase.mp ha₃_mem).1
  have ha₃_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₃_mem).2).1
  have ha₃A : a₃ ∈ A := Finset.mem_of_mem_erase (Finset.mem_erase.mp ha₃_mem).2
  have ha₄_ne2 : a₄ ≠ a₂ := (Finset.mem_erase.mp ha₄_mem).1
  have ha₄_ne1 : a₄ ≠ a₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha₄_mem).2).1
  have ha₄A : a₄ ∈ A := Finset.mem_of_mem_erase (Finset.mem_erase.mp ha₄_mem).2
  refine ⟨a₃, a₄, ha₃A, ha₄A, ha₃₄, ha₃_ne1, ha₃_ne2, ha₄_ne1, ha₄_ne2, ?_⟩
  ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = a₁
    · exact Or.inl h1
    · by_cases h2 : x = a₂
      · exact Or.inr (Or.inl h2)
      · have hx' : x ∈ (A.erase a₁).erase a₂ :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hx⟩⟩
        rw [hrem_eq] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
        rcases hx' with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;> assumption

lemma hallRes_of_four_distinct_witnesses (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {m' : V → V}
    {a₁ a₂ a₃ a₄ w₁ w₂ w₃ w₄ : V}
    (hA_eq : A = {a₁, a₂, a₃, a₄})
    (hndA : [a₁, a₂, a₃, a₄].Nodup)
    (hw1 : w₁ ∈ resN G B m' {a₁})
    (hw2 : w₂ ∈ resN G B m' {a₂})
    (hw3 : w₃ ∈ resN G B m' {a₃})
    (hw4 : w₄ ∈ resN G B m' {a₄})
    (hnd : [w₁, w₂, w₃, w₄].Nodup) :
    hallRes G A B m' := by
  intro S hS_sub
  let g : V → V := fun a =>
    if a = a₁ then w₁ else if a = a₂ then w₂ else if a = a₃ then w₃ else w₄
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
             List.nodup_nil, and_true] at hndA hnd
  have hg1 : g a₁ = w₁ := by simp [g]
  have hg2 : g a₂ = w₂ := by simp [g, Ne.symm hndA.1.1]
  have hg3 : g a₃ = w₃ := by simp [g, Ne.symm hndA.1.2.1, Ne.symm hndA.2.1.1]
  have hg4 : g a₄ = w₄ := by simp [g, Ne.symm hndA.1.2.2, Ne.symm hndA.2.1.2, Ne.symm hndA.2.2.1]
  have hmem_s : ∀ {x y : V}, y ∈ resN G B m' {x} → x ∈ S → y ∈ resN G B m' S := by
    intro x y hy hxS
    obtain ⟨hbB, a', ha', hab, hne⟩ := Finset.mem_filter.mp hy
    rw [Finset.mem_singleton] at ha'; subst ha'
    exact mem_resN G hbB hxS hab hne
  have hsub : S.image g ⊆ resN G B m' S := by
    intro b hb
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp hb
    have haA := hS_sub haS
    rw [hA_eq] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA
    rcases haA with rfl | rfl | rfl | rfl
    · rw [hg1]; exact hmem_s hw1 haS
    · rw [hg2]; exact hmem_s hw2 haS
    · rw [hg3]; exact hmem_s hw3 haS
    · rw [hg4]; exact hmem_s hw4 haS
  have hcard_img : (S.image g).card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro x hx y hy heq
    have hxA := hS_sub hx; have hyA := hS_sub hy
    rw [hA_eq] at hxA hyA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxA hyA
    have h12 : w₁ ≠ w₂ := hnd.1.1
    have h13 : w₁ ≠ w₃ := hnd.1.2.1
    have h14 : w₁ ≠ w₄ := hnd.1.2.2
    have h23 : w₂ ≠ w₃ := hnd.2.1.1
    have h24 : w₂ ≠ w₄ := hnd.2.1.2
    have h34 : w₃ ≠ w₄ := hnd.2.2.1
    rcases hxA with rfl | rfl | rfl | rfl <;> rcases hyA with rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (rw [hg1, hg2] at heq; exact (h12 heq).elim)
      | (rw [hg1, hg3] at heq; exact (h13 heq).elim)
      | (rw [hg1, hg4] at heq; exact (h14 heq).elim)
      | (rw [hg2, hg1] at heq; exact (h12 heq.symm).elim)
      | (rw [hg2, hg3] at heq; exact (h23 heq).elim)
      | (rw [hg2, hg4] at heq; exact (h24 heq).elim)
      | (rw [hg3, hg1] at heq; exact (h13 heq.symm).elim)
      | (rw [hg3, hg2] at heq; exact (h23 heq.symm).elim)
      | (rw [hg3, hg4] at heq; exact (h34 heq).elim)
      | (rw [hg4, hg1] at heq; exact (h14 heq.symm).elim)
      | (rw [hg4, hg2] at heq; exact (h24 heq.symm).elim)
      | (rw [hg4, hg3] at heq; exact (h34 heq.symm).elim)
  calc S.card = (S.image g).card := hcard_img.symm
    _ ≤ (resN G B m' S).card := Finset.card_le_card hsub

lemma k45_repair_1a (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA_card : A.card = 4)
    (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    {b₀ : V} (hb₀B : b₀ ∈ B)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    {a₁ a₂ : V} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (ha₁₂ : a₁ ≠ a₂)
    (hres : resN G B m₁ {a₁, a₂} = {b₀}) :
    hallRes G A B (Function.update m₁ a₁ b₀) := by
  let m' := Function.update m₁ a₁ b₀
  have ⟨_, h20⟩ := adj_of_resN_singleton G hdeg_A ha₁A ha₂A hres
  obtain ⟨a₃, a₄, ha₃A, ha₄A, ha₃₄, ha₃_ne1, ha₃_ne2, ha₄_ne1, ha₄_ne2, hA_eq⟩ :=
    decompose_four hA_card ha₁A ha₂A ha₁₂
  let b₁ := m₁ a₁; let b₂ := m₁ a₂; let b₃ := m₁ a₃; let b₄ := m₁ a₄
  have hb₁_er : b₁ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₂_er : b₂ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
  have hb₃_er : b₃ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
  have hb₄_er : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
  have hb₁B : b₁ ∈ B := Finset.mem_of_mem_erase hb₁_er
  have hb₃B : b₃ ∈ B := Finset.mem_of_mem_erase hb₃_er
  have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er
  have hb₁_ne0 : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).1
  have hb₂_ne0 : b₂ ≠ b₀ := (Finset.mem_erase.mp hb₂_er).1
  have hb₃_ne0 : b₃ ≠ b₀ := (Finset.mem_erase.mp hb₃_er).1
  have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er).1
  have hb₃_ne1 : b₃ ≠ b₁ := fun h => ha₃_ne1 (hm₁_bij.2.1 ha₃A ha₁A h)
  have hb₃_ne2 : b₃ ≠ b₂ := fun h => ha₃_ne2 (hm₁_bij.2.1 ha₃A ha₂A h)
  have hb₄_ne1 : b₄ ≠ b₁ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
  have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)
  have hb₄_ne3 : b₄ ≠ b₃ := fun h => ha₃₄.symm (hm₁_bij.2.1 ha₄A ha₃A h)
  have hno_adj : ∀ {a b : V}, a ∈ ({a₁, a₂} : Finset V) → b ∈ B → m₁ a ≠ b → b ≠ b₀ → ¬G.Adj a b := by
    intro a b ha hb hne hne0 hab
    have hmem : b ∈ resN G B m₁ {a₁, a₂} := mem_resN G hb ha hab hne
    rw [hres, Finset.mem_singleton] at hmem
    exact hne0 hmem
  have h43 : G.Adj a₄ b₃ := by
    have h2 := hdeg_B b₃ hb₃B; by_contra hn
    have hsub1 : A.filter (fun a => G.Adj a b₃) ⊆ {a₃} := by
      intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
      rw [hA_eq] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA ⊢
      rcases haA with rfl | rfl | rfl | rfl
      · exact (hno_adj (by simp) hb₃B hb₃_ne1.symm hb₃_ne0 hab).elim
      · exact (hno_adj (by simp) hb₃B hb₃_ne2.symm hb₃_ne0 hab).elim
      · rfl
      · exact (hn hab).elim
    have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
  have h34 : G.Adj a₃ b₄ := by
    have h2 := hdeg_B b₄ hb₄B; by_contra hn
    have hsub1 : A.filter (fun a => G.Adj a b₄) ⊆ {a₄} := by
      intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
      rw [hA_eq] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA ⊢
      rcases haA with rfl | rfl | rfl | rfl
      · exact (hno_adj (by simp) hb₄B hb₄_ne1.symm hb₄_ne0 hab).elim
      · exact (hno_adj (by simp) hb₄B hb₄_ne2.symm hb₄_ne0 hab).elim
      · exact (hn hab).elim
      · rfl
    have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
  refine hallRes_of_four_distinct_witnesses G hA_eq
    (by simp [ha₁₂, ha₃_ne1.symm, ha₄_ne1.symm, ha₃_ne2.symm, ha₄_ne2.symm, ha₃₄])
    (w₁ := b₁) (w₂ := b₀) (w₃ := b₄) (w₄ := b₃)
    (mem_resN G hb₁B (by simp) (hm₁_adj a₁ ha₁A) (by simp [hb₁_ne0.symm]))
    (mem_resN G hb₀B (by simp) h20 (by simp [Function.update_of_ne ha₁₂.symm, b₂, hb₂_ne0]))
    (mem_resN G hb₄B (by simp) h34 (by simp [Function.update_of_ne ha₃_ne1, b₃, hb₄_ne3.symm]))
    (mem_resN G hb₃B (by simp) h43 (by simp [Function.update_of_ne ha₄_ne1, b₄, hb₄_ne3]))
    (by simp [hb₁_ne0, hb₄_ne1.symm, hb₃_ne1.symm, hb₄_ne0.symm, hb₃_ne0.symm, hb₄_ne3])

lemma k45_repair_1b (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA_card : A.card = 4)
    (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    {b₀ bstar : V} (hb₀B : b₀ ∈ B) (hbstarB : bstar ∈ B) (hbstar_ne0 : bstar ≠ b₀)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    {a₁ a₂ : V} (ha₁A : a₁ ∈ A) (ha₂A : a₂ ∈ A) (ha₁₂ : a₁ ≠ a₂)
    (hres : resN G B m₁ {a₁, a₂} = {bstar}) :
    let astar := Classical.choose (hm₁_bij.2.2 (Finset.mem_erase.mpr ⟨hbstar_ne0, hbstarB⟩))
    hallRes G A B (Function.update (Function.update m₁ astar b₀) a₁ bstar) ∧
    astar ∈ A ∧ m₁ astar = bstar ∧ a₁ ≠ astar ∧ G.Adj astar b₀ := by
  intro astar
  have hastar_spec := Classical.choose_spec (hm₁_bij.2.2 (Finset.mem_erase.mpr ⟨hbstar_ne0, hbstarB⟩))
  have hastarA : astar ∈ A := hastar_spec.1
  have hm_astar : m₁ astar = bstar := hastar_spec.2
  have ⟨_, h2star⟩ := adj_of_resN_singleton G hdeg_A ha₁A ha₂A hres
  have hno_adj : ∀ {a b : V}, a ∈ ({a₁, a₂} : Finset V) → b ∈ B → m₁ a ≠ b → b ≠ bstar → ¬G.Adj a b := by
    intro a b ha hb hne hnes hab
    have hmem : b ∈ resN G B m₁ {a₁, a₂} := mem_resN G hb ha hab hne
    rw [hres, Finset.mem_singleton] at hmem
    exact hnes hmem
  have hb₁_er : m₁ a₁ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₂_er : m₁ a₂ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
  have hb₁_ne0 : m₁ a₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).1
  have hb₂_ne0 : m₁ a₂ ≠ b₀ := (Finset.mem_erase.mp hb₂_er).1
  have hb₁_nes : m₁ a₁ ≠ bstar := by
    intro h
    have hne : ((B.filter (fun b => G.Adj a₁ b)).erase (m₁ a₁)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.pred_card_le_card_erase (s := B.filter (fun b => G.Adj a₁ b)) (a := m₁ a₁)
      have := hdeg_A a₁ ha₁A; omega
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hbn, hb_flt⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb_flt
    exact hno_adj (by simp) hbB (Ne.symm hbn) (h ▸ hbn) hab
  have hb₂_nes : m₁ a₂ ≠ bstar := by
    intro h
    have hne : ((B.filter (fun b => G.Adj a₂ b)).erase (m₁ a₂)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.pred_card_le_card_erase (s := B.filter (fun b => G.Adj a₂ b)) (a := m₁ a₂)
      have := hdeg_A a₂ ha₂A; omega
    obtain ⟨b, hb⟩ := hne
    obtain ⟨hbn, hb_flt⟩ := Finset.mem_erase.mp hb
    obtain ⟨hbB, hab⟩ := Finset.mem_filter.mp hb_flt
    exact hno_adj (by simp) hbB (Ne.symm hbn) (h ▸ hbn) hab
  have hastar_ne1 : astar ≠ a₁ := fun h => hb₁_nes (h ▸ hm_astar)
  have hastar_ne2 : astar ≠ a₂ := fun h => hb₂_nes (h ▸ hm_astar)
  obtain ⟨a₃, a₄, ha₃A, ha₄A, ha₃₄, ha₃_ne1, ha₃_ne2, ha₄_ne1, ha₄_ne2, hA_eq⟩ :=
    decompose_four hA_card ha₁A ha₂A ha₁₂
  have hwhich : astar = a₃ ∨ astar = a₄ := by
    have h := hastarA; rw [hA_eq] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact (hastar_ne1 h).elim
    · exact (hastar_ne2 h).elim
    · exact Or.inl h
    · exact Or.inr h
  have finish : ∀ {x₃ x₄ : V},
      x₃ ∈ A → x₄ ∈ A → x₃ ≠ x₄ →
      x₃ ≠ a₁ → x₃ ≠ a₂ → x₄ ≠ a₁ → x₄ ≠ a₂ →
      A = {a₁, a₂, x₃, x₄} → x₃ = astar →
      hallRes G A B (Function.update (Function.update m₁ astar b₀) a₁ bstar) ∧ G.Adj astar b₀ := by
    intro x₃ x₄ hx₃A hx₄A hx₃₄ hx₃_ne1 hx₃_ne2 hx₄_ne1 hx₄_ne2 hA_eq' hx3_eq
    subst hx3_eq
    let b₄ := m₁ x₄
    have hb₄_er : b₄ ∈ B.erase b₀ := hm₁_bij.1 hx₄A
    have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er
    have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er).1
    have hb₄_ne1 : b₄ ≠ m₁ a₁ := fun h => hx₄_ne1 (hm₁_bij.2.1 hx₄A ha₁A h)
    have hb₄_ne2 : b₄ ≠ m₁ a₂ := fun h => hx₄_ne2 (hm₁_bij.2.1 hx₄A ha₂A h)
    have hb₄_nes : b₄ ≠ bstar := fun h => hx₃₄.symm (hm₁_bij.2.1 hx₄A hx₃A (h.trans hm_astar.symm))
    have h30 : G.Adj astar b₀ := by
      have h2 := hdeg_B b₀ hb₀B; by_contra hn
      have hsub1 : A.filter (fun a => G.Adj a b₀) ⊆ {x₄} := by
        intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
        rw [hA_eq'] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA ⊢
        rcases haA with rfl | rfl | rfl | rfl
        · exact (hno_adj (by simp) hb₀B hb₁_ne0 hbstar_ne0.symm hab).elim
        · exact (hno_adj (by simp) hb₀B hb₂_ne0 hbstar_ne0.symm hab).elim
        · exact (hn hab).elim
        · rfl
      have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
    have h40 : G.Adj x₄ b₀ := by
      have h2 := hdeg_B b₀ hb₀B; by_contra hn
      have hsub1 : A.filter (fun a => G.Adj a b₀) ⊆ {astar} := by
        intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
        rw [hA_eq'] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA ⊢
        rcases haA with rfl | rfl | rfl | rfl
        · exact (hno_adj (by simp) hb₀B hb₁_ne0 hbstar_ne0.symm hab).elim
        · exact (hno_adj (by simp) hb₀B hb₂_ne0 hbstar_ne0.symm hab).elim
        · rfl
        · exact (hn hab).elim
      have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
    have h34 : G.Adj astar b₄ := by
      have h2 := hdeg_B b₄ hb₄B; by_contra hn
      have hsub1 : A.filter (fun a => G.Adj a b₄) ⊆ {x₄} := by
        intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
        rw [hA_eq'] at haA; simp only [Finset.mem_insert, Finset.mem_singleton] at haA ⊢
        rcases haA with rfl | rfl | rfl | rfl
        · exact (hno_adj (by simp) hb₄B hb₄_ne1.symm hb₄_nes hab).elim
        · exact (hno_adj (by simp) hb₄B hb₄_ne2.symm hb₄_nes hab).elim
        · exact (hn hab).elim
        · rfl
      have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega
    refine ⟨?_, h30⟩
    refine hallRes_of_four_distinct_witnesses G hA_eq'
      (by simp [ha₁₂, hx₃_ne1.symm, hx₄_ne1.symm, hx₃_ne2.symm, hx₄_ne2.symm, hx₃₄])
      (w₁ := m₁ a₁) (w₂ := bstar) (w₃ := b₄) (w₄ := b₀)
      (mem_resN G (Finset.mem_of_mem_erase hb₁_er) (by simp) (hm₁_adj a₁ ha₁A)
        (by simp [hb₁_nes.symm]))
      (mem_resN G hbstarB (by simp) h2star
        (by simp [Function.update_of_ne ha₁₂.symm, Function.update_of_ne hastar_ne2.symm, hb₂_nes]))
      (mem_resN G hb₄B (by simp) h34
        (by simp [Function.update_of_ne hastar_ne1, hb₄_ne0.symm]))
      (mem_resN G hb₀B (by simp) h40
        (by simp [Function.update_of_ne hx₄_ne1, Function.update_of_ne hx₃₄.symm, b₄, hb₄_ne0]))
      (by simp [hb₁_nes, hb₄_ne1.symm, hb₁_ne0, hb₄_nes.symm, hbstar_ne0, hb₄_ne0])
  rcases hwhich with h | h
  · obtain ⟨hH, h30⟩ := finish ha₃A ha₄A ha₃₄ ha₃_ne1 ha₃_ne2 ha₄_ne1 ha₄_ne2 hA_eq h.symm
    exact ⟨hH, hastarA, hm_astar, hastar_ne1.symm, h30⟩
  · have hA_eq' : A = {a₁, a₂, a₄, a₃} := by rw [hA_eq]; ext x; simp [or_comm]
    obtain ⟨hH, h30⟩ := finish ha₄A ha₃A ha₃₄.symm ha₄_ne1 ha₄_ne2 ha₃_ne1 ha₃_ne2 hA_eq' h.symm
    exact ⟨hH, hastarA, hm_astar, hastar_ne1.symm, h30⟩

lemma k45_repair_2a (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    {b₀ : V} (hb₀B : b₀ ∈ B)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a))
    (hno2 : ∀ S ⊆ A, S.card = 2 → 2 ≤ (resN G B m₁ S).card)
    {S : Finset V} (hS_sub : S ⊆ A) (hS_card : S.card = 3)
    (hU_card : (resN G B m₁ S).card = 2) :
    ∃ a₁ ∈ S, G.Adj a₁ b₀ ∧ hallRes G A B (Function.update m₁ a₁ b₀) := by

  have hdiff_card : (A \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hS_sub, hA_card, hS_card]
  obtain ⟨a₄, ha₄_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have ha₄_mem : a₄ ∈ A \ S := ha₄_eq ▸ Finset.mem_singleton_self a₄
  have ha₄A : a₄ ∈ A := (Finset.mem_sdiff.mp ha₄_mem).1
  have ha₄_notS : a₄ ∉ S := (Finset.mem_sdiff.mp ha₄_mem).2
  have hS_eq_er : S = A.erase a₄ := by
    ext x; constructor
    · intro hx; exact Finset.mem_erase.mpr ⟨fun heq => ha₄_notS (heq ▸ hx), hS_sub hx⟩
    · intro hx
      obtain ⟨hne, hxA⟩ := Finset.mem_erase.mp hx
      by_contra hns
      have : x ∈ A \ S := Finset.mem_sdiff.mpr ⟨hxA, hns⟩
      rw [ha₄_eq, Finset.mem_singleton] at this; exact hne this
  let b₄ := m₁ a₄
  have hb₄_er : b₄ ∈ B.erase b₀ := hm₁_bij.1 ha₄A
  have hb₄B : b₄ ∈ B := Finset.mem_of_mem_erase hb₄_er
  have hb₄_ne0 : b₄ ≠ b₀ := (Finset.mem_erase.mp hb₄_er).1

  have hb₀_in_U : b₀ ∈ resN G B m₁ S := by
    have h2 := hdeg_B b₀ hb₀B
    have hne : ((A.filter (fun a => G.Adj a b₀)).erase a₄).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.pred_card_le_card_erase (s := A.filter (fun a => G.Adj a b₀)) (a := a₄)
      omega
    obtain ⟨a, ha⟩ := hne
    obtain ⟨hane, ha_flt⟩ := Finset.mem_erase.mp ha
    obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha_flt
    have haS : a ∈ S := hS_eq_er ▸ Finset.mem_erase.mpr ⟨hane, haA⟩
    exact mem_resN G hb₀B haS hab (Finset.mem_erase.mp (hm₁_bij.1 haA)).1
  have hb₄_in_U : b₄ ∈ resN G B m₁ S := by
    have h2 := hdeg_B b₄ hb₄B
    have hne : ((A.filter (fun a => G.Adj a b₄)).erase a₄).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.pred_card_le_card_erase (s := A.filter (fun a => G.Adj a b₄)) (a := a₄)
      omega
    obtain ⟨a, ha⟩ := hne
    obtain ⟨hane, ha_flt⟩ := Finset.mem_erase.mp ha
    obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha_flt
    have haS : a ∈ S := hS_eq_er ▸ Finset.mem_erase.mpr ⟨hane, haA⟩
    exact mem_resN G hb₄B haS hab (fun heq => hane (hm₁_bij.2.1 haA ha₄A heq))
  have hU_eq : resN G B m₁ S = {b₀, b₄} := by
    have hsub : ({b₀, b₄} : Finset V) ⊆ resN G B m₁ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hpair : ({b₀, b₄} : Finset V).card = 2 := Finset.card_pair hb₄_ne0.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

  obtain ⟨_, a₁, ha₁S, ha₁0, _⟩ := Finset.mem_filter.mp hb₀_in_U
  have ha₁A : a₁ ∈ A := hS_sub ha₁S
  have hS_rem_card : (S.erase a₁).card = 2 := by rw [Finset.card_erase_of_mem ha₁S, hS_card]
  obtain ⟨a₂, a₃, ha₂₃, hS_rem_eq⟩ := Finset.card_eq_two.mp hS_rem_card
  have ha₂_mem : a₂ ∈ S.erase a₁ := hS_rem_eq ▸ Finset.mem_insert_self a₂ {a₃}
  have ha₃_mem : a₃ ∈ S.erase a₁ := hS_rem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₃)
  have ha₂_ne1 : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂_mem).1
  have ha₂S : a₂ ∈ S := Finset.mem_of_mem_erase ha₂_mem
  have ha₂A : a₂ ∈ A := hS_sub ha₂S
  have ha₃_ne1 : a₃ ≠ a₁ := (Finset.mem_erase.mp ha₃_mem).1
  have ha₃S : a₃ ∈ S := Finset.mem_of_mem_erase ha₃_mem
  have ha₃A : a₃ ∈ A := hS_sub ha₃S
  have ha₄_ne1 : a₄ ≠ a₁ := fun h => ha₄_notS (h ▸ ha₁S)
  have ha₄_ne2 : a₄ ≠ a₂ := fun h => ha₄_notS (h ▸ ha₂S)
  have ha₄_ne3 : a₄ ≠ a₃ := fun h => ha₄_notS (h ▸ ha₃S)
  have hA_eq : A = {a₁, a₂, a₃, a₄} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      by_cases h4 : x = a₄
      · exact Or.inr (Or.inr (Or.inr h4))
      · have hxS : x ∈ S := hS_eq_er ▸ Finset.mem_erase.mpr ⟨h4, hx⟩
        by_cases h1 : x = a₁
        · exact Or.inl h1
        · have hx' : x ∈ S.erase a₁ := Finset.mem_erase.mpr ⟨h1, hxS⟩
          rw [hS_rem_eq] at hx'; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  let b₁ := m₁ a₁; let b₂ := m₁ a₂; let b₃ := m₁ a₃
  have hb₁_er : b₁ ∈ B.erase b₀ := hm₁_bij.1 ha₁A
  have hb₂_er : b₂ ∈ B.erase b₀ := hm₁_bij.1 ha₂A
  have hb₃_er : b₃ ∈ B.erase b₀ := hm₁_bij.1 ha₃A
  have hb₁B : b₁ ∈ B := Finset.mem_of_mem_erase hb₁_er
  have hb₂B : b₂ ∈ B := Finset.mem_of_mem_erase hb₂_er
  have hb₁_ne0 : b₁ ≠ b₀ := (Finset.mem_erase.mp hb₁_er).1
  have hb₂_ne0 : b₂ ≠ b₀ := (Finset.mem_erase.mp hb₂_er).1
  have hb₂_ne1 : b₂ ≠ b₁ := fun h => ha₂_ne1 (hm₁_bij.2.1 ha₂A ha₁A h)
  have hb₄_ne1 : b₄ ≠ b₁ := fun h => ha₄_ne1 (hm₁_bij.2.1 ha₄A ha₁A h)
  have hb₄_ne2 : b₄ ≠ b₂ := fun h => ha₄_ne2 (hm₁_bij.2.1 ha₄A ha₂A h)

  have h42 : G.Adj a₄ b₂ := by
    have h2 := hdeg_B b₂ hb₂B; by_contra hn
    have hsub1 : A.filter (fun a => G.Adj a b₂) ⊆ {a₂} := by
      intro a ha; obtain ⟨haA, hab⟩ := Finset.mem_filter.mp ha
      by_cases h4 : a = a₄
      · exact (hn (h4 ▸ hab)).elim
      · have haS : a ∈ S := hS_eq_er ▸ Finset.mem_erase.mpr ⟨h4, haA⟩
        by_contra hne
        have hmem : b₂ ∈ resN G B m₁ S := mem_resN G hb₂B haS hab
          (fun heq => hne (Finset.mem_singleton.mpr (hm₁_bij.2.1 haA ha₂A heq)))
        rw [hU_eq] at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hb₂_ne0 h
        · exact hb₄_ne2 h.symm
    have := Finset.card_le_card hsub1; simp only [Finset.card_singleton] at this; omega

  have h23_sub : resN G B m₁ {a₂, a₃} ⊆ {b₀, b₄} := by
    intro b hb
    obtain ⟨hbB, a, ha, hab, hne⟩ := Finset.mem_filter.mp hb
    have haS : a ∈ S := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    rw [← hU_eq]; exact mem_resN G hbB haS hab hne
  have h23_eq : resN G B m₁ {a₂, a₃} = {b₀, b₄} := by
    have h2 := hno2 {a₂, a₃} (by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption) (Finset.card_pair ha₂₃)
    have hpair : ({b₀, b₄} : Finset V).card = 2 := Finset.card_pair hb₄_ne0.symm
    exact Finset.eq_of_subset_of_card_le h23_sub (by omega)
  have h0_in_23 : b₀ ∈ resN G B m₁ {a₂, a₃} := h23_eq ▸ Finset.mem_insert_self b₀ {b₄}
  have h4_in_23 : b₄ ∈ resN G B m₁ {a₂, a₃} := h23_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₄)
  obtain ⟨_, a0', ha0'_mem, ha0'_adj, _⟩ := Finset.mem_filter.mp h0_in_23
  obtain ⟨_, a4', ha4'_mem, ha4'_adj, _⟩ := Finset.mem_filter.mp h4_in_23
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha0'_mem ha4'_mem
  refine ⟨a₁, ha₁S, ha₁0, ?_⟩
  let m' := Function.update m₁ a₁ b₀
  have h1w : b₁ ∈ resN G B m' {a₁} :=
    mem_resN G hb₁B (by simp) (hm₁_adj a₁ ha₁A) (by simp [m', hb₁_ne0.symm])
  have h4w : b₂ ∈ resN G B m' {a₄} :=
    mem_resN G hb₂B (by simp) h42 (by simp only [m', Function.update_of_ne ha₄_ne1]; exact hb₄_ne2)
  have h2_ne : (resN G B m' {a₂}).Nonempty :=
    Finset.card_pos.mp (by have := resN_card_ge_one G hdeg_A m' ha₂A; omega)
  have h3_ne : (resN G B m' {a₃}).Nonempty :=
    Finset.card_pos.mp (by have := resN_card_ge_one G hdeg_A m' ha₃A; omega)
  have h2_sub : resN G B m' {a₂} ⊆ {b₀, b₄} := by
    intro b hb
    obtain ⟨hbB, a, ha, hab, hne⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_singleton] at ha; subst ha
    rw [← hU_eq]; exact mem_resN G hbB ha₂S hab (by simpa [m', Function.update_of_ne ha₂_ne1] using hne)
  have h3_sub : resN G B m' {a₃} ⊆ {b₀, b₄} := by
    intro b hb
    obtain ⟨hbB, a, ha, hab, hne⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_singleton] at ha; subst ha
    rw [← hU_eq]; exact mem_resN G hbB ha₃S hab (by simpa [m', Function.update_of_ne ha₃_ne1] using hne)

  have hpair_match : (b₀ ∈ resN G B m' {a₂} ∧ b₄ ∈ resN G B m' {a₃}) ∨
                     (b₄ ∈ resN G B m' {a₂} ∧ b₀ ∈ resN G B m' {a₃}) := by
    rcases ha0'_mem with rfl | rfl <;> rcases ha4'_mem with rfl | rfl
    · obtain ⟨w₃, hw₃⟩ := h3_ne
      have hw₃_in := h3_sub hw₃
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₃_in
      rcases hw₃_in with rfl | rfl
      · exact Or.inr ⟨mem_resN G hb₄B (by simp) ha4'_adj
            (by simp [m', Function.update_of_ne ha₂_ne1, b₂, hb₄_ne2.symm]), hw₃⟩
      · exact Or.inl ⟨mem_resN G hb₀B (by simp) ha0'_adj
            (by simp [m', Function.update_of_ne ha₂_ne1, b₂, hb₂_ne0]), hw₃⟩
    · exact Or.inl ⟨mem_resN G hb₀B (by simp) ha0'_adj
          (by simp [m', Function.update_of_ne ha₂_ne1, b₂, hb₂_ne0]),
        mem_resN G hb₄B (by simp) ha4'_adj
          (by simp only [m', Function.update_of_ne ha₃_ne1]; exact fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h.symm))⟩
    · exact Or.inr ⟨mem_resN G hb₄B (by simp) ha4'_adj
          (by simp [m', Function.update_of_ne ha₂_ne1, b₂, hb₄_ne2.symm]),
        mem_resN G hb₀B (by simp) ha0'_adj
          (by simp [m', Function.update_of_ne ha₃_ne1, b₃, (Finset.mem_erase.mp hb₃_er).1])⟩
    · obtain ⟨w₂, hw₂⟩ := h2_ne
      have hw₂_in := h2_sub hw₂
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw₂_in
      rcases hw₂_in with rfl | rfl
      · exact Or.inl ⟨hw₂, mem_resN G hb₄B (by simp) ha4'_adj
            (by simp only [m', Function.update_of_ne ha₃_ne1]; exact fun h => ha₄_ne3 (hm₁_bij.2.1 ha₄A ha₃A h.symm))⟩
      · exact Or.inr ⟨hw₂, mem_resN G hb₀B (by simp) ha0'_adj
            (by simp [m', Function.update_of_ne ha₃_ne1, b₃, (Finset.mem_erase.mp hb₃_er).1])⟩
  rcases hpair_match with ⟨h2w, h3w⟩ | ⟨h2w, h3w⟩
  · exact hallRes_of_four_distinct_witnesses G hA_eq
      (by simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm, ha₂₃, ha₄_ne2.symm, ha₄_ne3.symm])
      h1w h2w h3w h4w
      (by simp [hb₁_ne0, hb₄_ne1.symm, hb₂_ne1.symm, hb₄_ne0.symm, hb₂_ne0.symm, hb₄_ne2])
  · exact hallRes_of_four_distinct_witnesses G hA_eq
      (by simp [ha₂_ne1.symm, ha₃_ne1.symm, ha₄_ne1.symm, ha₂₃, ha₄_ne2.symm, ha₄_ne3.symm])
      h1w h2w h3w h4w
      (by simp [hb₄_ne1.symm, hb₁_ne0, hb₂_ne1.symm, hb₄_ne0, hb₄_ne2, hb₂_ne0.symm])

theorem k45_exists_matching_with_hall_complement (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    {b₀ : V} (hb₀B : b₀ ∈ B)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a)) :
    ∃ b₀' ∈ B, ∃ m' : V → V,
      Set.BijOn m' (A : Set V) ((B.erase b₀') : Set V) ∧
      (∀ a ∈ A, G.Adj a (m' a)) ∧
      hallRes G A B m' := by
  by_cases hH : hallRes G A B m₁
  · exact ⟨b₀, hb₀B, m₁, hm₁_bij, hm₁_adj, hH⟩
  · by_cases h2 : ∃ S ⊆ A, S.card = 2 ∧ (resN G B m₁ S).card < 2
    · obtain ⟨S, hS_sub, hS_card, hS_lt⟩ := h2
      obtain ⟨a₁, a₂, ha₁₂, rfl⟩ := Finset.card_eq_two.mp hS_card
      have ha₁A : a₁ ∈ A := hS_sub (by simp)
      have ha₂A : a₂ ∈ A := hS_sub (by simp)
      have hge1 : 1 ≤ (resN G B m₁ {a₁, a₂}).card := by
        have hsub : resN G B m₁ {a₁} ⊆ resN G B m₁ {a₁, a₂} := by
          intro b hb; obtain ⟨hbB, a, ha, hab, hne⟩ := Finset.mem_filter.mp hb
          rw [Finset.mem_singleton] at ha; subst ha
          exact mem_resN G hbB (by simp) hab hne
        exact le_trans (resN_card_ge_one G hdeg_A m₁ ha₁A) (Finset.card_le_card hsub)
      obtain ⟨bstar, hres⟩ := Finset.card_eq_one.mp (by omega : (resN G B m₁ {a₁, a₂}).card = 1)
      have hbstarB : bstar ∈ B := (Finset.mem_filter.mp (hres ▸ Finset.mem_singleton_self bstar)).1
      by_cases h0 : bstar = b₀
      · subst h0
        have hH' := k45_repair_1a G hA_card hdeg_A hdeg_B hb₀B m₁ hm₁_bij hm₁_adj ha₁A ha₂A ha₁₂ hres
        have h10 := (adj_of_resN_singleton G hdeg_A ha₁A ha₂A hres).1
        refine ⟨m₁ a₁, Finset.mem_of_mem_erase (hm₁_bij.1 ha₁A), Function.update m₁ a₁ bstar,
          shift_one_bij hb₀B ha₁A hm₁_bij, ?_, hH'⟩
        intro a ha
        by_cases h : a = a₁
        · subst h; simpa using h10
        · simpa [Function.update_of_ne h] using hm₁_adj a ha
      · obtain ⟨hH', hastarA, hm_astar, ha₁_ne, h30⟩ :=
          k45_repair_1b G hA_card hdeg_A hdeg_B hb₀B hbstarB h0 m₁ hm₁_bij hm₁_adj ha₁A ha₂A ha₁₂ hres
        set astar := Classical.choose (hm₁_bij.2.2 (Finset.mem_erase.mpr ⟨h0, hbstarB⟩))
        have h1star := (adj_of_resN_singleton G hdeg_A ha₁A ha₂A hres).1
        refine ⟨m₁ a₁, Finset.mem_of_mem_erase (hm₁_bij.1 ha₁A),
          Function.update (Function.update m₁ astar b₀) a₁ bstar,
          hm_astar ▸ shift_two_bij hb₀B ha₁A hastarA ha₁_ne hm₁_bij, ?_, hH'⟩
        intro a ha
        by_cases h1 : a = a₁
        · subst h1; simpa using h1star
        · by_cases h2 : a = astar
          · subst h2; simpa [Function.update_of_ne h1] using h30
          · simpa [Function.update_of_ne h1, Function.update_of_ne h2] using hm₁_adj a ha
    ·
      push Not at h2
      have hex_fail : ∃ S ⊆ A, (resN G B m₁ S).card < S.card := by
        by_contra hall; push Not at hall; exact hH hall
      obtain ⟨S, hS_sub, hS_lt⟩ := hex_fail
      have hS_le4 : S.card ≤ 4 := by have := Finset.card_le_card hS_sub; omega
      have hS_card : S.card = 3 := by
        by_cases h1 : S.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
          have := resN_card_ge_one G hdeg_A m₁ (hS_sub (Finset.mem_singleton_self a)); omega
        · by_cases h2c : S.card = 2
          · have := h2 S hS_sub h2c; omega
          · by_cases h4 : S.card = 4
            · rw [Finset.eq_of_subset_of_card_le hS_sub (by omega)] at hS_lt
              have := resN_full_card_ge_four G hB_card hdeg_B m₁ hm₁_bij; omega
            · omega
      have hU_ge2 : 2 ≤ (resN G B m₁ S).card := by
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x, hx⟩ := hS_ne
        have hsub : resN G B m₁ (S.erase x) ⊆ resN G B m₁ S := by
          intro b hb; obtain ⟨hbB, a, ha, hab, hne⟩ := Finset.mem_filter.mp hb
          exact mem_resN G hbB (Finset.mem_of_mem_erase ha) hab hne
        have h2c : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, hS_card]
        exact le_trans (h2 (S.erase x) (Finset.Subset.trans (Finset.erase_subset x S) hS_sub) h2c)
          (Finset.card_le_card hsub)
      have hU_card : (resN G B m₁ S).card = 2 := by omega
      obtain ⟨a₁, ha₁S, ha₁0, hH'⟩ :=
        k45_repair_2a G hA_card hB_card hdeg_A hdeg_B hb₀B m₁ hm₁_bij hm₁_adj h2 hS_sub hS_card hU_card
      have ha₁A : a₁ ∈ A := hS_sub ha₁S
      refine ⟨m₁ a₁, Finset.mem_of_mem_erase (hm₁_bij.1 ha₁A), Function.update m₁ a₁ b₀,
        shift_one_bij hb₀B ha₁A hm₁_bij, ?_, hH'⟩
      intro a ha
      by_cases h : a = a₁
      · subst h; simpa using ha₁0
      · simpa [Function.update_of_ne h] using hm₁_adj a ha

end ForestCoverBipartiteK45Close

namespace ForestCoverBipartiteK45HamFinal

variable {V : Type*} [DecidableEq V]

theorem k45_ham_path_of_min_deg_two_and_matching
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B)
    (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdeg_A : ∀ a ∈ A, 2 ≤ (B.filter (fun b => G.Adj a b)).card)
    (hdeg_B : ∀ b ∈ B, 2 ≤ (A.filter (fun a => G.Adj a b)).card)
    (hhall_B3 : ∀ T ⊆ B, T.card = 3 → 3 ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card)
    {b₀ : V} (hb₀B : b₀ ∈ B)
    (m₁ : V → V)
    (hm₁_bij : Set.BijOn m₁ (A : Set V) ((B.erase b₀) : Set V))
    (hm₁_adj : ∀ a ∈ A, G.Adj a (m₁ a)) :
    ∃ p : List V, p.Nodup ∧ (∀ v, v ∈ p ↔ v ∈ A ∪ B) ∧
      ∀ j (hj : j + 1 < p.length), G.Adj (p[j]'(by omega)) (p[j + 1]'hj) := by
  obtain ⟨b₀', hb₀'B, m', hm'_bij, hm'_adj, hhall'⟩ :=
    ForestCoverBipartiteK45Close.k45_exists_matching_with_hall_complement
      G hA_card hB_card hdeg_A hdeg_B hb₀B m₁ hm₁_bij hm₁_adj
  exact ForestCoverBipartiteK45TwoMatchClosure.k45_matching_with_hall_complement_implies_ham_path
    G hdisj hA_card hB_card hdeg_B hhall_B3 hb₀'B m' hm'_bij hm'_adj hhall'

end ForestCoverBipartiteK45HamFinal
