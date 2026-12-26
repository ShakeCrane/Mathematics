-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteK44F5HamCycle

open SimpleGraph Classical

variable {V : Type*} [DecidableEq V]

def IsHamCycleOn (G : SimpleGraph V) (S : Finset V) {n : ℕ} (c : Fin n → V) : Prop :=
  Function.Injective c ∧
  (∀ i, c i ∈ S) ∧
  (∀ v ∈ S, ∃ i, c i = v) ∧
  (∀ t : Fin n, G.Adj (c t) (c ⟨(t.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro h; subst h; exact Fin.elim0 t))⟩))

def IsHamPathOn (G : SimpleGraph V) (S : Finset V) {m : ℕ} (p : Fin m → V) : Prop :=
  Function.Injective p ∧
  (∀ i, p i ∈ S) ∧
  (∀ v ∈ S, ∃ i, p i = v) ∧
  (∀ (t : ℕ) (ht : t + 1 < m), G.Adj (p ⟨t, by omega⟩) (p ⟨t + 1, ht⟩))

private lemma isAcyclic_induce_insert_deg_le_one (G : SimpleGraph V)
    {S : Finset V} {u : V} (hu_not : u ∉ S)
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, G.Adj u x → G.Adj u y → x = y) :
    (G.induce ((insert u S : Finset V) : Set V)).IsAcyclic := by
  intro start c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hidx_eq : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
      c.getVert i = c.getVert j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have hidx : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
        c.support.tail[m - 1]'(by simp [Walk.length_support]; omega) = c.getVert m := by
      intro m hm1 hm2
      rw [c.getVert_eq_support_getElem hm2, List.getElem_tail]
      congr 1; omega
    have h := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
      (a₁ := ⟨i - 1, by simp [Walk.length_support]; omega⟩)
      (a₂ := ⟨j - 1, by simp [Walk.length_support]; omega⟩)
      (by dsimp only; rw [hidx i hi1 hi2, hidx j hj1 hj2, heq])
    have := congrArg Fin.val h; dsimp only at this; omega
  by_cases hhit : ∃ m, m < c.length ∧ (c.getVert m).1 = u
  · obtain ⟨m, hm, hmu⟩ := hhit
    let prev : ((insert u S : Finset V) : Set V) :=
      if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
    let next : ((insert u S : Finset V) : Set V) := c.getVert (m + 1)
    have hprev_adj : G.Adj u prev.1 := by
      by_cases h0 : m = 0
      · subst h0; simp only [prev, ↓reduceIte]
        have h : G.Adj (c.getVert 0).1 (c.getVert (c.length - 1)).1 := by
          have hs := c.adj_getVert_succ (i := c.length - 1) (by omega)
          have h1 : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
            rw [show c.length - 1 + 1 = c.length by omega, c.getVert_length, c.getVert_zero]
          change G.Adj (c.getVert (c.length - 1)).1 (c.getVert (c.length - 1 + 1)).1 at hs
          rw [h1] at hs
          exact hs.symm
        rwa [hmu] at h
      · simp only [prev, h0, ↓reduceIte]
        have hs := c.adj_getVert_succ (i := m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hs
        have : G.Adj (c.getVert m).1 (c.getVert (m - 1)).1 := hs.symm
        rwa [hmu] at this
    have hnext_adj : G.Adj u next.1 := by
      have hs : G.Adj (c.getVert m).1 (c.getVert (m + 1)).1 := c.adj_getVert_succ (i := m) hm
      rwa [hmu] at hs
    have hprev_S : prev.1 ∈ S := by
      have hm' := Finset.mem_insert.mp prev.2
      rcases hm' with heq | hmem
      · exact (G.ne_of_adj hprev_adj heq.symm).elim
      · exact hmem
    have hnext_S : next.1 ∈ S := by
      have hm' := Finset.mem_insert.mp next.2
      rcases hm' with heq | hmem
      · exact (G.ne_of_adj hnext_adj heq.symm).elim
      · exact hmem
    have hpn_val : prev.1 = next.1 := hdeg prev.1 hprev_S next.1 hnext_S hprev_adj hnext_adj
    have hpn : prev = next := Subtype.ext hpn_val
    by_cases h0 : m = 0
    · subst h0
      simp only [prev, next, ↓reduceIte] at hpn
      have := hidx_eq (c.length - 1) 1 (by omega) (by omega) (by omega) (by omega) hpn
      omega
    · simp only [prev, next, h0, ↓reduceIte] at hpn
      by_cases h1 : m = 1
      · subst h1
        have h0eq : c.getVert 0 = c.getVert c.length := by rw [c.getVert_zero, c.getVert_length]
        rw [h0eq] at hpn
        have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) hpn
        omega
      · have := hidx_eq (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) hpn
        omega
  · push Not at hhit
    have hmem_S : ∀ v ∈ c.support, v.1 ∈ S := by
      intro v hv
      have hsub := Finset.mem_insert.mp v.2
      rcases hsub with heq | hmem
      · obtain ⟨k, hkv, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
        by_cases hkl : k < c.length
        · exact (hhit k hkl ((congrArg Subtype.val hkv).trans heq)).elim
        · have hk_eq : k = c.length := by omega
          subst hk_eq; rw [c.getVert_length, ← c.getVert_zero] at hkv
          exact (hhit 0 (by omega) ((congrArg Subtype.val hkv).trans heq)).elim
      · exact hmem
    let f : (G.induce (S : Set V)) →g (G.induce ((insert u S : Finset V) : Set V)) :=
      { toFun := fun x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        map_rel' := fun h => h }
    have hlift : ∀ {x y : ((insert u S : Finset V) : Set V)}
        (w : (G.induce ((insert u S : Finset V) : Set V)).Walk x y)
        (hx : x.1 ∈ S) (hy : y.1 ∈ S)
        (hw : ∀ z ∈ w.support, z.1 ∈ S),
        ∃ w' : (G.induce (S : Set V)).Walk ⟨x.1, hx⟩ ⟨y.1, hy⟩, w'.map f = w := by
      intro x y w
      induction w with
      | nil => intro hx hy _; exact ⟨Walk.nil, rfl⟩
      | @cons a b d hab w ih =>
        intro ha hd hsupp
        have hb : b.1 ∈ S := hsupp b (by simp)
        obtain ⟨w', hw'⟩ := ih hb hd (fun z hz => hsupp z (by simp [hz]))
        exact ⟨Walk.cons (show (G.induce (S : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab) w',
               by rw [Walk.map_cons, hw']⟩
    have hs : start.1 ∈ S := hmem_S start c.start_mem_support
    obtain ⟨c', hc'⟩ := hlift c hs hs hmem_S
    have hcyc' : c'.IsCycle := by
      have hc_map : (c'.map f).IsCycle := hc' ▸ hc
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hne : c'.edges.Nodup := by
          have := hc_map.edges_nodup
          rw [Walk.edges_map] at this
          exact List.Nodup.of_map _ this
        exact hne
      · intro hnil
        exact hc_map.ne_nil (by simp [hnil])
      · have hnod : (c'.map f).support.tail.Nodup := hc_map.support_nodup
        rw [Walk.support_map, ← List.map_tail] at hnod
        exact List.Nodup.of_map _ hnod
    exact hS c' hcyc'

private lemma star_plus_deg_le_one_isAcyclic (G : SimpleGraph V)
    {B : Finset V} (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    {a₀ a₁ : V} (ha₀_not : a₀ ∉ B) (ha₁_not : a₁ ∉ B) (hne : a₀ ≠ a₁)
    (hdeg : ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj a₁ b₁ → G.Adj a₁ b₂ → b₁ = b₂)
    (hA_ind : ¬G.Adj a₀ a₁) :
    (G.induce ((insert a₁ (insert a₀ B) : Finset V) : Set V)).IsAcyclic := by
  have hB_acyc : (G.induce (B : Set V)).IsAcyclic := by
    intro start c hc
    have h := c.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
    exact hB_ind _ (c.getVert 0).2 _ (c.getVert 1).2 h
  have hstar : (G.induce ((insert a₀ B : Finset V) : Set V)).IsAcyclic := by
    intro start c hc
    have hlen : 3 ≤ c.length := hc.three_le_length

    have hidx_eq : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
        c.getVert i = c.getVert j → i = j := by
      intro i j hi1 hi2 hj1 hj2 heq
      have hidx : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
          c.support.tail[m - 1]'(by simp [Walk.length_support]; omega) = c.getVert m := by
        intro m hm1 hm2
        rw [c.getVert_eq_support_getElem hm2, List.getElem_tail]
        congr 1; omega
      have h := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
        (a₁ := ⟨i - 1, by simp [Walk.length_support]; omega⟩)
        (a₂ := ⟨j - 1, by simp [Walk.length_support]; omega⟩)
        (by dsimp only; rw [hidx i hi1 hi2, hidx j hj1 hj2, heq])
      have := congrArg Fin.val h; dsimp only at this; omega
    have hnot_B : ∀ m, m < c.length → (c.getVert m).1 ∈ B → (c.getVert (m + 1)).1 = a₀ := by
      intro m hm hB
      have hmem := Finset.mem_insert.mp (c.getVert (m + 1)).2
      rcases hmem with heq | hB'
      · exact heq
      · exact (hB_ind _ hB _ hB' (c.adj_getVert_succ hm)).elim
    by_cases h0 : (c.getVert 0).1 = a₀
    · have h1B : (c.getVert 1).1 ∈ B := by
        rcases Finset.mem_insert.mp (c.getVert 1).2 with heq | hB
        · exact (G.ne_of_adj (c.adj_getVert_succ (i := 0) (by omega)) (h0.trans heq.symm)).elim
        · exact hB
      have h2eq : (c.getVert 2).1 = a₀ := hnot_B 1 (by omega) h1B
      have h2_0 : c.getVert 2 = c.getVert c.length := Subtype.ext (by rw [h2eq, c.getVert_length, ← c.getVert_zero, h0])
      have := hidx_eq 2 c.length (by omega) (by omega) (by omega) (by omega) h2_0
      omega
    · have h0B : (c.getVert 0).1 ∈ B := (Finset.mem_insert.mp (c.getVert 0).2).resolve_left h0
      have h1eq : (c.getVert 1).1 = a₀ := hnot_B 0 (by omega) h0B
      have h2B : (c.getVert 2).1 ∈ B := by
        rcases Finset.mem_insert.mp (c.getVert 2).2 with heq | hB
        · exact (G.ne_of_adj (c.adj_getVert_succ (i := 1) (by omega)) (h1eq.trans heq.symm)).elim
        · exact hB
      have h3eq : (c.getVert 3).1 = a₀ := hnot_B 2 (by omega) h2B
      have h13 : c.getVert 1 = c.getVert 3 := Subtype.ext (h1eq.trans h3eq.symm)
      have := hidx_eq 1 3 (by omega) (by omega) (by omega) (by omega) h13
      omega
  refine isAcyclic_induce_insert_deg_le_one G ?_ hstar ?_
  · simp [ha₁_not, hne.symm]
  · intro x hx y hy hax hay
    rcases Finset.mem_insert.mp hx with rfl | hxB
    · exact (hA_ind hax.symm).elim
    · rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact (hA_ind hay.symm).elim
      · exact hdeg x hxB y hyB hax hay

theorem k44_deg_ge_three_has_ham_cycle (G : SimpleGraph V)
    (a b : Fin 4 → V)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j, a i ≠ b j)
    (hA_deg : ∀ i : Fin 4, 3 ≤ (Finset.univ.filter (fun j : Fin 4 => G.Adj (a i) (b j))).card)
    (hB_deg : ∀ j : Fin 4, 3 ≤ (Finset.univ.filter (fun i : Fin 4 => G.Adj (a i) (b j))).card) :
    ∃ (c : Fin 8 → V), IsHamCycleOn G (Finset.univ.image a ∪ Finset.univ.image b) c := by

  let miss : Fin 4 → Fin 4 → Prop := fun i j => ¬G.Adj (a i) (b j)
  have hmiss_a : ∀ i j₁ j₂, miss i j₁ → miss i j₂ → j₁ = j₂ := by
    intro i j₁ j₂ h1 h2
    by_contra hne
    have hsub : Finset.univ.filter (fun j : Fin 4 => G.Adj (a i) (b j)) ⊆ (Finset.univ.erase j₁).erase j₂ := by
      intro j hj
      have hadj := (Finset.mem_filter.mp hj).2
      exact Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hadj),
        Finset.mem_erase.mpr ⟨fun e => h1 (e ▸ hadj), Finset.mem_univ j⟩⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 : ((Finset.univ.erase j₁).erase j₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ j₁), Finset.card_univ, Fintype.card_fin]
    have := hA_deg i; omega
  have hmiss_b : ∀ i₁ i₂ j, miss i₁ j → miss i₂ j → i₁ = i₂ := by
    intro i₁ i₂ j h1 h2
    by_contra hne
    have hsub : Finset.univ.filter (fun i : Fin 4 => G.Adj (a i) (b j)) ⊆ (Finset.univ.erase i₁).erase i₂ := by
      intro i hi
      have hadj := (Finset.mem_filter.mp hi).2
      exact Finset.mem_erase.mpr ⟨fun e => h2 (e ▸ hadj),
        Finset.mem_erase.mpr ⟨fun e => h1 (e ▸ hadj), Finset.mem_univ i⟩⟩
    have hc1 := Finset.card_le_card hsub
    have hc2 : ((Finset.univ.erase i₁).erase i₂).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ i₂⟩),
          Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ, Fintype.card_fin]
    have := hB_deg j; omega

  let F : Fin 4 → Finset (Fin 4) := fun i =>
    if h : ∃ j, miss i j then {h.choose}
    else Finset.univ.filter (fun j => ∀ i', ¬miss i' j)
  have hhall : ∀ S : Finset (Fin 4), S.card ≤ (S.biUnion F).card := by
    intro S
    let S₁ := S.filter (fun i => ∃ j, miss i j)
    let S₂ := S.filter (fun i => ¬∃ j, miss i j)
    have hS_split : S.card = S₁.card + S₂.card := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun i => ∃ j, miss i j)
      exact this.symm
    let T₁ := S₁.biUnion F
    let T₂ := S₂.biUnion F
    have hdisjT : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨i₁, hi₁, hji₁⟩ := Finset.mem_biUnion.mp hj1
      obtain ⟨i₂, hi₂, hji₂⟩ := Finset.mem_biUnion.mp hj2
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      simp only [F, dite_eq_left h1, Finset.mem_singleton] at hji₁
      simp only [F, dite_eq_right h2, Finset.mem_filter, Finset.mem_univ, true_and] at hji₂
      exact hji₂ i₁ (hji₁ ▸ h1.choose_spec)
    have hT1_card : T₁.card = S₁.card := by
      have heq : T₁ = S₁.image (fun i => if h : ∃ j, miss i j then h.choose else i) := by
        ext j; simp only [T₁, Finset.mem_biUnion, Finset.mem_image]
        constructor
        · rintro ⟨i, hi, hj⟩
          have h1 := (Finset.mem_filter.mp hi).2
          simp only [F, dite_eq_left h1, Finset.mem_singleton] at hj
          exact ⟨i, hi, by simp [dite_eq_left h1, hj]⟩
        · rintro ⟨i, hi, rfl⟩
          have h1 := (Finset.mem_filter.mp hi).2
          exact ⟨i, hi, by simp [F, dite_eq_left h1]⟩
      rw [heq, Finset.card_image_of_injOn]
      intro i₁ hi₁ i₂ hi₂ heq_f
      have h1 := (Finset.mem_filter.mp hi₁).2
      have h2 := (Finset.mem_filter.mp hi₂).2
      simp only [dite_eq_left h1, dite_eq_left h2] at heq_f
      exact hmiss_b i₁ i₂ h1.choose h1.choose_spec (heq_f ▸ h2.choose_spec)
    have hT2_card : S₂.card ≤ T₂.card := by
      by_cases hne : S₂.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hF_eq : T₂ = Finset.univ.filter (fun j => ∀ i', ¬miss i' j) := by
          ext j; simp only [T₂, Finset.mem_biUnion]
          constructor
          · rintro ⟨i, hi, hj⟩
            have h2 := (Finset.mem_filter.mp hi).2
            simpa only [F, dite_eq_right h2] using hj
          · intro hj
            have h2 := (Finset.mem_filter.mp hi₀).2
            exact ⟨i₀, hi₀, by simpa only [F, dite_eq_right h2] using hj⟩
        let M := Finset.univ.filter (fun i : Fin 4 => ∃ j, miss i j)
        let MJ := Finset.univ.filter (fun j : Fin 4 => ∃ i, miss i j)
        have hMJ_le : MJ.card ≤ M.card := by
          have : MJ ⊆ M.image (fun i => if h : ∃ j, miss i j then h.choose else i) := by
            intro j hj
            obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hj).2
            have h1 : ∃ j, miss i j := ⟨j, hi⟩
            refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩, ?_⟩
            simp only [dite_eq_left h1]
            exact hmiss_a i h1.choose j h1.choose_spec hi
          exact (Finset.card_le_card this).trans Finset.card_image_le
        have hMJ_compl : T₂.card + MJ.card = 4 := by
          rw [hF_eq]
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
            (fun j => ∀ i', ¬miss i' j)
          have heq : Finset.univ.filter (fun j : Fin 4 => ¬∀ i', ¬miss i' j) = MJ := by
            ext j; simp [MJ]
          rw [heq, Finset.card_univ, Fintype.card_fin] at this
          exact this
        have hM_compl : S₂.card + M.card ≤ 4 := by
          have hsub : S₂ ⊆ Finset.univ.filter (fun i => ¬∃ j, miss i j) := by
            intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
          have hc := Finset.card_le_card hsub
          have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
            (fun i => ∃ j, miss i j)
          rw [Finset.card_univ, Fintype.card_fin] at hpart
          change M.card + (Finset.univ.filter (fun i : Fin 4 => ¬∃ j, miss i j)).card = 4 at hpart
          omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hU : S.biUnion F = T₁ ∪ T₂ := by
      ext j; simp only [T₁, T₂, S₁, S₂, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨i, hi, hj⟩
        by_cases hm : ∃ j', miss i j'
        · exact Or.inl ⟨i, ⟨hi, hm⟩, hj⟩
        · exact Or.inr ⟨i, ⟨hi, hm⟩, hj⟩
      · rintro (⟨i, ⟨hi, _⟩, hj⟩ | ⟨i, ⟨hi, _⟩, hj⟩) <;> exact ⟨i, hi, hj⟩
    rw [hU, Finset.card_union_of_disjoint hdisjT]
    omega
  obtain ⟨σ, hσ_inj, hσ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective F).mp hhall
  have hadj_ne : ∀ i j : Fin 4, i ≠ j → G.Adj (a i) (b (σ j)) := by
    intro i j hne
    by_contra hno
    have h1 : ∃ k, miss i k := ⟨σ j, hno⟩
    have hi_mem := hσ_mem i
    simp only [F, dite_eq_left h1, Finset.mem_singleton] at hi_mem
    have hσi : σ i = σ j := by
      rw [hi_mem]
      exact hmiss_a i h1.choose (σ j) h1.choose_spec hno
    exact hne (hσ_inj hσi)

  let c : Fin 8 → V := fun
    | 0 => a 0
    | 1 => b (σ 1)
    | 2 => a 3
    | 3 => b (σ 2)
    | 4 => a 1
    | 5 => b (σ 0)
    | 6 => a 2
    | 7 => b (σ 3)
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    fin_cases i <;> fin_cases j <;> simp only [c] at heq
    all_goals first
      | rfl
      | exact (hdisj _ _ heq).elim
      | exact (hdisj _ _ heq.symm).elim
      | (have := ha_inj heq; contradiction)
      | (have := hσ_inj (hb_inj heq); contradiction)
  · intro i
    fin_cases i <;> simp [c]
  · intro v hv
    rcases Finset.mem_union.mp hv with hvA | hvB
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvA
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨6, rfl⟩
      · exact ⟨2, rfl⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvB
      have hsurj : Function.Surjective σ := Finite.injective_iff_surjective.mp hσ_inj
      obtain ⟨i, rfl⟩ := hsurj j
      fin_cases i
      · exact ⟨5, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨7, rfl⟩
  · intro t
    fin_cases t
    · exact hadj_ne 0 1 (by decide)
    · exact (hadj_ne 3 1 (by decide)).symm
    · exact hadj_ne 3 2 (by decide)
    · exact (hadj_ne 1 2 (by decide)).symm
    · exact hadj_ne 1 0 (by decide)
    · exact (hadj_ne 2 0 (by decide)).symm
    · exact hadj_ne 2 3 (by decide)
    · exact (hadj_ne 0 3 (by decide)).symm

theorem k44_f_le_five_has_ham_cycle (G : SimpleGraph V)
    {A B : Finset V} (hA_card : A.card = 4) (hB_card : B.card = 4)
    (hdisj : Disjoint A B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    (hf : ∀ S : Finset V, S ⊆ A ∪ B → (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5) :
    ∃ (c : Fin 8 → V), IsHamCycleOn G (A ∪ B) c := by

  have hA_deg : ∀ a ∈ A, 2 ≤ (B.filter (G.Adj a)).card := by
    intro a ha
    by_contra hlt; push Not at hlt
    have hA' : (A.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha, hA_card]; omega)
    obtain ⟨a', ha'⟩ := hA'
    have ⟨hne', ha'A⟩ := Finset.mem_erase.mp ha'
    have ha_notB : a ∉ B := Finset.disjoint_left.mp hdisj ha
    have ha'_notB : a' ∉ B := Finset.disjoint_left.mp hdisj ha'A
    have hdeg1 : ∀ b₁ ∈ B, ∀ b₂ ∈ B, G.Adj a b₁ → G.Adj a b₂ → b₁ = b₂ := by
      intro b₁ hb₁ b₂ hb₂ h1 h2
      by_contra hne
      have : 2 ≤ (B.filter (G.Adj a)).card :=
        Finset.one_lt_card.mpr ⟨b₁, Finset.mem_filter.mpr ⟨hb₁, h1⟩, b₂, Finset.mem_filter.mpr ⟨hb₂, h2⟩, hne⟩
      omega
    have hacyc := star_plus_deg_le_one_isAcyclic G hB_ind ha'_notB ha_notB hne' hdeg1 (hA_ind a' ha'A a ha)
    have hsub : insert a (insert a' B) ⊆ A ∪ B := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_left B ha
      · rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact Finset.mem_union_left B ha'A
        · exact Finset.mem_union_right A hxB
    have hcard : (insert a (insert a' B)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [ha_notB, hne'.symm]),
          Finset.card_insert_of_notMem ha'_notB, hB_card]
    have := hf _ hsub hacyc; omega
  have hB_deg : ∀ b ∈ B, 2 ≤ (A.filter (G.Adj b)).card := by
    intro b hb
    by_contra hlt; push Not at hlt
    have hB' : (B.erase b).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hb, hB_card]; omega)
    obtain ⟨b', hb'⟩ := hB'
    have ⟨hne', hb'B⟩ := Finset.mem_erase.mp hb'
    have hb_notA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    have hb'_notA : b' ∉ A := Finset.disjoint_right.mp hdisj hb'B
    have hdeg1 : ∀ a₁ ∈ A, ∀ a₂ ∈ A, G.Adj b a₁ → G.Adj b a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ h1 h2
      by_contra hne
      have : 2 ≤ (A.filter (G.Adj b)).card :=
        Finset.one_lt_card.mpr ⟨a₁, Finset.mem_filter.mpr ⟨ha₁, h1⟩, a₂, Finset.mem_filter.mpr ⟨ha₂, h2⟩, hne⟩
      omega
    have hacyc := star_plus_deg_le_one_isAcyclic G hA_ind hb'_notA hb_notA hne' hdeg1 (hB_ind b' hb'B b hb)
    have hsub : insert b (insert b' A) ⊆ A ∪ B := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_right A hb
      · rcases Finset.mem_insert.mp hx with rfl | hxA
        · exact Finset.mem_union_right A hb'B
        · exact Finset.mem_union_left B hxA
    have hcard : (insert b (insert b' A)).card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [hb_notA, hne'.symm]),
          Finset.card_insert_of_notMem hb'_notA, hA_card]
    have := hf _ hsub hacyc; omega

  have hdeg2_side : ∀ (X Y : Finset V),
      X.card = 4 → Y.card = 4 → Disjoint X Y →
      (∀ x ∈ X, ∀ x' ∈ X, ¬G.Adj x x') →
      (∀ y ∈ Y, ∀ y' ∈ Y, ¬G.Adj y y') →
      (∀ S : Finset V, S ⊆ X ∪ Y → (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5) →
      (∀ x ∈ X, 2 ≤ (Y.filter (G.Adj x)).card) →
      (∀ y ∈ Y, 2 ≤ (X.filter (G.Adj y)).card) →
      (∃ x₀ ∈ X, (Y.filter (G.Adj x₀)).card = 2) →
      ∃ (c : Fin 8 → V), IsHamCycleOn G (X ∪ Y) c := by
    intro X Y hXc hYc hXY hXind hYind hfXY hXd hYd ⟨x₀, hx₀, hx₀d⟩
    obtain ⟨y₀, y₁, hy₀₁, hN0⟩ := Finset.card_eq_two.mp hx₀d
    have hy₀Y : y₀ ∈ Y := (Finset.mem_filter.mp (hN0 ▸ Finset.mem_insert_self y₀ {y₁})).1
    have hy₁Y : y₁ ∈ Y := (Finset.mem_filter.mp (hN0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))).1
    have h00 : G.Adj x₀ y₀ := (Finset.mem_filter.mp (hN0 ▸ Finset.mem_insert_self y₀ {y₁})).2
    have h01 : G.Adj x₀ y₁ := (Finset.mem_filter.mp (hN0 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₁))).2
    have hnot_adj_other : ∀ y ∈ Y, y ≠ y₀ → y ≠ y₁ → ¬G.Adj x₀ y := by
      intro y hy hne0 hne1 hadj
      have hm : y ∈ Y.filter (G.Adj x₀) := Finset.mem_filter.mpr ⟨hy, hadj⟩
      rw [hN0] at hm; simp [hne0, hne1] at hm

    have hstar_X : ∀ (x : V) (S : Finset V), x ∈ X → S ⊆ Y →
        (G.induce ((insert x S : Finset V) : Set V)).IsAcyclic := by
      intro x S hx hSY
      intro start c hc
      have hlen : 3 ≤ c.length := hc.three_le_length
      have hidx_eq : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
          c.getVert i = c.getVert j → i = j := by
        intro i j hi1 hi2 hj1 hj2 heq
        have hidx : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
            c.support.tail[m - 1]'(by simp [Walk.length_support]; omega) = c.getVert m := by
          intro m hm1 hm2
          rw [c.getVert_eq_support_getElem hm2, List.getElem_tail]; congr 1; omega
        have h := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
          (a₁ := ⟨i - 1, by simp [Walk.length_support]; omega⟩)
          (a₂ := ⟨j - 1, by simp [Walk.length_support]; omega⟩)
          (by dsimp only; rw [hidx i hi1 hi2, hidx j hj1 hj2, heq])
        have := congrArg Fin.val h; dsimp only at this; omega
      have hnext_x : ∀ m, m < c.length → (c.getVert m).1 ∈ S → (c.getVert (m + 1)).1 = x := by
        intro m hm hS
        rcases Finset.mem_insert.mp (c.getVert (m + 1)).2 with heq | hS'
        · exact heq
        · exact (hYind _ (hSY hS) _ (hSY hS') (c.adj_getVert_succ hm)).elim
      by_cases h0 : (c.getVert 0).1 = x
      · have h1S : (c.getVert 1).1 ∈ S := (Finset.mem_insert.mp (c.getVert 1).2).resolve_left
          (fun e => G.ne_of_adj (c.adj_getVert_succ (i := 0) (by omega)) (h0.trans e.symm))
        have h2x := hnext_x 1 (by omega) h1S
        have := hidx_eq 2 c.length (by omega) (by omega) (by omega) (by omega)
          (Subtype.ext (by rw [h2x, c.getVert_length, ← c.getVert_zero, h0]))
        omega
      · have h0S : (c.getVert 0).1 ∈ S := (Finset.mem_insert.mp (c.getVert 0).2).resolve_left h0
        have h1x := hnext_x 0 (by omega) h0S
        have h2S : (c.getVert 2).1 ∈ S := (Finset.mem_insert.mp (c.getVert 2).2).resolve_left
          (fun e => G.ne_of_adj (c.adj_getVert_succ (i := 1) (by omega)) (h1x.trans e.symm))
        have h3x := hnext_x 2 (by omega) h2S
        have := hidx_eq 1 3 (by omega) (by omega) (by omega) (by omega)
          (Subtype.ext (h1x.trans h3x.symm))
        omega

    have h_univ : ∀ x ∈ X, G.Adj x y₀ ∧ G.Adj x y₁ := by
      have hmiss_absurd : ∀ (u v : V), u ∈ Y → v ∈ Y → u ≠ v → G.Adj x₀ u →
          (∀ y ∈ Y, G.Adj x₀ y → y = u ∨ y = v) →
          ∀ x ∈ X, G.Adj x u := by
        intro u v hu hv huv h0u hN x hx
        by_cases hxx : x = x₀
        · subst hxx; exact h0u
        · by_contra hno

          have hx_nY : x ∉ Y := Finset.disjoint_left.mp hXY hx
          have hx₀_nY : x₀ ∉ Y := Finset.disjoint_left.mp hXY hx₀
          have hS1 : (G.induce ((insert x (Y.erase u) : Finset V) : Set V)).IsAcyclic :=
            hstar_X x (Y.erase u) hx (Finset.erase_subset u Y)
          have hx₀_nS1 : x₀ ∉ insert x (Y.erase u) := by
            simp [Ne.symm hxx, hx₀_nY]
          have hS2 : (G.induce ((insert x₀ (insert x (Y.erase u)) : Finset V) : Set V)).IsAcyclic := by
            refine isAcyclic_induce_insert_deg_le_one G hx₀_nS1 hS1 ?_
            intro a ha b hb hax hbx
            have haY : a ∈ Y.erase u := (Finset.mem_insert.mp ha).resolve_left
              (fun e => hXind x₀ hx₀ x hx (e ▸ hax))
            have hbY : b ∈ Y.erase u := (Finset.mem_insert.mp hb).resolve_left
              (fun e => hXind x₀ hx₀ x hx (e ▸ hbx))
            have ha1 := (hN a (Finset.mem_of_mem_erase haY) hax).resolve_left (Finset.ne_of_mem_erase haY)
            have hb1 := (hN b (Finset.mem_of_mem_erase hbY) hbx).resolve_left (Finset.ne_of_mem_erase hbY)
            exact ha1.trans hb1.symm
          have hu_nS2 : u ∉ insert x₀ (insert x (Y.erase u)) := by
            simp [Finset.disjoint_right.mp hXY hu, (show u ≠ x₀ from fun e => hx₀_nY (e ▸ hu)),
                  (show u ≠ x from fun e => hx_nY (e ▸ hu))]
          have hS3 : (G.induce ((insert u (insert x₀ (insert x (Y.erase u))) : Finset V) : Set V)).IsAcyclic := by
            refine isAcyclic_induce_insert_deg_le_one G hu_nS2 hS2 ?_
            intro a ha b hb hau hbu
            rcases Finset.mem_insert.mp ha with rfl | ha1
            · rcases Finset.mem_insert.mp hb with rfl | hb1
              · rfl
              · rcases Finset.mem_insert.mp hb1 with rfl | hbY
                · exact (hno hbu.symm).elim
                · exact (hYind u hu b (Finset.mem_of_mem_erase hbY) hbu).elim
            · rcases Finset.mem_insert.mp ha1 with rfl | haY
              · exact (hno hau.symm).elim
              · exact (hYind u hu a (Finset.mem_of_mem_erase haY) hau).elim
          have hsub : insert u (insert x₀ (insert x (Y.erase u))) ⊆ X ∪ Y := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz1
            · exact Finset.mem_union_right X hu
            · rcases Finset.mem_insert.mp hz1 with rfl | hz2
              · exact Finset.mem_union_left Y hx₀
              · rcases Finset.mem_insert.mp hz2 with rfl | hzY
                · exact Finset.mem_union_left Y hx
                · exact Finset.mem_union_right X (Finset.mem_of_mem_erase hzY)
          have hcard : (insert u (insert x₀ (insert x (Y.erase u)))).card = 6 := by
            rw [Finset.card_insert_of_notMem hu_nS2, Finset.card_insert_of_notMem hx₀_nS1,
                Finset.card_insert_of_notMem (by intro h; exact hx_nY (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hu, hYc]
          have := hfXY _ hsub hS3; omega
      have hN_or : ∀ y ∈ Y, G.Adj x₀ y → y = y₀ ∨ y = y₁ := by
        intro y hy hadj
        have hm : y ∈ Y.filter (G.Adj x₀) := Finset.mem_filter.mpr ⟨hy, hadj⟩
        rw [hN0] at hm; simpa using hm
      intro x hx
      exact ⟨hmiss_absurd y₀ y₁ hy₀Y hy₁Y hy₀₁ h00 hN_or x hx,
             hmiss_absurd y₁ y₀ hy₁Y hy₀Y hy₀₁.symm h01 (fun y hy h => (hN_or y hy h).symm) x hx⟩

    let X' := X.erase x₀
    let Y' := (Y.erase y₀).erase y₁
    have hX'_card : X'.card = 3 := by rw [Finset.card_erase_of_mem hx₀, hXc]
    have hY'_card : Y'.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy₀₁.symm, hy₁Y⟩),
          Finset.card_erase_of_mem hy₀Y, hYc]
    obtain ⟨y₂, y₃, hy₂₃, hY'_eq⟩ := Finset.card_eq_two.mp hY'_card
    have hy₂_mem : y₂ ∈ Y' := hY'_eq ▸ Finset.mem_insert_self y₂ {y₃}
    have hy₃_mem : y₃ ∈ Y' := hY'_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y₃)
    have hy₂Y : y₂ ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₂_mem)
    have hy₃Y : y₃ ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy₃_mem)
    have hy₂_n0 : y₂ ≠ y₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₂_mem)
    have hy₂_n1 : y₂ ≠ y₁ := Finset.ne_of_mem_erase hy₂_mem
    have hy₃_n0 : y₃ ≠ y₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy₃_mem)
    have hy₃_n1 : y₃ ≠ y₁ := Finset.ne_of_mem_erase hy₃_mem

    have hdeg_X' : ∀ y ∈ Y', 2 ≤ (X'.filter (G.Adj y)).card := by
      intro y hy
      have hyY : y ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hne0 : y ≠ y₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
      have hne1 : y ≠ y₁ := Finset.ne_of_mem_erase hy
      have hsub : X.filter (G.Adj y) ⊆ X'.filter (G.Adj y) := by
        intro x hx
        obtain ⟨hxX, hxy⟩ := Finset.mem_filter.mp hx
        have hne : x ≠ x₀ := fun e => hnot_adj_other y hyY hne0 hne1 (e ▸ hxy.symm)
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hxX⟩, hxy⟩
      exact (hYd y hyY).trans (Finset.card_le_card hsub)
    let N₂ := X'.filter (G.Adj y₂)
    let N₃ := X'.filter (G.Adj y₃)
    have hN2_ge : 2 ≤ N₂.card := hdeg_X' y₂ hy₂_mem
    have hN3_ge : 2 ≤ N₃.card := hdeg_X' y₃ hy₃_mem

    have hinter_ne : (N₂ ∩ N₃).Nonempty := by
      have hpie := Finset.card_union_add_card_inter N₂ N₃
      have hle : (N₂ ∪ N₃).card ≤ 3 :=
        (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))).trans hX'_card.le
      exact Finset.card_pos.mp (by omega)
    obtain ⟨xc, hxc_inter⟩ := hinter_ne
    have ⟨hxc2, hxc3⟩ := Finset.mem_inter.mp hxc_inter
    have hxc_X' : xc ∈ X' := (Finset.mem_filter.mp hxc2).1
    have hxc_X : xc ∈ X := Finset.mem_of_mem_erase hxc_X'
    have hxc_n0 : xc ≠ x₀ := Finset.ne_of_mem_erase hxc_X'
    have hadj_c2 : G.Adj xc y₂ := (Finset.mem_filter.mp hxc2).2.symm
    have hadj_c3 : G.Adj xc y₃ := (Finset.mem_filter.mp hxc3).2.symm

    have hcov_X' : ∀ x ∈ X', G.Adj x y₂ ∨ G.Adj x y₃ := by
      intro x hx
      by_contra hno; push Not at hno
      have hxX : x ∈ X := Finset.mem_of_mem_erase hx
      have hx_n0 : x ≠ x₀ := Finset.ne_of_mem_erase hx
      have hx_nc : x ≠ xc := fun e => hno.1 (e ▸ hadj_c2)
      let T₀ : Finset V := {x₀, x, xc, y₀}
      have hT0_acyc : (G.induce (T₀ : Set V)).IsAcyclic := by
        have hsub_y : ({x₀, x, xc} : Finset V) ⊆ X := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
        have hstar : (G.induce ((insert y₀ ({x₀, x, xc} : Finset V) : Finset V) : Set V)).IsAcyclic := by
          intro start c hc
          have hlen : 3 ≤ c.length := hc.three_le_length
          have hidx_eq : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length →
              c.getVert i = c.getVert j → i = j := by
            intro i j hi1 hi2 hj1 hj2 heq
            have hidx : ∀ m (hm1 : 1 ≤ m) (hm2 : m ≤ c.length),
                c.support.tail[m - 1]'(by simp [Walk.length_support]; omega) = c.getVert m := by
              intro m hm1 hm2
              rw [c.getVert_eq_support_getElem hm2, List.getElem_tail]; congr 1; omega
            have h := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
              (a₁ := ⟨i - 1, by simp [Walk.length_support]; omega⟩)
              (a₂ := ⟨j - 1, by simp [Walk.length_support]; omega⟩)
              (by dsimp only; rw [hidx i hi1 hi2, hidx j hj1 hj2, heq])
            have := congrArg Fin.val h; dsimp only at this; omega
          have hny : ∀ m, m < c.length → (c.getVert m).1 ∈ ({x₀, x, xc} : Finset V) → (c.getVert (m + 1)).1 = y₀ := by
            intro m hm hS
            rcases Finset.mem_insert.mp (c.getVert (m + 1)).2 with heq | hS'
            · exact heq
            · exact (hXind _ (hsub_y hS) _ (hsub_y hS') (c.adj_getVert_succ hm)).elim
          by_cases h0 : (c.getVert 0).1 = y₀
          · have h1S := (Finset.mem_insert.mp (c.getVert 1).2).resolve_left
              (fun e => G.ne_of_adj (c.adj_getVert_succ (i := 0) (by omega)) (h0.trans e.symm))
            have h2y := hny 1 (by omega) h1S
            have := hidx_eq 2 c.length (by omega) (by omega) (by omega) (by omega)
              (Subtype.ext (by rw [h2y, c.getVert_length, ← c.getVert_zero, h0]))
            omega
          · have h0S := (Finset.mem_insert.mp (c.getVert 0).2).resolve_left h0
            have h1y := hny 0 (by omega) h0S
            have h2S := (Finset.mem_insert.mp (c.getVert 2).2).resolve_left
              (fun e => G.ne_of_adj (c.adj_getVert_succ (i := 1) (by omega)) (h1y.trans e.symm))
            have h3y := hny 2 (by omega) h2S
            have := hidx_eq 1 3 (by omega) (by omega) (by omega) (by omega)
              (Subtype.ext (h1y.trans h3y.symm))
            omega
        have heq : insert y₀ ({x₀, x, xc} : Finset V) = T₀ := by ext z; simp [T₀]; tauto
        rwa [heq] at hstar
      have hy₂_nT0 : y₂ ∉ T₀ := by
        simp [T₀, hy₂_n0, (show y₂ ≠ x₀ from fun e => Finset.disjoint_right.mp hXY hy₂Y (e ▸ hx₀)),
              (show y₂ ≠ x from fun e => Finset.disjoint_right.mp hXY hy₂Y (e ▸ hxX)),
              (show y₂ ≠ xc from fun e => Finset.disjoint_right.mp hXY hy₂Y (e ▸ hxc_X))]
      have hT1_acyc : (G.induce ((insert y₂ T₀ : Finset V) : Set V)).IsAcyclic := by
        refine isAcyclic_induce_insert_deg_le_one G hy₂_nT0 hT0_acyc ?_
        intro a ha b hb h2a h2b
        have ha_eq : a = xc := by
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ha
          rcases ha with ha | ha | ha | ha
          · exact (hnot_adj_other y₂ hy₂Y hy₂_n0 hy₂_n1 (ha ▸ h2a).symm).elim
          · exact (hno.1 (ha ▸ h2a).symm).elim
          · exact ha
          · exact (hYind y₂ hy₂Y y₀ hy₀Y (ha ▸ h2a)).elim
        have hb_eq : b = xc := by
          simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hb
          rcases hb with hb | hb | hb | hb
          · exact (hnot_adj_other y₂ hy₂Y hy₂_n0 hy₂_n1 (hb ▸ h2b).symm).elim
          · exact (hno.1 (hb ▸ h2b).symm).elim
          · exact hb
          · exact (hYind y₂ hy₂Y y₀ hy₀Y (hb ▸ h2b)).elim
        exact ha_eq.trans hb_eq.symm
      have hy₃_nT1 : y₃ ∉ insert y₂ T₀ := by
        simp [T₀, hy₂₃.symm, hy₃_n0, (show y₃ ≠ x₀ from fun e => Finset.disjoint_right.mp hXY hy₃Y (e ▸ hx₀)),
              (show y₃ ≠ x from fun e => Finset.disjoint_right.mp hXY hy₃Y (e ▸ hxX)),
              (show y₃ ≠ xc from fun e => Finset.disjoint_right.mp hXY hy₃Y (e ▸ hxc_X))]
      have hT2_acyc : (G.induce ((insert y₃ (insert y₂ T₀) : Finset V) : Set V)).IsAcyclic := by
        refine isAcyclic_induce_insert_deg_le_one G hy₃_nT1 hT1_acyc ?_
        intro a ha b hb h3a h3b
        have ha_eq : a = xc := by
          rcases Finset.mem_insert.mp ha with ha | ha'
          · exact (hYind y₃ hy₃Y y₂ hy₂Y (ha ▸ h3a)).elim
          · simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at ha'
            rcases ha' with ha' | ha' | ha' | ha'
            · exact (hnot_adj_other y₃ hy₃Y hy₃_n0 hy₃_n1 (ha' ▸ h3a).symm).elim
            · exact (hno.2 (ha' ▸ h3a).symm).elim
            · exact ha'
            · exact (hYind y₃ hy₃Y y₀ hy₀Y (ha' ▸ h3a)).elim
        have hb_eq : b = xc := by
          rcases Finset.mem_insert.mp hb with hb | hb'
          · exact (hYind y₃ hy₃Y y₂ hy₂Y (hb ▸ h3b)).elim
          · simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hb'
            rcases hb' with hb' | hb' | hb' | hb'
            · exact (hnot_adj_other y₃ hy₃Y hy₃_n0 hy₃_n1 (hb' ▸ h3b).symm).elim
            · exact (hno.2 (hb' ▸ h3b).symm).elim
            · exact hb'
            · exact (hYind y₃ hy₃Y y₀ hy₀Y (hb' ▸ h3b)).elim
        exact ha_eq.trans hb_eq.symm
      have hsub : insert y₃ (insert y₂ T₀) ⊆ X ∪ Y := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact Finset.mem_union_right X hy₃Y
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact Finset.mem_union_right X hy₂Y
          · simp only [T₀, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases hz2 with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left Y hx₀
            · exact Finset.mem_union_left Y hxX
            · exact Finset.mem_union_left Y hxc_X
            · exact Finset.mem_union_right X hy₀Y
      have hcard : (insert y₃ (insert y₂ T₀)).card = 6 := by
        rw [Finset.card_insert_of_notMem hy₃_nT1, Finset.card_insert_of_notMem hy₂_nT0]
        change ({x₀, x, xc, y₀} : Finset V).card + 1 + 1 = 6
        have hx0_n : x₀ ∉ ({x, xc, y₀} : Finset V) := by
          simp [hx_n0.symm, hxc_n0.symm, (show x₀ ≠ y₀ from fun e => Finset.disjoint_left.mp hXY hx₀ (e ▸ hy₀Y))]
        have hx_n : x ∉ ({xc, y₀} : Finset V) := by
          simp [hx_nc, (show x ≠ y₀ from fun e => Finset.disjoint_left.mp hXY hxX (e ▸ hy₀Y))]
        have hxc_n : xc ∉ ({y₀} : Finset V) := by
          simp [(show xc ≠ y₀ from fun e => Finset.disjoint_left.mp hXY hxc_X (e ▸ hy₀Y))]
        rw [Finset.card_insert_of_notMem hx0_n, Finset.card_insert_of_notMem hx_n,
            Finset.card_insert_of_notMem hxc_n, Finset.card_singleton]
      have := hfXY _ hsub hT2_acyc; omega

    let R := X'.erase xc
    have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem hxc_X', hX'_card]
    obtain ⟨u, w, huw, hR_eq⟩ := Finset.card_eq_two.mp hR_card
    have hu_X' : u ∈ X' := Finset.mem_of_mem_erase (hR_eq ▸ Finset.mem_insert_self u {w})
    have hw_X' : w ∈ X' := Finset.mem_of_mem_erase (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hu_nc : u ≠ xc := Finset.ne_of_mem_erase (hR_eq ▸ Finset.mem_insert_self u {w})
    have hw_nc : w ≠ xc := Finset.ne_of_mem_erase (hR_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hpair_exists : ∃ x₁ x₃, (x₁ = u ∧ x₃ = w ∨ x₁ = w ∧ x₃ = u) ∧ G.Adj x₁ y₂ ∧ G.Adj x₃ y₃ := by
      rcases hcov_X' u hu_X' with hu2 | hu3
      · rcases hcov_X' w hw_X' with hw2 | hw3
        ·
          have hsub3 : N₃ ⊆ {xc, u, w} := by
            intro z hz
            have hzX' : z ∈ X' := (Finset.mem_filter.mp hz).1
            by_cases hzc : z = xc
            · simp [hzc]
            · have hzR : z ∈ R := Finset.mem_erase.mpr ⟨hzc, hzX'⟩
              rw [hR_eq] at hzR
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzR ⊢
              exact Or.inr hzR
          by_cases hu3' : G.Adj u y₃
          · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, hw2, hu3'⟩
          · by_cases hw3' : G.Adj w y₃
            · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, hu2, hw3'⟩
            · have : N₃ ⊆ {xc} := fun z hz => by
                have := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl
                · simp
                · exact (hu3' (Finset.mem_filter.mp hz).2.symm).elim
                · exact (hw3' (Finset.mem_filter.mp hz).2.symm).elim
              have := Finset.card_le_card this; simp at this; omega
        · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, hu2, hw3⟩
      · rcases hcov_X' w hw_X' with hw2 | hw3
        · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, hw2, hu3⟩
        · have hsub2 : N₂ ⊆ {xc, u, w} := by
            intro z hz
            have hzX' : z ∈ X' := (Finset.mem_filter.mp hz).1
            by_cases hzc : z = xc
            · simp [hzc]
            · have hzR : z ∈ R := Finset.mem_erase.mpr ⟨hzc, hzX'⟩
              rw [hR_eq] at hzR
              simp only [Finset.mem_insert, Finset.mem_singleton] at hzR ⊢
              exact Or.inr hzR
          by_cases hu2' : G.Adj u y₂
          · exact ⟨u, w, Or.inl ⟨rfl, rfl⟩, hu2', hw3⟩
          · by_cases hw2' : G.Adj w y₂
            · exact ⟨w, u, Or.inr ⟨rfl, rfl⟩, hw2', hu3⟩
            · have : N₂ ⊆ {xc} := fun z hz => by
                have := hsub2 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this
                rcases this with rfl | rfl | rfl
                · simp
                · exact (hu2' (Finset.mem_filter.mp hz).2.symm).elim
                · exact (hw2' (Finset.mem_filter.mp hz).2.symm).elim
              have := Finset.card_le_card this; simp at this; omega
    obtain ⟨x₁, x₃, hord, hx₁2, hx₃3⟩ := hpair_exists
    have hx₁_X' : x₁ ∈ X' := by rcases hord with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hx₃_X' : x₃ ∈ X' := by rcases hord with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hx₁_X : x₁ ∈ X := Finset.mem_of_mem_erase hx₁_X'
    have hx₃_X : x₃ ∈ X := Finset.mem_of_mem_erase hx₃_X'
    have hx₁_n0 : x₁ ≠ x₀ := Finset.ne_of_mem_erase hx₁_X'
    have hx₃_n0 : x₃ ≠ x₀ := Finset.ne_of_mem_erase hx₃_X'
    have hx₁_nc : x₁ ≠ xc := by rcases hord with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    have hx₃_nc : x₃ ≠ xc := by rcases hord with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
    have hx₁₃ : x₁ ≠ x₃ := by rcases hord with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact huw; exact huw.symm

    let c : Fin 8 → V := fun
      | 0 => x₀ | 1 => y₀ | 2 => x₁ | 3 => y₂ | 4 => xc | 5 => y₃ | 6 => x₃ | 7 => y₁
    have hdisj_pt : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy hxy =>
      Finset.disjoint_left.mp hXY hx (hxy ▸ hy)
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro i j heq
      fin_cases i <;> fin_cases j <;> simp only [c] at heq
      all_goals first
        | rfl
        | exact (hdisj_pt _ (by assumption) _ (by assumption) heq).elim
        | exact (hdisj_pt _ (by assumption) _ (by assumption) heq.symm).elim
        | exact (hx₁_n0 heq).elim | exact (hx₁_n0 heq.symm).elim
        | exact (hx₃_n0 heq).elim | exact (hx₃_n0 heq.symm).elim
        | exact (hxc_n0 heq).elim | exact (hxc_n0 heq.symm).elim
        | exact (hx₁_nc heq).elim | exact (hx₁_nc heq.symm).elim
        | exact (hx₃_nc heq).elim | exact (hx₃_nc heq.symm).elim
        | exact (hx₁₃ heq).elim | exact (hx₁₃ heq.symm).elim
        | exact (hy₀₁ heq).elim | exact (hy₀₁ heq.symm).elim
        | exact (hy₂₃ heq).elim | exact (hy₂₃ heq.symm).elim
        | exact (hy₂_n0 heq).elim | exact (hy₂_n0 heq.symm).elim
        | exact (hy₂_n1 heq).elim | exact (hy₂_n1 heq.symm).elim
        | exact (hy₃_n0 heq).elim | exact (hy₃_n0 heq.symm).elim
        | exact (hy₃_n1 heq).elim | exact (hy₃_n1 heq.symm).elim
    · intro i
      fin_cases i <;> simp only [c, Finset.mem_union]
      · exact Or.inl hx₀
      · exact Or.inr hy₀Y
      · exact Or.inl hx₁_X
      · exact Or.inr hy₂Y
      · exact Or.inl hxc_X
      · exact Or.inr hy₃Y
      · exact Or.inl hx₃_X
      · exact Or.inr hy₁Y
    · intro v hv
      rcases Finset.mem_union.mp hv with hvX | hvY
      · by_cases h0 : v = x₀
        · exact ⟨0, h0.symm⟩
        · by_cases hc' : v = xc
          · exact ⟨4, hc'.symm⟩
          · have hvR : v ∈ R := Finset.mem_erase.mpr ⟨hc', Finset.mem_erase.mpr ⟨h0, hvX⟩⟩
            rw [hR_eq] at hvR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvR
            rcases hord with ⟨h1u, h3w⟩ | ⟨h1w, h3u⟩
            · rcases hvR with rfl | rfl
              · exact ⟨2, h1u⟩
              · exact ⟨6, h3w⟩
            · rcases hvR with rfl | rfl
              · exact ⟨6, h3u⟩
              · exact ⟨2, h1w⟩
      · by_cases h0 : v = y₀
        · exact ⟨1, h0.symm⟩
        · by_cases h1 : v = y₁
          · exact ⟨7, h1.symm⟩
          · have hvY' : v ∈ Y' := Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h0, hvY⟩⟩
            rw [hY'_eq] at hvY'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hvY'
            rcases hvY' with rfl | rfl
            · exact ⟨3, rfl⟩
            · exact ⟨5, rfl⟩
    · intro t
      fin_cases t
      · exact (h_univ x₀ hx₀).1
      · exact (h_univ x₁ hx₁_X).1.symm
      · exact hx₁2
      · exact hadj_c2.symm
      · exact hadj_c3
      · exact hx₃3.symm
      · exact (h_univ x₃ hx₃_X).2
      · exact (h_univ x₀ hx₀).2.symm

  by_cases hA2 : ∃ a ∈ A, (B.filter (G.Adj a)).card = 2
  · exact hdeg2_side A B hA_card hB_card hdisj hA_ind hB_ind hf hA_deg hB_deg hA2
  · by_cases hB2 : ∃ b ∈ B, (A.filter (G.Adj b)).card = 2
    · obtain ⟨c, hc⟩ := hdeg2_side B A hB_card hA_card hdisj.symm hB_ind hA_ind
        (fun S hS => hf S (by rwa [Finset.union_comm])) hB_deg hA_deg hB2
      exact ⟨c, hc.1, fun i => by rw [Finset.union_comm]; exact hc.2.1 i,
        fun v hv => hc.2.2.1 v (by rwa [Finset.union_comm]), hc.2.2.2⟩
    ·
      push Not at hA2 hB2
      have hA3 : ∀ a ∈ A, 3 ≤ (B.filter (G.Adj a)).card := fun a ha => by
        have := hA_deg a ha; have := hA2 a ha; omega
      have hB3 : ∀ b ∈ B, 3 ≤ (A.filter (G.Adj b)).card := fun b hb => by
        have := hB_deg b hb; have := hB2 b hb; omega
      let eA : Fin 4 ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
      let eB : Fin 4 ≃ B := (Fintype.equivFinOfCardEq (by simp [hB_card])).symm
      let a : Fin 4 → V := fun i => (eA i).1
      let b : Fin 4 → V := fun j => (eB j).1
      have ha_inj : Function.Injective a := fun i j h => eA.injective (Subtype.ext h)
      have hb_inj : Function.Injective b := fun i j h => eB.injective (Subtype.ext h)
      have hd : ∀ i j, a i ≠ b j := fun i j h => by
        have hmem : a i ∈ B := h ▸ (eB j).2
        exact Finset.disjoint_left.mp hdisj (eA i).2 hmem
      obtain ⟨c, hc⟩ := k44_deg_ge_three_has_ham_cycle G a b ha_inj hb_inj hd
        (fun i => by
          have heq : (Finset.univ.filter (fun j : Fin 4 => G.Adj (a i) (b j))).image b = B.filter (G.Adj (a i)) := by
            ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨j, hj, rfl⟩; exact ⟨(eB j).2, hj⟩
            · rintro ⟨hv, hj⟩; exact ⟨eB.symm ⟨v, hv⟩, by simpa [b] using hj, by simp [b]⟩
          rw [← Finset.card_image_of_injective _ hb_inj, heq]
          exact hA3 (a i) (eA i).2)
        (fun j => by
          have heq : (Finset.univ.filter (fun i : Fin 4 => G.Adj (a i) (b j))).image a = A.filter (G.Adj (b j)) := by
            ext v; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact ⟨(eA i).2, hi.symm⟩
            · rintro ⟨hv, hi⟩; exact ⟨eA.symm ⟨v, hv⟩, by simpa [a] using hi.symm, by simp [a]⟩
          rw [← Finset.card_image_of_injective _ ha_inj, heq]
          exact hB3 (b j) (eB j).2)
      have himgA : Finset.univ.image a = A := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ (eA i).2, fun hv => ⟨eA.symm ⟨v, hv⟩, by simp [a]⟩⟩
      have himgB : Finset.univ.image b = B := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, hj⟩ => hj ▸ (eB j).2, fun hv => ⟨eB.symm ⟨v, hv⟩, by simp [b]⟩⟩
      rw [himgA, himgB] at hc
      exact ⟨c, hc⟩

theorem k45_f_le_six_leaf_b_has_ham_path (G : SimpleGraph V)
    {A B : Finset V} (hA_card : A.card = 4) (hB_card : B.card = 5)
    (hdisj : Disjoint A B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    (hf : ∀ S : Finset V, S ⊆ A ∪ B → (G.induce (S : Set V)).IsAcyclic → S.card ≤ 6)
    {b₀ a₀ : V} (hb₀ : b₀ ∈ B) (ha₀ : a₀ ∈ A) (hadj0 : G.Adj b₀ a₀)
    (hdeg_b₀ : ∀ a ∈ A, G.Adj b₀ a → a = a₀) :
    ∃ (p : Fin 9 → V), IsHamPathOn G (A ∪ B) p := by
  let B' := B.erase b₀
  have hB'_card : B'.card = 4 := by rw [Finset.card_erase_of_mem hb₀, hB_card]
  have hdisj' : Disjoint A B' := hdisj.mono_right (Finset.erase_subset b₀ B)
  have hB'_ind : ∀ x ∈ B', ∀ y ∈ B', ¬G.Adj x y :=
    fun x hx y hy => hB_ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)

  have hf' : ∀ S : Finset V, S ⊆ A ∪ B' → (G.induce (S : Set V)).IsAcyclic → S.card ≤ 5 := by
    intro S hS hacyc
    have hb₀_notS : b₀ ∉ S := fun hm => by
      rcases Finset.mem_union.mp (hS hm) with hA | hB'
      · exact Finset.disjoint_left.mp hdisj hA hb₀
      · exact Finset.ne_of_mem_erase hB' rfl
    have hins_acyc : (G.induce ((insert b₀ S : Finset V) : Set V)).IsAcyclic := by
      refine isAcyclic_induce_insert_deg_le_one G hb₀_notS hacyc ?_
      intro x hx y hy hbx hby
      have hxA : x ∈ A := by
        rcases Finset.mem_union.mp (hS hx) with hA | hB'
        · exact hA
        · exact (hB_ind b₀ hb₀ x (Finset.mem_of_mem_erase hB') hbx).elim
      have hyA : y ∈ A := by
        rcases Finset.mem_union.mp (hS hy) with hA | hB'
        · exact hA
        · exact (hB_ind b₀ hb₀ y (Finset.mem_of_mem_erase hB') hby).elim
      exact (hdeg_b₀ x hxA hbx).trans (hdeg_b₀ y hyA hby).symm
    have hsub : insert b₀ S ⊆ A ∪ B := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · exact Finset.mem_union_right A hb₀
      · rcases Finset.mem_union.mp (hS hzS) with hA | hB'
        · exact Finset.mem_union_left B hA
        · exact Finset.mem_union_right A (Finset.mem_of_mem_erase hB')
    have hle := hf _ hsub hins_acyc
    rw [Finset.card_insert_of_notMem hb₀_notS] at hle
    omega

  obtain ⟨c, hc_inj, hc_mem, hc_surj, hc_adj⟩ :=
    k44_f_le_five_has_ham_cycle G hA_card hB'_card hdisj' hA_ind hB'_ind hf'
  obtain ⟨s, hs⟩ := hc_surj a₀ (Finset.mem_union_left B' ha₀)

  let p : Fin 9 → V := fun k =>
    if k.val = 0 then b₀ else c ⟨(s.val + (k.val - 1)) % 8, Nat.mod_lt _ (by omega)⟩
  have hb₀_not_c : ∀ i, b₀ ≠ c i := fun i heq => by
    rcases Finset.mem_union.mp (hc_mem i) with hA | hB'
    · exact Finset.disjoint_left.mp hdisj hA (heq ▸ hb₀)
    · exact Finset.ne_of_mem_erase hB' (heq.symm)
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    apply Fin.ext
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · omega
    · simp only [p, hi, ↓reduceIte, hj] at heq; exact (hb₀_not_c _ heq).elim
    · simp only [p, hi, ↓reduceIte, hj] at heq; exact (hb₀_not_c _ heq.symm).elim
    · simp only [p, hi, ↓reduceIte, hj] at heq
      have hidx := congrArg Fin.val (hc_inj heq); dsimp only at hidx
      have := s.isLt; have := i.isLt; have := j.isLt; omega
  · intro i
    by_cases hi : i.val = 0
    · simp only [p, hi, ↓reduceIte]; exact Finset.mem_union_right A hb₀
    · simp only [p, hi, ↓reduceIte]
      rcases Finset.mem_union.mp (hc_mem _) with hA | hB'
      · exact Finset.mem_union_left B hA
      · exact Finset.mem_union_right A (Finset.mem_of_mem_erase hB')
  · intro v hv
    by_cases hvb : v = b₀
    · exact ⟨⟨0, by omega⟩, by simp [p, hvb]⟩
    · have hv' : v ∈ A ∪ B' := by
        rcases Finset.mem_union.mp hv with hA | hB
        · exact Finset.mem_union_left B' hA
        · exact Finset.mem_union_right A (Finset.mem_erase.mpr ⟨hvb, hB⟩)
      obtain ⟨j, rfl⟩ := hc_surj v hv'
      let u := (j.val + 8 - s.val) % 8
      have hult : u < 8 := Nat.mod_lt _ (by omega)
      refine ⟨⟨u + 1, by omega⟩, ?_⟩
      simp only [p, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      apply congrArg c; apply Fin.ext; dsimp only
      have hs_lt : s.val < 8 := s.isLt
      have hj_lt : j.val < 8 := j.isLt
      change (s.val + (j.val + 8 - s.val) % 8) % 8 = j.val
      omega
  · intro t ht
    by_cases h0 : t = 0
    · subst h0
      simp only [p, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hfin : (⟨(s.val + 0) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = s :=
        Fin.ext (by dsimp; have := s.isLt; omega)
      rw [hfin, hs]; exact hadj0
    · simp only [p, h0, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
      have hstep := hc_adj ⟨(s.val + (t - 1)) % 8, Nat.mod_lt _ (by omega)⟩
      have hfin : (⟨((s.val + (t - 1)) % 8 + 1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) =
                  ⟨(s.val + t) % 8, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (by dsimp; have := s.isLt; omega)
      rw [hfin] at hstep; exact hstep

end ForestCoverBipartiteK44F5HamCycle
