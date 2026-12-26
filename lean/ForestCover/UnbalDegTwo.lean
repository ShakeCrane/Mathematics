-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteUnbalDegTwo

open SimpleGraph

variable {V : Type*} [DecidableEq V]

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
    let next : ((insert u S : Finset V) : Finset V) := c.getVert (m + 1)
    have hprev_adj : G.Adj u prev.1 := by
      by_cases h0 : m = 0
      · subst h0
        simp only [prev, ↓reduceIte]
        have h : G.Adj (c.getVert 0).1 (c.getVert (c.length - 1)).1 := by
          have h' := (c.adj_getVert_succ (by omega : c.length - 1 < c.length)).symm
          have hle : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
            rw [show c.length - 1 + 1 = c.length by omega]; simp
          rw [hle] at h'; exact h'
        rw [hmu] at h; exact h
      · simp only [prev, h0, ↓reduceIte]
        have h : G.Adj (c.getVert m).1 (c.getVert (m - 1)).1 := by
          have h' := (c.adj_getVert_succ (by omega : m - 1 < c.length)).symm
          have hle : m - 1 + 1 = m := by omega
          rw [hle] at h'; exact h'
        rw [hmu] at h; exact h
    have hnext_adj : G.Adj u next.1 := by
      have h : G.Adj (c.getVert m).1 (c.getVert (m + 1)).1 := c.adj_getVert_succ hm
      rw [hmu] at h; exact h
    have hprev_S : prev.1 ∈ S := by
      have hp : prev.1 ∈ (insert u S : Finset V) := prev.2
      simp only [Finset.mem_insert] at hp
      refine hp.resolve_left (fun heq => ?_)
      have hloop : G.Adj u u := by rw [heq] at hprev_adj; exact hprev_adj
      exact G.loopless.irrefl u hloop
    have hnext_S : next.1 ∈ S := by
      have hn : next.1 ∈ (insert u S : Finset V) := next.2
      simp only [Finset.mem_insert] at hn
      refine hn.resolve_left (fun heq => ?_)
      have hloop : G.Adj u u := by rw [heq] at hnext_adj; exact hnext_adj
      exact G.loopless.irrefl u hloop
    have hpn : prev = next := Subtype.ext (hdeg _ hprev_S _ hnext_S hprev_adj hnext_adj)
    by_cases h0 : m = 0
    · subst h0
      simp only [prev, next, ↓reduceIte] at hpn
      have := hidx_eq (c.length - 1) 1 (by omega) (by omega) (by omega) (by omega) hpn
      omega
    · simp only [prev, next, h0, ↓reduceIte] at hpn
      by_cases h1 : m = 1
      · subst h1
        have h0eq : c.getVert 0 = c.getVert c.length := by simp
        rw [h0eq] at hpn
        have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) hpn
        omega
      · have := hidx_eq (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) hpn
        omega
  · push Not at hhit
    have hmem_S : ∀ v : ((insert u S : Finset V) : Set V), v ∈ c.support → v.1 ∈ S := by
      intro v hv
      obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hv
      have hm_le : m ≤ c.length := by
        have := Walk.length_support c; omega
      by_cases hml : m < c.length
      · have hv_mem : (c.getVert m).1 ∈ (insert u S : Finset V) := (c.getVert m).2
        simp only [Finset.mem_insert] at hv_mem
        have heq : c.support[m]'hm_lt = c.getVert m := (c.getVert_eq_support_getElem hm_le).symm
        rw [heq]
        exact hv_mem.resolve_left (hhit m hml)
      · have hme : m = c.length := by omega
        have heq : c.support[m]'hm_lt = c.getVert 0 := by
          rw [← c.getVert_eq_support_getElem hm_le, hme]; simp
        rw [heq]
        have hv_mem : (c.getVert 0).1 ∈ (insert u S : Finset V) := (c.getVert 0).2
        simp only [Finset.mem_insert] at hv_mem
        exact hv_mem.resolve_left (hhit 0 (by omega))
    let f : ((insert u S : Finset V) : Set V) → (S : Set V) := fun v =>
      if h : v.1 ∈ S then ⟨v.1, h⟩
      else ⟨start.1, hmem_S start (Walk.start_mem_support c)⟩
    have hmap_len : ∀ {x y : ((insert u S : Finset V) : Set V)} (w : (G.induce ((insert u S : Finset V) : Set V)).Walk x y),
        (∀ v ∈ w.support, v.1 ∈ S) →
        ∃ (w' : (G.induce (S : Set V)).Walk (f x) (f y)),
          w'.length = w.length ∧
          (∀ i (hi : i ≤ w.length), (w'.getVert i).1 = (w.getVert i).1) ∧
          w'.edges.map (Sym2.map Subtype.val) = w.edges.map (Sym2.map Subtype.val) := by
      intro x y w
      induction w with
      | @nil z =>
        intro hw
        refine ⟨Walk.nil, rfl, fun i hi => ?_, rfl⟩
        have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst hi0
        have huS : z.1 ∈ S := hw z (by simp)
        simp [f, huS]
      | @cons a b d hab rest ih =>
        intro hw
        have haS : a.1 ∈ S := hw a (by simp)
        have hbS : b.1 ∈ S := hw b (by simp)
        obtain ⟨r', hlen', hget', hedges'⟩ := ih (fun v hv => hw v (by simp [hv]))
        have hadj' : (G.induce (S : Set V)).Adj (f a) (f b) := by
          change G.Adj (f a).1 (f b).1
          simp only [f, haS, hbS, ↓reduceDIte]
          exact hab
        refine ⟨Walk.cons hadj' r', by simp [hlen'], fun i hi => ?_, ?_⟩
        · cases i with
          | zero => simp [f, haS]
          | succ j =>
            simp only [Walk.getVert_cons_succ]
            exact hget' j (by simp at hi; omega)
        · simp only [Walk.edges_cons, List.map_cons, hedges', List.cons.injEq, and_true]
          simp [f, haS, hbS]
    have h_all_S : ∀ v ∈ c.support, v.1 ∈ S := hmem_S
    obtain ⟨c', hlen', hget', hedges_map⟩ := hmap_len c h_all_S
    have hc'_cyc : c'.IsCycle := by
      have hne_nil : c' ≠ Walk.nil := by
        intro hnil
        have := congrArg Walk.length hnil
        rw [Walk.length_nil, hlen'] at this; omega
      have hsup_nodup : c'.support.tail.Nodup := by
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        have hi_le : i + 1 ≤ c.length := by simp [Walk.length_support, hlen'] at hi; omega
        have hj_le : j + 1 ≤ c.length := by simp [Walk.length_support, hlen'] at hj; omega
        have hci : (c'.support.tail[i]'hi).1 = (c.support.tail[i]'(by simp [Walk.length_support]; omega)).1 := by
          rw [List.getElem_tail, List.getElem_tail,
              ← c'.getVert_eq_support_getElem (by omega),
              ← c.getVert_eq_support_getElem hi_le]
          exact hget' (i + 1) hi_le
        have hcj : (c'.support.tail[j]'hj).1 = (c.support.tail[j]'(by simp [Walk.length_support]; omega)).1 := by
          rw [List.getElem_tail, List.getElem_tail,
              ← c'.getVert_eq_support_getElem (by omega),
              ← c.getVert_eq_support_getElem hj_le]
          exact hget' (j + 1) hj_le
        have hval : c.support.tail[i]'(by simp [Walk.length_support]; omega) =
            c.support.tail[j]'(by simp [Walk.length_support]; omega) :=
          Subtype.ext (hci.symm.trans ((congrArg Subtype.val heq).trans hcj))
        have h_inj := (List.nodup_iff_injective_getElem.mp hc.support_nodup)
          (a₁ := ⟨i, by simp [Walk.length_support]; omega⟩)
          (a₂ := ⟨j, by simp [Walk.length_support]; omega⟩) hval
        exact Fin.ext (by simpa using congrArg Fin.val h_inj)
      have hedges_nodup : c'.edges.Nodup := by
        have hnd : (c.edges.map (Sym2.map Subtype.val)).Nodup :=
          hc.edges_nodup.map (Sym2.map.injective Subtype.val_injective)
        rw [← hedges_map] at hnd
        exact hnd.of_map _
      exact ⟨⟨⟨hedges_nodup⟩, hne_nil⟩, hsup_nodup⟩
    exact hS c' hc'_cyc

private lemma isAcyclic_induce_star (G : SimpleGraph V) {I : Finset V} {u : V}
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    (G.induce ((insert u I : Finset V) : Set V)).IsAcyclic := by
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
  have hno_I : ∀ m (hm : m < c.length), (c.getVert m).1 ∈ I → False := by
    intro m hm hmI
    let prev : ((insert u I : Finset V) : Set V) :=
      if m = 0 then c.getVert (c.length - 1) else c.getVert (m - 1)
    let next : ((insert u I : Finset V) : Set V) := c.getVert (m + 1)
    have hprev_adj : G.Adj (c.getVert m).1 prev.1 := by
      by_cases h0 : m = 0
      · subst h0; simp only [prev, ↓reduceIte]
        have h := (c.adj_getVert_succ (by omega : c.length - 1 < c.length)).symm
        have hle : c.getVert (c.length - 1 + 1) = c.getVert 0 := by
          rw [show c.length - 1 + 1 = c.length by omega]; simp
        simpa [hle] using h
      · simp only [prev, h0, ↓reduceIte]
        have h := (c.adj_getVert_succ (by omega : m - 1 < c.length)).symm
        have hle : m - 1 + 1 = m := by omega
        simpa [hle] using h
    have hnext_adj : G.Adj (c.getVert m).1 next.1 := c.adj_getVert_succ hm
    have hprev_u : prev.1 = u :=
      (Finset.mem_insert.mp prev.2).resolve_right (fun h => hI_ind _ hmI _ h hprev_adj)
    have hnext_u : next.1 = u :=
      (Finset.mem_insert.mp next.2).resolve_right (fun h => hI_ind _ hmI _ h hnext_adj)
    have hpn : prev = next := Subtype.ext (hprev_u.trans hnext_u.symm)
    by_cases h0 : m = 0
    · subst h0; simp only [prev, next, ↓reduceIte] at hpn
      have := hidx_eq (c.length - 1) 1 (by omega) (by omega) (by omega) (by omega) hpn; omega
    · simp only [prev, next, h0, ↓reduceIte] at hpn
      by_cases h1 : m = 1
      · subst h1; have h0eq : c.getVert 0 = c.getVert c.length := by simp
        rw [h0eq] at hpn
        have := hidx_eq c.length 2 (by omega) (by omega) (by omega) (by omega) hpn; omega
      · have := hidx_eq (m - 1) (m + 1) (by omega) (by omega) (by omega) (by omega) hpn; omega
  have hall_u : ∀ m, m < c.length → (c.getVert m).1 = u := fun m hm =>
    (Finset.mem_insert.mp (c.getVert m).2).resolve_right (fun h => hno_I m hm h)
  exact G.ne_of_adj (c.adj_getVert_succ (by omega : 0 < c.length))
    ((hall_u 0 (by omega)).trans (hall_u 1 (by omega)).symm)

theorem unbal_f_le_k_add_two_deg_ge_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k) (hB_card : B.card = k + 1) (hk : 2 ≤ k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    {a : V} (haA : a ∈ A) :
    2 ≤ (B.filter (fun b => G.Adj a b)).card := by
  by_contra hlt
  have hle1 : (B.filter (fun b => G.Adj a b)).card ≤ 1 := by omega
  obtain ⟨a', ha'A, ha'_ne⟩ := Finset.exists_mem_ne (by omega : 1 < A.card) a
  have ha_not_B : a ∉ B := fun h => Finset.disjoint_left.mp hdisj haA h
  have ha'_not_B : a' ∉ B := fun h => Finset.disjoint_left.mp hdisj ha'A h
  have hstar : (G.induce ((insert a' B : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_star G hB_ind
  have ha_not_S : a ∉ insert a' B := by simp [ha'_ne.symm, ha_not_B]
  have hdeg : ∀ x ∈ insert a' B, ∀ y ∈ insert a' B, G.Adj a x → G.Adj a y → x = y := by
    intro x hx y hy hax hay
    have hxB : x ∈ B := (Finset.mem_insert.mp hx).resolve_left (fun heq => hA_ind a haA a' ha'A (heq ▸ hax))
    have hyB : y ∈ B := (Finset.mem_insert.mp hy).resolve_left (fun heq => hA_ind a haA a' ha'A (heq ▸ hay))
    exact Finset.card_le_one.mp hle1
      x (Finset.mem_filter.mpr ⟨hxB, hax⟩)
      y (Finset.mem_filter.mpr ⟨hyB, hay⟩)
  have hacyc := isAcyclic_induce_insert_deg_le_one G ha_not_S hstar hdeg
  have hle := hf (insert a (insert a' B)) hacyc
  rw [Finset.card_insert_of_notMem ha_not_S, Finset.card_insert_of_notMem ha'_not_B, hB_card] at hle
  omega

theorem unbal_f_le_k_add_two_deg_two_universal (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k) (hB_card : B.card = k + 1) (hk : 2 ≤ k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    {a : V} (haA : a ∈ A) {b₁ b₂ : V} (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hb_ne : b₁ ≠ b₂)
    (hnb : ∀ b ∈ B, G.Adj a b → b = b₁ ∨ b = b₂) :
    ∀ a' ∈ A, a' ≠ a → G.Adj a' b₁ ∧ G.Adj a' b₂ := by
  have hside : ∀ (u v : V), u ∈ B → v ∈ B → u ≠ v →
      (∀ b ∈ B, G.Adj a b → b = u ∨ b = v) →
      ∀ a' ∈ A, a' ≠ a → G.Adj a' u := by
    intro u v huB hvB huv hnb' a' ha'A ha'_ne
    by_contra hno
    let S : Finset V := insert a' B
    have ha'_not_B : a' ∉ B := fun h => Finset.disjoint_left.mp hdisj ha'A h
    have ha_not_B : a ∉ B := fun h => Finset.disjoint_left.mp hdisj haA h
    have ha_not_S : a ∉ S := by simp [S, ha'_ne.symm, ha_not_B]
    have hS_acyc : (G.induce (S : Set V)).IsAcyclic := isAcyclic_induce_star G hB_ind

    let S' : Finset V := insert a (insert a' (B.erase u))
    have hu_not_S' : u ∉ S' := by
      simp only [S', Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun h => Finset.disjoint_left.mp hdisj haA (h ▸ huB),
             fun h => Finset.disjoint_left.mp hdisj ha'A (h ▸ huB),
             fun ⟨h, _⟩ => h rfl⟩
    have hS'_acyc : (G.induce (S' : Set V)).IsAcyclic := by
      have ha_not_er : a ∉ insert a' (B.erase u) := by
        simp only [Finset.mem_insert, Finset.mem_erase, not_or]
        exact ⟨ha'_ne.symm, fun ⟨_, h⟩ => ha_not_B h⟩
      have hdeg_a : ∀ x ∈ insert a' (B.erase u), ∀ y ∈ insert a' (B.erase u),
          G.Adj a x → G.Adj a y → x = y := by
        intro x hx y hy hax hay
        have hxB : x ∈ B.erase u := (Finset.mem_insert.mp hx).resolve_left (fun h => hA_ind a haA a' ha'A (h ▸ hax))
        have hyB : y ∈ B.erase u := (Finset.mem_insert.mp hy).resolve_left (fun h => hA_ind a haA a' ha'A (h ▸ hay))
        have hx_v : x = v := (hnb' x (Finset.mem_of_mem_erase hxB) hax).resolve_left (Finset.mem_erase.mp hxB).1
        have hy_v : y = v := (hnb' y (Finset.mem_of_mem_erase hyB) hay).resolve_left (Finset.mem_erase.mp hyB).1
        exact hx_v.trans hy_v.symm
      exact isAcyclic_induce_insert_deg_le_one G ha_not_er
        (isAcyclic_induce_star G (fun x hx y hy => hB_ind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)))
        hdeg_a
    have hdeg_u : ∀ x ∈ S', ∀ y ∈ S', G.Adj u x → G.Adj u y → x = y := by
      intro x hx y hy hux huy
      have hx_a : x = a := by
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨_, hxB⟩
        · rfl
        · exact (hno hux.symm).elim
        · exact (hB_ind u huB x hxB hux).elim
      have hy_a : y = a := by
        simp only [S', Finset.mem_insert, Finset.mem_erase] at hy
        rcases hy with rfl | rfl | ⟨_, hyB⟩
        · rfl
        · exact (hno huy.symm).elim
        · exact (hB_ind u huB y hyB huy).elim
      exact hx_a.trans hy_a.symm
    have hacyc := isAcyclic_induce_insert_deg_le_one G hu_not_S' hS'_acyc hdeg_u
    have hle := hf (insert u S') hacyc
    have hcard : (insert u S').card = k + 3 := by
      rw [Finset.card_insert_of_notMem hu_not_S']
      simp only [S']
      rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨ha'_ne.symm, fun ⟨_, h⟩ => ha_not_B h⟩),
          Finset.card_insert_of_notMem (fun h => ha'_not_B (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem huB, hB_card]
      omega
    omega
  intro a' ha'A ha'_ne
  exact ⟨hside b₁ b₂ hb₁ hb₂ hb_ne hnb a' ha'A ha'_ne,
         hside b₂ b₁ hb₂ hb₁ hb_ne.symm (fun b hb h => (hnb b hb h).symm) a' ha'A ha'_ne⟩

theorem unbal_f_le_k_add_two_hall_A_to_B (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B S : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hB_card : B.card = k + 1)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hS : S ⊆ A)
    (hNB_ne : (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).Nonempty) :
    S.card ≤ (B.filter (fun b => ∃ a ∈ S, G.Adj a b)).card := by
  let NB : Finset V := B.filter (fun b => ∃ a ∈ S, G.Adj a b)
  obtain ⟨b, hbNB⟩ := hNB_ne
  have hbB : b ∈ B := (Finset.mem_filter.mp hbNB).1
  let I : Finset V := S ∪ (B \ NB)
  have hdisj_I : Disjoint S (B \ NB) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact Finset.disjoint_left.mp hdisj (hS hz1) (Finset.mem_sdiff.mp hz2).1
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hA_ind u (hS hu1) v (hS hv1) huv
    · exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2).1, u, hu1, huv⟩)
    · exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu2).1, v, hv1, huv.symm⟩)
    · exact hB_ind u (Finset.mem_sdiff.mp hu2).1 v (Finset.mem_sdiff.mp hv2).1 huv
  have hb_not_I : b ∉ I := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hdisj (hS h1) hbB
    · exact (Finset.mem_sdiff.mp h2).2 hbNB
  have hle := hf (insert b I) (isAcyclic_induce_star G hI_ind)
  have hsd : (B \ NB).card + NB.card = k + 1 := by
    rw [← hB_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcard : (insert b I).card = S.card + (B \ NB).card + 1 := by
    rw [Finset.card_insert_of_notMem hb_not_I, Finset.card_union_of_disjoint hdisj_I]
  change S.card ≤ NB.card
  omega

theorem unbal_f_le_k_add_two_almost_hall_B_to_A (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B T : Finset V} {k : ℕ}
    (hdisj : Disjoint A B)
    (hA_ind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    (hA_card : A.card = k)
    (hf : ∀ F : Finset V, (G.induce (F : Set V)).IsAcyclic → F.card ≤ k + 2)
    (hT : T ⊆ B)
    (hNA_ne : (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).Nonempty) :
    T.card ≤ (A.filter (fun a => ∃ b ∈ T, G.Adj a b)).card + 1 := by
  let NA : Finset V := A.filter (fun a => ∃ b ∈ T, G.Adj a b)
  obtain ⟨a, haNA⟩ := hNA_ne
  have haA : a ∈ A := (Finset.mem_filter.mp haNA).1
  let I : Finset V := T ∪ (A \ NA)
  have hdisj_I : Disjoint T (A \ NA) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mp hz2).1 (hT hz1)
  have hI_ind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu1 | hu2 <;> rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hB_ind u (hT hu1) v (hT hv1) huv
    · exact (Finset.mem_sdiff.mp hv2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hv2).1, u, hu1, huv.symm⟩)
    · exact (Finset.mem_sdiff.mp hu2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu2).1, v, hv1, huv⟩)
    · exact hA_ind u (Finset.mem_sdiff.mp hu2).1 v (Finset.mem_sdiff.mp hv2).1 huv
  have ha_not_I : a ∉ I := by
    intro h; rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hdisj haA (hT h1)
    · exact (Finset.mem_sdiff.mp h2).2 haNA
  have hle := hf (insert a I) (isAcyclic_induce_star G hI_ind)
  have hsd : (A \ NA).card + NA.card = k := by
    rw [← hA_card]; exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have hcard : (insert a I).card = T.card + (A \ NA).card + 1 := by
    rw [Finset.card_insert_of_notMem ha_not_I, Finset.card_union_of_disjoint hdisj_I]
  change T.card ≤ NA.card + 1
  omega

end ForestCoverBipartiteUnbalDegTwo
