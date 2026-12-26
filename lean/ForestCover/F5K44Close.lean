-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF5K44Close

open SimpleGraph

def EvenIdx : Finset (Fin 8) := {0, 2, 4, 6}
def OddIdx : Finset (Fin 8) := {1, 3, 5, 7}

def GoodEdge (U W : Finset (Fin 8)) (i : Fin 8) : Prop :=
  (i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)

instance (U W : Finset (Fin 8)) (i : Fin 8) : Decidable (GoodEdge U W i) :=
  inferInstanceAs (Decidable ((i ∈ U ∧ i + 1 ∈ W) ∨ (i + 1 ∈ U ∧ i ∈ W)))

def edgeSet (U W : Finset (Fin 8)) : Finset (Fin 8) :=
  Finset.univ.filter (GoodEdge U W)

def Valid0 (S : Finset (Fin 8)) : Prop :=
  1 ≤ (S ∩ EvenIdx).card ∧ 1 ≤ (S ∩ OddIdx).card ∧ 4 ≤ S.card ∧
  ((S ∩ EvenIdx).card = 1 → (S ∩ OddIdx).card = 4) ∧
  ((S ∩ OddIdx).card = 1 → (S ∩ EvenIdx).card = 4)

def D22Valid (S : Finset (Fin 8)) : Prop :=
  (S ∩ EvenIdx).card = 2 ∧ (S ∩ OddIdx).card = 2

def Q3Valid (S : Finset (Fin 8)) : Prop :=
  2 ≤ (S ∩ EvenIdx).card ∧ 2 ≤ (S ∩ OddIdx).card ∧ 5 ≤ S.card

def Ge6Valid (S : Finset (Fin 8)) : Prop :=
  Q3Valid S ∧ ((S ∩ EvenIdx).card = 4 ∨ (S ∩ OddIdx).card = 4 ∨
    (3 ≤ (S ∩ EvenIdx).card ∧ 3 ≤ (S ∩ OddIdx).card))

private lemma card_eq_parts (S : Finset (Fin 8)) :
    S.card = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := by
  have hun : (S ∩ EvenIdx) ∪ (S ∩ OddIdx) = S := by
    rw [← Finset.inter_union_distrib_left]
    have : EvenIdx ∪ OddIdx = Finset.univ := by decide
    rw [this, Finset.inter_univ]
  have hd : Disjoint (S ∩ EvenIdx) (S ∩ OddIdx) :=
    (by decide : Disjoint EvenIdx OddIdx).mono Finset.inter_subset_right Finset.inter_subset_right
  calc S.card = ((S ∩ EvenIdx) ∪ (S ∩ OddIdx)).card := by rw [hun]
    _ = (S ∩ EvenIdx).card + (S ∩ OddIdx).card := Finset.card_union_of_disjoint hd

private lemma valid0_trichotomy {S : Finset (Fin 8)} (h : Valid0 S) :
    ((S ∩ EvenIdx).card = 1 ∧ (S ∩ OddIdx).card = 4) ∨
    ((S ∩ OddIdx).card = 1 ∧ (S ∩ EvenIdx).card = 4) ∨
    D22Valid S ∨ Q3Valid S := by
  have hc := card_eq_parts S
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  by_cases he1 : (S ∩ EvenIdx).card = 1
  · exact Or.inl ⟨he1, h4 he1⟩
  · by_cases ho1 : (S ∩ OddIdx).card = 1
    · exact Or.inr (Or.inl ⟨ho1, h5 ho1⟩)
    · by_cases h4c : S.card = 4
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

section GraphLemmas

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma cycle_step_props {W : Type*} {H : SimpleGraph W} {w0 : W}
    {c : H.Walk w0 w0} (hc : c.IsCycle) :
    3 ≤ c.length ∧ ∀ i : ℕ, 1 ≤ i → i ≤ c.length →
      let nxt := if i < c.length then i + 1 else 1
      c.getVert (i - 1) ≠ c.getVert nxt ∧
      H.Adj (c.getVert i) (c.getVert (i - 1)) ∧
      H.Adj (c.getVert i) (c.getVert nxt) := by
  have hlen : 3 ≤ c.length := hc.three_le_length
  refine ⟨hlen, fun i hi1 hi2 => ?_⟩
  dsimp only
  have hadj1 : H.Adj (c.getVert (i - 1)) (c.getVert i) := by
    have := c.adj_getVert_succ (i := i - 1) (by omega)
    simpa [Nat.sub_add_cancel hi1] using this
  have hls : c.support.length = c.length + 1 := Walk.length_support _
  have htl : c.support.tail.length = c.length := by simp [List.length_tail, hls]
  have hget : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ c.length),
      c.support.tail[k - 1]'(by omega) = c.getVert k := fun k hk1 hk2 => by
    rw [List.getElem_tail, Walk.getVert_eq_support_getElem _ (by omega)]
    congr 1; omega
  have hinj := List.nodup_iff_injective_getElem.mp hc.support_nodup
  by_cases hlt : i < c.length
  · rw [ite_eq_left hlt]
    have hadj2 : H.Adj (c.getVert i) (c.getVert (i + 1)) := c.adj_getVert_succ hlt
    have hne : c.getVert (i - 1) ≠ c.getVert (i + 1) := by
      intro heq
      by_cases hi2' : 2 ≤ i
      · have := hinj (a₁ := ⟨i - 1 - 1, by omega⟩) (a₂ := ⟨i + 1 - 1, by omega⟩)
          (by
            have g1 := hget (i - 1) (by omega) (by omega)
            have g2 := hget (i + 1) (by omega) (by omega)
            dsimp at g1 g2 ⊢; rw [g1, g2]; exact heq)
        have := congrArg Fin.val this; dsimp at this; omega
      · have hi_eq : i = 1 := by omega
        subst hi_eq
        have heq' : c.getVert c.length = c.getVert 2 := by
          simpa [Walk.getVert_length, Walk.getVert_zero] using heq
        have := hinj (a₁ := ⟨c.length - 1, by omega⟩) (a₂ := ⟨2 - 1, by omega⟩)
          (by dsimp; rw [hget c.length (by omega) (by omega), hget 2 (by omega) (by omega)]; exact heq')
        have := congrArg Fin.val this; dsimp at this; omega
    exact ⟨hne, hadj1.symm, hadj2⟩
  · rw [ite_eq_right hlt]
    have hieq : i = c.length := by omega
    subst hieq
    have hadj2 : H.Adj (c.getVert c.length) (c.getVert 1) := by
      simpa [Walk.getVert_length, Walk.getVert_zero] using c.adj_getVert_succ (i := 0) (by omega)
    have hne : c.getVert (c.length - 1) ≠ c.getVert 1 := by
      intro heq
      have := hinj (a₁ := ⟨c.length - 1 - 1, by omega⟩) (a₂ := ⟨1 - 1, by omega⟩)
        (by dsimp; rw [hget (c.length - 1) (by omega) (by omega), hget 1 (by omega) (by omega)]; exact heq)
      have := congrArg Fin.val this; dsimp at this; omega
    exact ⟨hne, hadj1.symm, hadj2⟩

theorem isAcyclic_insert_deg_le_one {S : Finset V} {x : V}
    (hS : (G.induce (S : Set V)).IsAcyclic)
    (hdeg : ∀ y₁ ∈ S, ∀ y₂ ∈ S, G.Adj x y₁ → G.Adj x y₂ → y₁ = y₂) :
    (G.induce ((insert x S : Finset V) : Set V)).IsAcyclic := by
  intro w0 c hc
  obtain ⟨hlen, hstep⟩ := cycle_step_props hc
  by_cases hx : ∃ i : ℕ, 1 ≤ i ∧ i ≤ c.length ∧ (c.getVert i).val = x
  · obtain ⟨i, hi1, hi2, hix⟩ := hx
    obtain ⟨hne, hadj1, hadj2⟩ := hstep i hi1 hi2
    set nxt := if i < c.length then i + 1 else 1
    have h1x : (c.getVert (i - 1)).val ≠ x := fun h => by
      exact hadj1.ne (Subtype.ext (hix.trans h.symm))
    have h2x : (c.getVert nxt).val ≠ x := fun h => by
      exact hadj2.ne (Subtype.ext (hix.trans h.symm))
    have h1S : (c.getVert (i - 1)).val ∈ S := by
      have := (c.getVert (i - 1)).property
      simp only [Finset.mem_coe, Finset.mem_insert] at this
      exact this.resolve_left h1x
    have h2S : (c.getVert nxt).val ∈ S := by
      have := (c.getVert nxt).property
      simp only [Finset.mem_coe, Finset.mem_insert] at this
      exact this.resolve_left h2x
    have ha1 : G.Adj x (c.getVert (i - 1)).val := by simpa [hix] using hadj1
    have ha2 : G.Adj x (c.getVert nxt).val := by simpa [hix] using hadj2
    exact hne (Subtype.ext (hdeg _ h1S _ h2S ha1 ha2))
  · push Not at hx
    have hsub : ∀ v : {v : V // v ∈ (insert x S : Finset V)},
        v.val ∈ S ∨ v.val = x := fun v => by
      have := v.property; simp only [Finset.mem_coe, Finset.mem_insert] at this; exact this.symm
    have hnotx : ∀ v ∈ c.support, v.val ∈ S := by
      intro v hv
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
      have hls : c.support.length = c.length + 1 := Walk.length_support _
      have hgv : c.support[k]'hk = c.getVert k := (Walk.getVert_eq_support_getElem _ (by omega)).symm
      rw [hgv]
      refine (hsub _).resolve_right ?_
      by_cases hk0 : k = 0
      · subst hk0
        have heq : c.getVert 0 = c.getVert c.length := by simp [Walk.getVert_zero, Walk.getVert_length]
        rw [heq]; exact hx c.length (by omega) (le_refl _)
      · exact hx k (by omega) (by omega)
    have hlift_walk : ∀ {a b : {v : V // v ∈ (insert x S : Finset V)}}
        (p : (G.induce ((insert x S : Finset V) : Set V)).Walk a b),
        (∀ v ∈ p.support, v.val ∈ S) →
        ∃ (ha : a.val ∈ S) (hb : b.val ∈ S)
          (p' : (G.induce (S : Set V)).Walk ⟨a.val, Finset.mem_coe.mpr ha⟩ ⟨b.val, Finset.mem_coe.mpr hb⟩),
          p'.length = p.length ∧
          p'.edges.map (fun e => e.map (fun z => (⟨z.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp z.property))⟩ : {v : V // v ∈ (insert x S : Finset V)}))) = p.edges ∧
          p'.support.map Subtype.val = p.support.map Subtype.val := by
      intro a b p hp
      induction p with
      | @nil u =>
        have hu : u.val ∈ S := hp u (by simp)
        exact ⟨hu, hu, Walk.nil, rfl, rfl, rfl⟩
      | @cons u v w huv q ih =>
        have hu : u.val ∈ S := hp u (by simp)
        have hq : ∀ z ∈ q.support, z.val ∈ S := fun z hz => hp z (by simp [hz])
        obtain ⟨hv, hw, q', hlen', hedg', hsupp'⟩ := ih hq
        refine ⟨hu, hw, Walk.cons (by simpa [SimpleGraph.induce_adj] using huv : (G.induce (S : Set V)).Adj ⟨u.val, Finset.mem_coe.mpr hu⟩ ⟨v.val, Finset.mem_coe.mpr hv⟩) q', ?_, ?_, ?_⟩
        · simp [hlen']
        · simp only [Walk.edges_cons, List.map_cons, hedg']
          congr 1
        · simp [Walk.support_cons, hsupp']
    obtain ⟨hw0S, _, c', hlen', hedg', hsupp'⟩ := hlift_walk c hnotx
    have hc'_cyc : c'.IsCycle := by
      refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
      · have hnd : (c'.edges.map (Sym2.map fun z : {v : V // v ∈ (S : Set V)} =>
            (⟨z.val, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp z.property))⟩ : {v : V // v ∈ (insert x S : Finset V)}))).Nodup := by
          rw [hedg']; exact hc.edges_nodup
        exact hnd.of_map _
      · intro hnil; have : c.length = 0 := by rw [← hlen', hnil]; rfl
        omega
      · have hnd_val : (c.support.tail.map Subtype.val).Nodup :=
          hc.support_nodup.map (fun _ _ h => Subtype.ext h)
        have heq_tail : c'.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
          rw [List.map_tail, List.map_tail, hsupp']
        exact (heq_tail.symm ▸ hnd_val).of_map _
    exact hS c' hc'_cyc

theorem isAcyclic_star_plus_two_leaves {b1 b3 b4 a4 u0 u1 : V}
    (hB_ind : ∀ x ∈ ({b1, b3, b4} : Finset V), ∀ y ∈ ({b1, b3, b4} : Finset V), ¬ G.Adj x y)
    (hu0_b : ∀ x ∈ ({b1, b3, b4} : Finset V), x ≠ b1 → ¬ G.Adj u0 x)
    (hu0_a4 : ¬ G.Adj u0 a4)
    (hu1_b : ∀ x ∈ ({b1, b3, b4} : Finset V), x ≠ b1 → ¬ G.Adj u1 x)
    (hu1_a4 : ¬ G.Adj u1 a4)
    (hu01 : ¬ G.Adj u0 u1) :
    (G.induce (({b1, b3, b4, a4, u0, u1} : Finset V) : Set V)).IsAcyclic := by
  have hB : (G.induce (({b1, b3, b4} : Finset V) : Set V)).IsAcyclic := by
    intro w0 c hc
    have hlen := hc.three_le_length
    have hadj := c.adj_getVert_succ (i := 0) (by omega)
    exact hB_ind _ (c.getVert 0).property _ (c.getVert 1).property hadj
  have hBa4 : (G.induce ((insert a4 {b1, b3, b4} : Finset V) : Set V)).IsAcyclic := by
    intro w0 c hc
    obtain ⟨hlen, hstep⟩ := cycle_step_props hc
    by_cases ha : ∃ i : ℕ, 1 ≤ i ∧ i ≤ c.length ∧ (c.getVert i).val = a4
    · obtain ⟨i, hi1, hi2, hia⟩ := ha

      let j := if i < c.length then i + 1 else 1
      have hj1 : 1 ≤ j := by dsimp [j]; split_ifs <;> omega
      have hj2 : j ≤ c.length := by dsimp [j]; split_ifs <;> omega
      obtain ⟨hjne, hj_adj1, hj_adj2⟩ := hstep j hj1 hj2
      set jn := if j < c.length then j + 1 else 1
      have hja : (c.getVert j).val ≠ a4 := by
        dsimp [j]; split_ifs with hlt
        · intro heq
          have hi_adj := (hstep i hi1 hi2).2.2
          rw [ite_eq_left hlt] at hi_adj
          exact hi_adj.ne (Subtype.ext (hia.trans heq.symm))
        · have hieq : i = c.length := by omega
          subst hieq; intro heq
          have hi_adj := (hstep c.length hi1 hi2).2.2
          rw [ite_eq_right hlt] at hi_adj
          exact hi_adj.ne (Subtype.ext (hia.trans heq.symm))
      have hjB : (c.getVert j).val ∈ ({b1, b3, b4} : Finset V) :=
        (Finset.mem_insert.mp (c.getVert j).property).resolve_left hja
      have hm_eq : (c.getVert (j - 1)).val = a4 := by
        by_contra hma
        have hmB : (c.getVert (j - 1)).val ∈ ({b1, b3, b4} : Finset V) :=
          (Finset.mem_insert.mp (c.getVert (j - 1)).property).resolve_left hma
        exact hB_ind _ hjB _ hmB hj_adj1
      have hp_eq : (c.getVert jn).val = a4 := by
        by_contra hpa
        have hpB : (c.getVert jn).val ∈ ({b1, b3, b4} : Finset V) :=
          (Finset.mem_insert.mp (c.getVert jn).property).resolve_left hpa
        exact hB_ind _ hjB _ hpB hj_adj2
      exact hjne (Subtype.ext (hm_eq.trans hp_eq.symm))
    · push Not at ha
      have h0 : (c.getVert 0).val ∈ ({b1, b3, b4} : Finset V) := by
        have heq : c.getVert 0 = c.getVert c.length := by simp [Walk.getVert_zero, Walk.getVert_length]
        exact (Finset.mem_insert.mp (c.getVert 0).property).resolve_left
          (by rw [heq]; exact ha c.length (by omega) (le_refl _))
      have h1 : (c.getVert 1).val ∈ ({b1, b3, b4} : Finset V) :=
        (Finset.mem_insert.mp (c.getVert 1).property).resolve_left (ha 1 (by omega) (by omega))
      exact hB_ind _ h0 _ h1 (c.adj_getVert_succ (i := 0) (by omega))
  have h1 : (G.induce ((insert u0 (insert a4 {b1, b3, b4}) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_deg_le_one G hBa4 (fun y1 hy1 y2 hy2 ha1 ha2 => by
      have h1eq : y1 = b1 := by
        rcases Finset.mem_insert.mp hy1 with rfl | hb1
        · exact absurd ha1 hu0_a4
        · by_contra hne; exact hu0_b y1 hb1 hne ha1
      have h2eq : y2 = b1 := by
        rcases Finset.mem_insert.mp hy2 with rfl | hb2
        · exact absurd ha2 hu0_a4
        · by_contra hne; exact hu0_b y2 hb2 hne ha2
      exact h1eq.trans h2eq.symm)
  have h2 : (G.induce ((insert u1 (insert u0 (insert a4 {b1, b3, b4})) : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_insert_deg_le_one G h1 (fun y1 hy1 y2 hy2 ha1 ha2 => by
      have h1eq : y1 = b1 := by
        rcases Finset.mem_insert.mp hy1 with rfl | hy1'
        · exact absurd ha1.symm hu01
        · rcases Finset.mem_insert.mp hy1' with rfl | hb1
          · exact absurd ha1 hu1_a4
          · by_contra hne; exact hu1_b y1 hb1 hne ha1
      have h2eq : y2 = b1 := by
        rcases Finset.mem_insert.mp hy2 with rfl | hy2'
        · exact absurd ha2.symm hu01
        · rcases Finset.mem_insert.mp hy2' with rfl | hb2
          · exact absurd ha2 hu1_a4
          · by_contra hne; exact hu1_b y2 hb2 hne ha2
      exact h1eq.trans h2eq.symm)
  have hset : ({b1, b3, b4, a4, u0, u1} : Finset V) = insert u1 (insert u0 (insert a4 {b1, b3, b4})) := by
    ext z; simp; tauto
  rw [hset]; exact h2

theorem k44_d22_pair_ge6
    {c : Fin 8 → V} (hc_inj : Function.Injective c)
    (hc_even : ∀ i ∈ EvenIdx, ∀ j ∈ EvenIdx, ¬ G.Adj (c i) (c j))
    (hc_odd : ∀ i ∈ OddIdx, ∀ j ∈ OddIdx, ¬ G.Adj (c i) (c j))
    (hno6_forest : ∀ S : Finset V, S.card = 6 → ¬ (G.induce (S : Set V)).IsAcyclic)
    (his_ind_union_two : ∀ (U : Finset V) (x y : V),
      G.IsIndepSet (U : Set V) → x ∉ U → y ∉ U → ¬ G.Adj x y →
      (∀ z1 ∈ U, ∀ z2 ∈ U, G.Adj z1 x → G.Adj z1 y → G.Adj z2 x → G.Adj z2 y → z1 = z2) →
      (G.induce ((U ∪ {x, y} : Finset V) : Set V)).IsAcyclic)
    {u0 u1 : V} (hu0_out : ∀ i : Fin 8, u0 ≠ c i) (hu1_out : ∀ i : Fin 8, u1 ≠ c i)
    (hu01_ne : u0 ≠ u1) (hu01_nadj : ¬ G.Adj u0 u1)
    (hD22 : D22Valid (Finset.univ.filter (fun i : Fin 8 => G.Adj u0 (c i))))
    (hV1 : Valid0 (Finset.univ.filter (fun i : Fin 8 => G.Adj u1 (c i)))) :
    let nb := fun v : V => Finset.univ.filter (fun i : Fin 8 => G.Adj v (c i))
    nb u0 ⊆ nb u1 ∧ Ge6Valid (nb u1) := by
  intro nb
  have hind_im : ∀ (P : Finset (Fin 8)),
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) →
      G.IsIndepSet ((P.image c : Finset V) : Set V) := by
    intro P hP x hx y hy _ hadj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hP i hi j hj hadj
  have hcard_im : ∀ (P : Finset (Fin 8)), P.card = 4 → (P.image c).card = 4 := fun P hP => by
    rw [Finset.card_image_of_injective _ hc_inj, hP]
  have hinter_ge2 : ∀ (P : Finset (Fin 8)), P.card = 4 →
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) →
      2 ≤ (nb u0 ∩ nb u1 ∩ P).card := by
    intro P hPcard hPind
    by_contra hlt
    have hle1 : (nb u0 ∩ nb u1 ∩ P).card ≤ 1 := by omega
    have hu0P : u0 ∉ P.image c := fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hu0_out i hi.symm
    have hu1P : u1 ∉ P.image c := fun h => by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h; exact hu1_out i hi.symm
    have h6card : (P.image c ∪ {u0, u1}).card = 6 := by
      have hd : Disjoint (P.image c) ({u0, u1} : Finset V) :=
        Finset.disjoint_left.mpr fun z hz h => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with rfl | rfl <;> contradiction
      rw [Finset.card_union_of_disjoint hd, hcard_im P hPcard, Finset.card_pair hu01_ne]
    refine hno6_forest (P.image c ∪ {u0, u1}) h6card
      (his_ind_union_two (P.image c) u0 u1 (hind_im P hPind) hu0P hu1P hu01_nadj ?_)
    intro z1 hz1 z2 hz2 h10 h11 h20 h21
    obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨i2, hi2, rfl⟩ := Finset.mem_image.mp hz2
    have hm1 : i1 ∈ nb u0 ∩ nb u1 ∩ P :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h10.symm⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11.symm⟩⟩, hi1⟩
    have hm2 : i2 ∈ nb u0 ∩ nb u1 ∩ P :=
      Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h20.symm⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21.symm⟩⟩, hi2⟩
    have := Finset.card_le_one.mp hle1 i1 hm1 i2 hm2
    rw [this]
  have hE_ge2 := hinter_ge2 EvenIdx (by decide) hc_even
  have hO_ge2 := hinter_ge2 OddIdx (by decide) hc_odd
  have hsubE : nb u0 ∩ EvenIdx ⊆ nb u1 ∩ EvenIdx := by
    have heq : nb u0 ∩ nb u1 ∩ EvenIdx = nb u0 ∩ EvenIdx :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
          (Finset.mem_inter.mp hx).2⟩) (by rw [hD22.1]; exact hE_ge2)
    intro x hx; rw [← heq] at hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩
  have hsubO : nb u0 ∩ OddIdx ⊆ nb u1 ∩ OddIdx := by
    have heq : nb u0 ∩ nb u1 ∩ OddIdx = nb u0 ∩ OddIdx :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).1,
          (Finset.mem_inter.mp hx).2⟩) (by rw [hD22.2]; exact hO_ge2)
    intro x hx; rw [← heq] at hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hx).1).2, (Finset.mem_inter.mp hx).2⟩
  have hsub : nb u0 ⊆ nb u1 := fun x hx => by
    have hpar : x ∈ EvenIdx ∨ x ∈ OddIdx := by fin_cases x <;> decide
    rcases hpar with hE | hO
    · exact (Finset.mem_inter.mp (hsubE (Finset.mem_inter.mpr ⟨hx, hE⟩))).1
    · exact (Finset.mem_inter.mp (hsubO (Finset.mem_inter.mpr ⟨hx, hO⟩))).1
  have hE1_ge2 : 2 ≤ (nb u1 ∩ EvenIdx).card := by
    calc 2 = (nb u0 ∩ EvenIdx).card := hD22.1.symm
      _ ≤ (nb u1 ∩ EvenIdx).card := Finset.card_le_card hsubE
  have hO1_ge2 : 2 ≤ (nb u1 ∩ OddIdx).card := by
    calc 2 = (nb u0 ∩ OddIdx).card := hD22.2.symm
      _ ≤ (nb u1 ∩ OddIdx).card := Finset.card_le_card hsubO
  have hstar_contra : ∀ (P Q : Finset (Fin 8)), P.card = 4 → Q.card = 4 →
      (∀ i ∈ P, ∀ j ∈ P, ¬ G.Adj (c i) (c j)) →
      (∀ i ∈ Q, ∀ j ∈ Q, ¬ G.Adj (c i) (c j)) →
      Disjoint P Q →
      (nb u0 ∩ P).card = 2 → (nb u1 ∩ P).card = 2 → (nb u1 ∩ Q).card ≤ 3 →
      False := by
    intro P Q hPcard hQcard hPind _ hdisj h0P h1P h1Q
    have hmP : (P \ nb u1).card = 2 := by
      have := Finset.card_sdiff_add_card_inter P (nb u1)
      have hcomm : (P ∩ nb u1).card = 2 := by rwa [Finset.inter_comm]
      omega
    have hmQ : 1 ≤ (Q \ nb u1).card := by
      have := Finset.card_sdiff_add_card_inter Q (nb u1)
      have hcomm : (Q ∩ nb u1).card ≤ 3 := by rwa [Finset.inter_comm]
      omega
    obtain ⟨b3, b4, hb34, hb34_eq⟩ := Finset.card_eq_two.mp hmP
    have hb3_m : b3 ∈ P \ nb u1 := by rw [hb34_eq]; simp
    have hb4_m : b4 ∈ P \ nb u1 := by rw [hb34_eq]; simp
    obtain ⟨a4, ha4_m⟩ := Finset.card_pos.mp (by omega : 0 < (Q \ nb u1).card)
    obtain ⟨b1, hb1_m⟩ := Finset.card_pos.mp (by omega : 0 < (nb u0 ∩ P).card)
    have hb1_0 : b1 ∈ nb u0 := (Finset.mem_inter.mp hb1_m).1
    have hb1_P : b1 ∈ P := (Finset.mem_inter.mp hb1_m).2
    have hb1_1 : b1 ∈ nb u1 := hsub hb1_0
    have hb3_P : b3 ∈ P := (Finset.mem_sdiff.mp hb3_m).1
    have hb4_P : b4 ∈ P := (Finset.mem_sdiff.mp hb4_m).1
    have hb3_n1 : b3 ∉ nb u1 := (Finset.mem_sdiff.mp hb3_m).2
    have hb4_n1 : b4 ∉ nb u1 := (Finset.mem_sdiff.mp hb4_m).2
    have hb3_n0 : b3 ∉ nb u0 := fun h => hb3_n1 (hsub h)
    have hb4_n0 : b4 ∉ nb u0 := fun h => hb4_n1 (hsub h)
    have ha4_Q : a4 ∈ Q := (Finset.mem_sdiff.mp ha4_m).1
    have ha4_n1 : a4 ∉ nb u1 := (Finset.mem_sdiff.mp ha4_m).2
    have ha4_n0 : a4 ∉ nb u0 := fun h => ha4_n1 (hsub h)
    have hb13 : b1 ≠ b3 := fun h => hb3_n1 (h ▸ hb1_1)
    have hb14 : b1 ≠ b4 := fun h => hb4_n1 (h ▸ hb1_1)
    have ha4_neP : ∀ z ∈ P, a4 ≠ z := fun z hz heq =>
      Finset.disjoint_left.mp hdisj hz (heq ▸ ha4_Q)
    have hcard6 : ({c b1, c b3, c b4, c a4, u0, u1} : Finset V).card = 6 := by
      simp [Finset.card_insert_of_notMem, hc_inj.ne hb13, hc_inj.ne hb14, hc_inj.ne hb34,
        hc_inj.ne (ha4_neP b1 hb1_P).symm, hc_inj.ne (ha4_neP b3 hb3_P).symm,
        hc_inj.ne (ha4_neP b4 hb4_P).symm,
        (hu0_out _).symm, (hu1_out _).symm, hu01_ne]
    refine hno6_forest {c b1, c b3, c b4, c a4, u0, u1} hcard6
      (isAcyclic_star_plus_two_leaves G ?_ ?_ ?_ ?_ ?_ hu01_nadj)
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        exact hPind _ (by assumption) _ (by assumption)
    · intro x hx hne hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hne rfl
      · exact hb3_n0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      · exact hb4_n0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    · intro hadj; exact ha4_n0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    · intro x hx hne hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hne rfl
      · exact hb3_n1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      · exact hb4_n1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    · intro hadj; exact ha4_n1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
  have hE1_le4 : (nb u1 ∩ EvenIdx).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  have hO1_le4 : (nb u1 ∩ OddIdx).card ≤ 4 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
  refine ⟨hsub, ?_⟩
  by_cases hE4 : (nb u1 ∩ EvenIdx).card = 4
  · refine ⟨⟨hE1_ge2, hO1_ge2, by have := card_eq_parts (nb u1); omega⟩, Or.inl hE4⟩
  · by_cases hO4 : (nb u1 ∩ OddIdx).card = 4
    · refine ⟨⟨hE1_ge2, hO1_ge2, by have := card_eq_parts (nb u1); omega⟩, Or.inr (Or.inl hO4)⟩
    · by_cases hE3 : 3 ≤ (nb u1 ∩ EvenIdx).card
      · by_cases hO3 : 3 ≤ (nb u1 ∩ OddIdx).card
        · exact ⟨⟨hE1_ge2, hO1_ge2, by have := card_eq_parts (nb u1); omega⟩, Or.inr (Or.inr ⟨hE3, hO3⟩)⟩
        · exact False.elim (hstar_contra OddIdx EvenIdx (by decide) (by decide) hc_odd hc_even
            (by decide) hD22.2 (by omega) (by omega))
      · exact False.elim (hstar_contra EvenIdx OddIdx (by decide) (by decide) hc_even hc_odd
          (by decide) hD22.1 (by omega) (by omega))

end GraphLemmas

end ForestCoverBipartiteF5K44Close
