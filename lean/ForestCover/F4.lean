-- SPDX-License-Identifier: Apache-2.0
-- Written on the Wall II, Conjecture 40. See the paper for hypotheses and notation.
import ForestCover.Base

set_option maxHeartbeats 4000000
set_option linter.all false

namespace ForestCoverBipartiteF4

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem isAcyclic_induce_insert_of_indep {A : Finset V} (x : V)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v) :
    (G.induce ((insert x A : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  let u0 : ((insert x A : Finset V) : Set V) := c.getVert 0
  let u1 : ((insert x A : Finset V) : Set V) := c.getVert 1
  let u2 : ((insert x A : Finset V) : Set V) := c.getVert 2
  have hadj01 : G.Adj u0.1 u1.1 := c.adj_getVert_succ (by omega : 0 < c.length)
  have hadj12 : G.Adj u1.1 u2.1 := c.adj_getVert_succ (by omega : 1 < c.length)
  have hne01 : u0 ≠ u1 := fun h => G.loopless.irrefl u0.1 (h ▸ hadj01)
  have hne12 : u1 ≠ u2 := fun h => G.loopless.irrefl u1.1 (h ▸ hadj12)
  have hne02 : u0 ≠ u2 := by
    intro h
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hget : ∀ i, i ≤ c.length → c.support[i]? = some (c.getVert i) := by
      intro i hi
      rw [List.getElem?_eq_getElem (by rw [SimpleGraph.Walk.length_support]; omega)]
      congr 1
      exact SimpleGraph.Walk.getVert_eq_support_getElem c hi |>.symm
    have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
    have htail_len : c.support.tail.length = c.length := by
      rw [List.length_tail, hlen_s]; omega

    have hu0 : u0 = c.getVert c.length := by
      dsimp [u0]; rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length]
    have h1 : c.support.tail[1]'(by omega) = u2 := by
      have hidx : c.support.tail[1]'(by omega) = c.support[2]'(by omega) := by
        rw [List.getElem_tail]
      rw [hidx, ← SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)]
    have h2 : c.support.tail[c.length - 1]'(by omega) = u0 := by
      have hidx : c.support.tail[c.length - 1]'(by omega) = c.support[c.length]'(by omega) := by
        rw [List.getElem_tail]; congr 1; omega
      rw [hidx, ← SimpleGraph.Walk.getVert_eq_support_getElem c (le_refl _), ← hu0]
    have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
    have heq_idx : (⟨1, by omega⟩ : Fin c.support.tail.length) = ⟨c.length - 1, by omega⟩ :=
      hinj (by simp [h1, h2, h])
    have : 1 = c.length - 1 := congrArg Fin.val heq_idx
    omega
  have h0_mem : u0.1 = x ∨ u0.1 ∈ A := Finset.mem_insert.mp u0.2
  have h1_mem : u1.1 = x ∨ u1.1 ∈ A := Finset.mem_insert.mp u1.2
  have h2_mem : u2.1 = x ∨ u2.1 ∈ A := Finset.mem_insert.mp u2.2
  rcases h1_mem with h1x | h1A
  · rcases h0_mem with h0x | h0A
    · exact hne01 (Subtype.ext (h0x.trans h1x.symm))
    · rcases h2_mem with h2x | h2A
      · exact hne12 (Subtype.ext (h1x.trans h2x.symm))
      ·
        by_cases h3 : 3 < c.length
        · let u3 := c.getVert 3
          have hadj23 : G.Adj u2.1 u3.1 := c.adj_getVert_succ (by omega : 2 < c.length)
          rcases Finset.mem_insert.mp u3.2 with h3x | h3A
          · have hnodup : c.support.tail.Nodup := hc.support_nodup
            have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
            have htail_len : c.support.tail.length = c.length := by
              rw [List.length_tail, hlen_s]; omega
            have hA1 : c.support.tail[0]'(by omega) = u1 := by
              rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
            have hA3 : c.support.tail[2]'(by omega) = u3 := by
              rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c (by omega)).symm
            have heq : (⟨0, by omega⟩ : Fin c.support.tail.length) = ⟨2, by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hnodup)
                (by simp [hA1, hA3, Subtype.ext (h1x.trans h3x.symm)])
            have hval : (0 : ℕ) = 2 := congrArg Fin.val heq
            omega
          · exact hind u2.1 h2A u3.1 h3A hadj23
        · have hlen3 : c.length = 3 := by omega
          have hadj20 : G.Adj u2.1 u0.1 := by
            have := c.adj_getVert_succ (by omega : 2 < c.length)
            have h30 : c.getVert 3 = u0 := by
              dsimp [u0]; rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
            simpa [h30] using this
          exact hind u2.1 h2A u0.1 h0A hadj20
  · rcases h0_mem with h0x | h0A
    · rcases h2_mem with h2x | h2A
      · exact hne02 (Subtype.ext (h0x.trans h2x.symm))
      · exact hind u1.1 h1A u2.1 h2A hadj12
    · exact hind u0.1 h0A u1.1 h1A hadj01

theorem isAcyclic_induce_insert_of_deg_le_one {T : Finset V} {x : V} (hx : x ∉ T)
    (hT : (G.induce (T : Set V)).IsAcyclic)
    (hdeg : ∀ y ∈ T, ∀ z ∈ T, G.Adj x y → G.Adj x z → y = z) :
    (G.induce ((insert x T : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  let x' : ((insert x T : Finset V) : Set V) := ⟨x, Finset.mem_insert_self x T⟩
  by_cases hmem : x' ∈ c.support
  · let c' := c.rotate x' hmem
    have hc' : c'.IsCycle := hc.rotate hmem
    have hlen : 3 ≤ c'.length := hc'.three_le_length
    let u1 := c'.getVert 1
    let uL := c'.getVert (c'.length - 1)
    have h0 : c'.getVert 0 = x' := SimpleGraph.Walk.getVert_zero c'
    have hL : c'.getVert c'.length = x' := SimpleGraph.Walk.getVert_length c'
    have hadj1 : G.Adj x u1.1 := by
      have := c'.adj_getVert_succ (by omega : 0 < c'.length)
      simpa [h0, x'] using this
    have hadjL : G.Adj x uL.1 := by
      have := c'.adj_getVert_succ (by omega : c'.length - 1 < c'.length)
      have hsucc : c'.length - 1 + 1 = c'.length := by omega
      rw [hsucc, hL] at this
      exact SimpleGraph.Adj.symm this
    have hu1T : u1.1 ∈ T := by
      rcases Finset.mem_insert.mp u1.2 with h1x | h1T
      · rw [h1x] at hadj1; exact False.elim (G.loopless.irrefl x hadj1)
      · exact h1T
    have huLT : uL.1 ∈ T := by
      rcases Finset.mem_insert.mp uL.2 with hLx | hLT
      · rw [hLx] at hadjL; exact False.elim (G.loopless.irrefl x hadjL)
      · exact hLT
    have heq_u : u1 = uL := Subtype.ext (hdeg u1.1 hu1T uL.1 huLT hadj1 hadjL)
    have hnodup : c'.support.tail.Nodup := hc'.support_nodup
    have hlen_s : c'.support.length = c'.length + 1 := SimpleGraph.Walk.length_support c'
    have htail_len : c'.support.tail.length = c'.length := by
      rw [List.length_tail, hlen_s]; omega
    have hA1 : c'.support.tail[0]'(by omega) = u1 := by
      rw [List.getElem_tail]; exact (SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega)).symm
    have hAL : c'.support.tail[c'.length - 2]'(by omega) = uL := by
      have hget := SimpleGraph.Walk.getVert_eq_support_getElem c' (by omega : c'.length - 1 ≤ c'.length)
      rw [List.getElem_tail]
      have hidx : c'.length - 2 + 1 = c'.length - 1 := by omega
      simp only [hidx]
      exact hget.symm
    have heq_idx : (⟨0, by omega⟩ : Fin c'.support.tail.length) = ⟨c'.length - 2, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hA1, hAL, heq_u])
    have : 0 = c'.length - 2 := congrArg Fin.val heq_idx
    omega
  ·
    have hvT : v.1 ∈ T := by
      rcases Finset.mem_insert.mp v.2 with hvx | hvT
      · exfalso; apply hmem
        have : v = x' := Subtype.ext hvx
        rw [← this]; exact SimpleGraph.Walk.start_mem_support c
      · exact hvT

    have liftWalk : ∀ {a b : ((insert x T : Finset V) : Set V)}
        (w : (G.induce ((insert x T : Finset V) : Set V)).Walk a b)
        (ha : a.1 ∈ T) (hb : b.1 ∈ T) (hxw : x' ∉ w.support),
        ∃ w' : (G.induce (T : Set V)).Walk ⟨a.1, ha⟩ ⟨b.1, hb⟩,
          w'.support.map Subtype.val = w.support.map Subtype.val ∧ w'.length = w.length := by
      intro a b w
      induction w with
      | nil =>
        intro ha _ _
        exact ⟨SimpleGraph.Walk.nil, rfl, rfl⟩
      | @cons a b c_end hadj tail ih =>
        intro ha hc_end hxw
        have hbT : b.1 ∈ T := by
          rcases Finset.mem_insert.mp b.2 with hbx | hbT
          · exfalso; apply hxw
            have : b = x' := Subtype.ext hbx
            rw [← this]; simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support]
          · exact hbT
        have hxtail : x' ∉ tail.support := fun h => hxw (by simp [SimpleGraph.Walk.support_cons, h])
        obtain ⟨w', hsupp, hlen'⟩ := ih hbT hc_end hxtail
        exact ⟨SimpleGraph.Walk.cons (show (G.induce (T : Set V)).Adj ⟨a.1, ha⟩ ⟨b.1, hbT⟩ from hadj) w',
          by simp [SimpleGraph.Walk.support_cons, hsupp],
          by simp [hlen']⟩
    obtain ⟨cT, hsupp, hlen'⟩ := liftWalk c hvT hvT hmem
    apply hT cT
    have hnodup_val : cT.support.tail.Nodup := by
      have h1 : (c.support.tail.map Subtype.val).Nodup :=
        hc.support_nodup.map (fun _ _ h => Subtype.ext h)
      have h2 : cT.support.tail.map Subtype.val = c.support.tail.map Subtype.val := by
        cases hcs : c.support with
        | nil => simp [SimpleGraph.Walk.support_ne_nil] at hcs
        | cons hd tl =>
          cases hts : cT.support with
          | nil => simp [SimpleGraph.Walk.support_ne_nil] at hts
          | cons hd' tl' =>
            rw [hcs, hts] at hsupp
            simpa using congrArg List.tail hsupp
      rw [← h2] at h1
      exact h1.of_map Subtype.val
    have hlen3 : 3 ≤ cT.length := by rw [hlen']; exact hc.three_le_length
    have hne_nil : cT ≠ SimpleGraph.Walk.nil := by
      intro hnil; rw [hnil] at hlen3; simp at hlen3

    let ι : (G.induce (T : Set V)) →g (G.induce ((insert x T : Finset V) : Set V)) :=
      ⟨fun u => ⟨u.1, Finset.mem_insert_of_mem u.2⟩, fun h => h⟩
    have hmap_eq : cT.map ι = c := by

      have hs : (cT.map ι).support = c.support := by
        apply List.ext_getElem
        · rw [SimpleGraph.Walk.support_map, List.length_map, SimpleGraph.Walk.length_support,
            SimpleGraph.Walk.length_support, hlen']
        · intro i h1 h2
          have h1' : i < (cT.support.map Subtype.val).length := by
            simpa [SimpleGraph.Walk.support_map] using h1
          have h2' : i < (c.support.map Subtype.val).length := by simpa using h2
          have hval : (cT.support.map Subtype.val)[i]'h1' = (c.support.map Subtype.val)[i]'h2' := by
            simp only [hsupp]
          simp only [List.getElem_map] at hval
          simp only [SimpleGraph.Walk.support_map, List.getElem_map]
          exact Subtype.ext hval
      exact SimpleGraph.Walk.ext_support hs
    have hedg : cT.edges.Nodup := by
      have h1 : (cT.map ι).edges.Nodup := by rw [hmap_eq]; exact hc.edges_nodup
      rw [SimpleGraph.Walk.edges_map] at h1
      exact h1.of_map _
    exact ⟨⟨⟨hedg⟩, hne_nil⟩, hnodup_val⟩

theorem indep_le_three_of_connected_forest_le_four [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 4)
    {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card ≤ 3 := by
  by_contra hgt
  push Not at hgt

  have hne_univ : I ≠ Finset.univ := by
    intro huniv
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hconn u v
    cases w with
    | nil => exact huv rfl
    | cons hadj _ =>
      exact hI u (huniv ▸ Finset.mem_univ u) _ (huniv ▸ Finset.mem_univ _) hadj
  obtain ⟨x, hx⟩ : ∃ x : V, x ∉ I := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  have hacyc : (G.induce ((insert x I : Finset V) : Set V)).IsAcyclic :=
    isAcyclic_induce_insert_of_indep G x hI
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hbdd : BddAbove Sf := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨S, rfl, _⟩
    exact Finset.card_le_univ S
  have hle : (insert x I).card ≤ sSup Sf :=
    le_csSup hbdd ⟨insert x I, rfl, hacyc⟩
  have hcard : (insert x I).card = I.card + 1 := Finset.card_insert_of_notMem hx
  omega

theorem path_append_cons_of_disjoint {a b c d : V}
    (w1 : G.Walk a b) (w2 : G.Walk c d)
    (h1 : w1.IsPath) (h2 : w2.IsPath)
    (hdisj : Disjoint w1.support.toFinset w2.support.toFinset)
    (hadj : G.Adj b c) :
    (w1.append (SimpleGraph.Walk.cons hadj w2)).IsPath ∧
      (w1.append (SimpleGraph.Walk.cons hadj w2)).support.toFinset =
        w1.support.toFinset ∪ w2.support.toFinset := by
  have hsupp : (w1.append (SimpleGraph.Walk.cons hadj w2)).support = w1.support ++ w2.support := by
    rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_cons, List.tail_cons]
  constructor
  · rw [SimpleGraph.Walk.isPath_def, hsupp, List.nodup_append]
    refine ⟨h1.support_nodup, h2.support_nodup, ?_⟩
    intro x hx1 y hy2 heq
    subst heq
    exact Finset.disjoint_left.mp hdisj
      (List.mem_toFinset.mpr hx1) (List.mem_toFinset.mpr hy2)
  · rw [hsupp, List.toFinset_append]

def IsPathCoverOf (X : Finset V) (F : Finset (Finset V)) : Prop :=
  (∀ S ∈ F, S.Nonempty) ∧
  (∀ S ∈ F, S ⊆ X) ∧
  (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
  (∀ v ∈ X, ∃ S ∈ F, v ∈ S) ∧
  (∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S)

theorem exists_pathCover_of_indep_le (X : Finset V) (k : ℕ)
    (hind : ∀ I : Finset V, I ⊆ X → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ k) :
    ∃ F : Finset (Finset V), IsPathCoverOf G X F ∧ F.card ≤ k := by
  classical

  have hex : ∃ m : ℕ, ∃ F : Finset (Finset V), IsPathCoverOf G X F ∧ F.card = m := by
    refine ⟨(X.image (fun v => ({v} : Finset V))).card, X.image (fun v => ({v} : Finset V)), ?_, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.singleton_nonempty v
    · intro S hS
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hS
      exact Finset.singleton_subset_iff.mpr hv
    · intro S hS T hT hne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
      have huv : u ≠ v := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr huv
    · intro v hv
      exact ⟨{v}, Finset.mem_image_of_mem _ hv, Finset.mem_singleton_self v⟩
    · intro S hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  let m0 := Nat.find hex
  obtain ⟨F, hF, hFcard⟩ := Nat.find_spec hex
  have hmin : ∀ F' : Finset (Finset V), IsPathCoverOf G X F' → F.card ≤ F'.card := by
    intro F' hF'
    rw [hFcard]
    exact Nat.find_min' hex ⟨F', hF', rfl⟩

  choose start stop w hw_path hw_supp using hF.2.2.2.2

  by_cases hFempty : F = ∅
  · exact ⟨F, hF, by simp [hFempty]⟩
  · have hFnonempty : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
    obtain ⟨S0, hS0⟩ := hFnonempty
    let v0 : V := start S0 hS0
    let startOf : Finset V → V := fun S => if hS : S ∈ F then start S hS else v0
    have hstart_mem : ∀ S (hS : S ∈ F), startOf S ∈ S := by
      intro S hS
      have hmem : start S hS ∈ (w S hS).support.toFinset :=
        List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support (w S hS))
      rw [hw_supp S hS] at hmem
      simpa [startOf, hS] using hmem
    have hinj : Set.InjOn startOf (F : Set (Finset V)) := by
      intro S hS T hT heq
      by_contra hne
      have hdisj := hF.2.2.1 S hS T hT hne
      exact Finset.disjoint_left.mp hdisj (hstart_mem S hS) (heq ▸ hstart_mem T hT)
    let I : Finset V := F.image startOf
    have hIcard : I.card = F.card := Finset.card_image_of_injOn hinj
    have hIsub : I ⊆ X := by
      intro u hu
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
      exact hF.2.1 S hS (hstart_mem S hS)
    have hIind : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv
      have hST : S ≠ T := by
        intro heq; subst heq; exact G.loopless.irrefl _ hadj
      have hdisj : Disjoint S T := hF.2.2.1 S hS T hT hST
      have hadj' : G.Adj (start S hS) (start T hT) := by
        simpa [startOf, dif_pos hS, dif_pos hT] using hadj

      have hrev_supp : (w S hS).reverse.support.toFinset = S := by
        rw [SimpleGraph.Walk.support_reverse, List.toFinset_reverse, hw_supp S hS]
      have hdisj_w : Disjoint (w S hS).reverse.support.toFinset (w T hT).support.toFinset := by
        rw [hrev_supp, hw_supp T hT]; exact hdisj
      obtain ⟨hmerge_path, hmerge_supp⟩ :=
        path_append_cons_of_disjoint G (w S hS).reverse (w T hT)
          (hw_path S hS).reverse (hw_path T hT) hdisj_w hadj'
      rw [hrev_supp, hw_supp T hT] at hmerge_supp

      let F' : Finset (Finset V) := insert (S ∪ T) ((F.erase S).erase T)
      have hF'cov : IsPathCoverOf G X F' := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU'
          · exact (hF.1 S hS).mono Finset.subset_union_left
          · exact hF.1 U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU'))
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU'
          · exact Finset.union_subset (hF.2.1 S hS) (hF.2.1 T hT)
          · exact hF.2.1 U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU'))
        · intro U hU W hW hUW
          rcases Finset.mem_insert.mp hU with rfl | hU' <;>
            rcases Finset.mem_insert.mp hW with rfl | hW'
          · exact False.elim (hUW rfl)
          · have hWmem : W ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW')
            have hWneT : W ≠ T := Finset.ne_of_mem_erase hW'
            have hWneS : W ≠ S := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hW')
            exact Finset.disjoint_union_left.mpr
              ⟨hF.2.2.1 S hS W hWmem hWneS.symm, hF.2.2.1 T hT W hWmem hWneT.symm⟩
          · have hUmem : U ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU')
            have hUneT : U ≠ T := Finset.ne_of_mem_erase hU'
            have hUneS : U ≠ S := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hU')
            exact Finset.disjoint_union_right.mpr
              ⟨hF.2.2.1 U hUmem S hS hUneS, hF.2.2.1 U hUmem T hT hUneT⟩
          · exact hF.2.2.1 U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU'))
              W (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW')) hUW
        · intro x hx
          obtain ⟨U, hU, hxU⟩ := hF.2.2.2.1 x hx
          by_cases hUS : U = S
          · exact ⟨S ∪ T, Finset.mem_insert_self _ _, Finset.mem_union_left T (hUS ▸ hxU)⟩
          · by_cases hUT : U = T
            · exact ⟨S ∪ T, Finset.mem_insert_self _ _, Finset.mem_union_right S (hUT ▸ hxU)⟩
            · exact ⟨U, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hUT, Finset.mem_erase.mpr ⟨hUS, hU⟩⟩), hxU⟩
        · intro U hU
          rcases Finset.mem_insert.mp hU with rfl | hU'
          · exact ⟨stop S hS, stop T hT, _, hmerge_path, hmerge_supp⟩
          · exact hF.2.2.2.2 U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU'))
      have hcard_lt : F'.card < F.card := by
        have h1 : F'.card ≤ ((F.erase S).erase T).card + 1 := Finset.card_insert_le _ _
        have hTmem : T ∈ F.erase S := Finset.mem_erase.mpr ⟨hST.symm, hT⟩
        have h2 : ((F.erase S).erase T).card + 1 = (F.erase S).card := Finset.card_erase_add_one hTmem
        have h3 : (F.erase S).card + 1 = F.card := Finset.card_erase_add_one hS
        omega
      exact absurd (hmin F' hF'cov) (by omega)
    exact ⟨F, hF, hIcard ▸ hind I hIsub hIind⟩

theorem reroot_path_ending_at {x y u : V} (w : G.Walk x y) (hw : w.IsPath)
    (hcyc : x = y ∨ G.Adj x y) (hu : u ∈ w.support.toFinset) :
    ∃ z : V, ∃ w' : G.Walk z u, w'.IsPath ∧ w'.support.toFinset = w.support.toFinset := by
  have hu' : u ∈ w.support := List.mem_toFinset.mp hu
  by_cases huy : u = y
  · subst huy; exact ⟨x, w, hw, rfl⟩
  · rcases hcyc with rfl | hxy
    ·
      cases w with
      | nil => simp at hu'; exact False.elim (huy hu')
      | cons h tail =>
        exfalso
        have hnodup := hw.support_nodup
        simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 (SimpleGraph.Walk.end_mem_support tail)
    ·
      let w1 := w.takeUntil u hu'
      let w2 := w.dropUntil u hu'
      have hspec : w1.append w2 = w := SimpleGraph.Walk.take_spec w hu'
      have hw1_path : w1.IsPath := hw.takeUntil hu'

      cases hw2_eq : w2 with
      | nil => exact False.elim (huy rfl)
      | @cons _ u' _ hadj_u w2' =>
        have hw2_path : (SimpleGraph.Walk.cons hadj_u w2').IsPath := by
          rw [← hw2_eq]; exact hw.dropUntil hu'
        have hw2'_path : w2'.IsPath := hw2_path.of_cons

        have hsupp_eq : w.support = w1.support ++ w2'.support := by
          have := congrArg SimpleGraph.Walk.support hspec
          rw [SimpleGraph.Walk.support_append, hw2_eq, SimpleGraph.Walk.support_cons,
            List.tail_cons] at this
          exact this.symm
        have hnodup_cat : (w1.support ++ w2'.support).Nodup := hsupp_eq ▸ hw.support_nodup
        have hdisj : Disjoint w2'.support.toFinset w1.support.toFinset := by
          rw [Finset.disjoint_left]
          intro a ha2 ha1
          have hna := (List.nodup_append.mp hnodup_cat).2.2
          exact hna a (List.mem_toFinset.mp ha1) a (List.mem_toFinset.mp ha2) rfl
        obtain ⟨hpath', hsupp'⟩ :=
          path_append_cons_of_disjoint G w2' w1 hw2'_path hw1_path hdisj (SimpleGraph.Adj.symm hxy)
        refine ⟨u', w2'.append (SimpleGraph.Walk.cons (SimpleGraph.Adj.symm hxy) w1), hpath', ?_⟩
        rw [hsupp', hsupp_eq, List.toFinset_append, Finset.union_comm]

theorem pathCover_add_one_le_indep_of_connected [Nonempty V]
    (hconn : G.Connected)
    (hp2 : 2 ≤ sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}) :
    ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
      sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
        (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
        (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
        ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} + 1 ≤ I.card := by
  classical
  set Sp : Set ℕ := {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
    (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
    (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
    ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
  have hSp_ne : Sp.Nonempty := by
    refine ⟨(Finset.univ.image (fun v : V => ({v} : Finset V))).card,
      Finset.univ.image (fun v : V => ({v} : Finset V)), rfl, ?_, ?_, ?_⟩
    · intro S hS T hT hne
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hT
      exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
    · intro v; exact ⟨{v}, Finset.mem_image_of_mem _ (Finset.mem_univ v), Finset.mem_singleton_self v⟩
    · intro S hS
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS
      exact ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp⟩
  have hp_mem : sInf Sp ∈ Sp := Nat.sInf_mem hSp_ne
  obtain ⟨F, hFcard, hFdisj, hFcov, hFpath⟩ := hp_mem
  have hmin : ∀ F' : Finset (Finset V),
      (∀ S ∈ F', ∀ T ∈ F', S ≠ T → Disjoint S T) →
      (∀ v : V, ∃ S ∈ F', v ∈ S) →
      (∀ S ∈ F', ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S) →
      F.card ≤ F'.card := by
    intro F' h1 h2 h3
    rw [hFcard]
    exact Nat.sInf_le ⟨F', rfl, h1, h2, h3⟩

  have hno_merge : ∀ S ∈ F, ∀ T ∈ F, S ≠ T →
      ¬ (∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S ∪ T) := by
    intro S hS T hT hST ⟨x, y, w, hw_p, hw_s⟩
    let F' : Finset (Finset V) := insert (S ∪ T) ((F.erase S).erase T)
    have hcard_lt : F'.card < F.card := by
      have h1 : F'.card ≤ ((F.erase S).erase T).card + 1 := Finset.card_insert_le _ _
      have hTmem : T ∈ F.erase S := Finset.mem_erase.mpr ⟨hST.symm, hT⟩
      have h2 : ((F.erase S).erase T).card + 1 = (F.erase S).card := Finset.card_erase_add_one hTmem
      have h3 : (F.erase S).card + 1 = F.card := Finset.card_erase_add_one hS
      omega
    have hF'ge := hmin F'
      (by
        intro U hU W hW hUW
        rcases Finset.mem_insert.mp hU with rfl | hU' <;>
          rcases Finset.mem_insert.mp hW with rfl | hW'
        · exact False.elim (hUW rfl)
        · have hWmem : W ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW')
          exact Finset.disjoint_union_left.mpr
            ⟨hFdisj S hS W hWmem (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hW')).symm,
             hFdisj T hT W hWmem (Finset.ne_of_mem_erase hW').symm⟩
        · have hUmem : U ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU')
          exact Finset.disjoint_union_right.mpr
            ⟨hFdisj U hUmem S hS (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hU')),
             hFdisj U hUmem T hT (Finset.ne_of_mem_erase hU')⟩
        · exact hFdisj U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU'))
            W (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hW')) hUW)
      (by
        intro v
        obtain ⟨U, hU, hvU⟩ := hFcov v
        by_cases hUS : U = S
        · exact ⟨S ∪ T, Finset.mem_insert_self _ _, Finset.mem_union_left T (hUS ▸ hvU)⟩
        · by_cases hUT : U = T
          · exact ⟨S ∪ T, Finset.mem_insert_self _ _, Finset.mem_union_right S (hUT ▸ hvU)⟩
          · exact ⟨U, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hUT, Finset.mem_erase.mpr ⟨hUS, hU⟩⟩), hvU⟩)
      (by
        intro U hU
        rcases Finset.mem_insert.mp hU with rfl | hU'
        · exact ⟨x, y, w, hw_p, hw_s⟩
        · exact hFpath U (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hU')))
    omega
  choose start stop w hw_path hw_supp using hFpath
  have hFcard2 : 2 ≤ F.card := by omega
  obtain ⟨v0⟩ := ‹Nonempty V›
  let startOf : Finset V → V := fun S => if hS : S ∈ F then start S hS else v0
  have hstart_mem : ∀ S (hS : S ∈ F), startOf S ∈ S := by
    intro S hS
    have hmem : start S hS ∈ (w S hS).support.toFinset :=
      List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support (w S hS))
    rw [hw_supp S hS] at hmem
    simpa [startOf, hS] using hmem
  have hstop_mem : ∀ S (hS : S ∈ F), stop S hS ∈ S := by
    intro S hS
    have hmem : stop S hS ∈ (w S hS).support.toFinset :=
      List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support (w S hS))
    rwa [hw_supp S hS] at hmem

  by_cases hex_open : ∃ S, ∃ hS : S ∈ F, start S hS ≠ stop S hS ∧ ¬ G.Adj (start S hS) (stop S hS)
  · obtain ⟨S0, hS0, hne0, hnadj0⟩ := hex_open
    have hinj : Set.InjOn startOf (F : Set (Finset V)) := by
      intro S hS T hT heq
      by_contra hne
      exact Finset.disjoint_left.mp (hFdisj S hS T hT hne) (hstart_mem S hS) (heq ▸ hstart_mem T hT)
    let I0 : Finset V := F.image startOf
    have hstop_notMem : stop S0 hS0 ∉ I0 := by
      intro hmem
      obtain ⟨T, hT, hTeq⟩ := Finset.mem_image.mp hmem
      by_cases hTS : T = S0
      · subst hTS
        have : start T hT = stop T hS0 := by simpa [startOf, dif_pos hT] using hTeq
        exact hne0 this
      · exact Finset.disjoint_left.mp (hFdisj T hT S0 hS0 hTS)
          (hstart_mem T hT) (hTeq ▸ hstop_mem S0 hS0)
    refine ⟨insert (stop S0 hS0) I0, ?_, ?_⟩
    ·
      have hstart_no_adj : ∀ S (hS : S ∈ F), ∀ T (hT : T ∈ F), S ≠ T →
          ¬ G.Adj (start S hS) (start T hT) := by
        intro S hS T hT hST hadj
        have hrev_supp : (w S hS).reverse.support.toFinset = S := by
          rw [SimpleGraph.Walk.support_reverse, List.toFinset_reverse, hw_supp S hS]
        have hdisj_w : Disjoint (w S hS).reverse.support.toFinset (w T hT).support.toFinset := by
          rw [hrev_supp, hw_supp T hT]; exact hFdisj S hS T hT hST
        obtain ⟨hp, hs⟩ := path_append_cons_of_disjoint G (w S hS).reverse (w T hT)
          (hw_path S hS).reverse (hw_path T hT) hdisj_w hadj
        rw [hrev_supp, hw_supp T hT] at hs
        exact hno_merge S hS T hT hST ⟨_, _, _, hp, hs⟩
      have hstop_no_adj : ∀ T (hT : T ∈ F), T ≠ S0 → ¬ G.Adj (stop S0 hS0) (start T hT) := by
        intro T hT hTS hadj
        have hdisj_w : Disjoint (w S0 hS0).support.toFinset (w T hT).support.toFinset := by
          rw [hw_supp S0 hS0, hw_supp T hT]; exact hFdisj S0 hS0 T hT hTS.symm
        obtain ⟨hp, hs⟩ := path_append_cons_of_disjoint G (w S0 hS0) (w T hT)
          (hw_path S0 hS0) (hw_path T hT) hdisj_w hadj
        rw [hw_supp S0 hS0, hw_supp T hT] at hs
        exact hno_merge S0 hS0 T hT hTS.symm ⟨_, _, _, hp, hs⟩
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact G.loopless.irrefl _ hadj
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv'
        by_cases hTS : T = S0
        · subst hTS; exact hnadj0 (SimpleGraph.Adj.symm (by simpa [startOf, dif_pos hT] using hadj))
        · exact hstop_no_adj T hT hTS (by simpa [startOf, dif_pos hT] using hadj)
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hu'
        by_cases hTS : T = S0
        · subst hTS; exact hnadj0 (by simpa [startOf, dif_pos hT] using hadj)
        · exact hstop_no_adj T hT hTS (SimpleGraph.Adj.symm (by simpa [startOf, dif_pos hT] using hadj))
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hu'
        obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hv'
        have hST : S ≠ T := fun h => by subst h; exact G.loopless.irrefl _ hadj
        exact hstart_no_adj S hS T hT hST (by simpa [startOf, dif_pos hS, dif_pos hT] using hadj)
    · rw [Finset.card_insert_of_notMem hstop_notMem, Finset.card_image_of_injOn hinj, hFcard]
  ·
    exfalso
    push Not at hex_open
    have hall_cyc : ∀ S (hS : S ∈ F), start S hS = stop S hS ∨ G.Adj (start S hS) (stop S hS) := by
      intro S hS
      by_cases heq : start S hS = stop S hS
      · exact Or.inl heq
      · exact Or.inr (hex_open S hS heq)

    obtain ⟨S1, hS1, S2, hS2, hS12⟩ : ∃ S1 ∈ F, ∃ S2 ∈ F, S1 ≠ S2 := by
      exact Finset.one_lt_card.mp (by omega)
    obtain ⟨p_walk⟩ := hconn (start S1 hS1) (start S2 hS2)

    have hex_edge : ∀ {a b : V} (p : G.Walk a b), a ∈ S1 → b ∉ S1 →
        ∃ u ∈ S1, ∃ v, v ∉ S1 ∧ G.Adj u v := by
      intro a b p
      induction p with
      | nil => intro ha hb; exact False.elim (hb ha)
      | @cons a c b hac tail ih =>
        intro ha hb
        by_cases hc : c ∈ S1
        · exact ih hc hb
        · exact ⟨a, ha, c, hc, hac⟩
    have hstart1 : start S1 hS1 ∈ S1 := by
      have hm : start S1 hS1 ∈ (w S1 hS1).support.toFinset :=
        List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
      rwa [hw_supp S1 hS1] at hm
    have hstart2_not : start S2 hS2 ∉ S1 := by
      have hstart2 : start S2 hS2 ∈ S2 := by
        have hm : start S2 hS2 ∈ (w S2 hS2).support.toFinset :=
          List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
        rwa [hw_supp S2 hS2] at hm
      exact Finset.disjoint_right.mp (hFdisj S1 hS1 S2 hS2 hS12) hstart2
    obtain ⟨u, huS1, v, hv_not, huv⟩ := hex_edge p_walk hstart1 hstart2_not
    obtain ⟨T, hT, hvT⟩ := hFcov v
    have hS1T : S1 ≠ T := fun h => hv_not (h ▸ hvT)
    obtain ⟨z1, w1, hw1_p, hw1_s⟩ :=
      reroot_path_ending_at G (w S1 hS1) (hw_path S1 hS1) (hall_cyc S1 hS1)
        (by rw [hw_supp S1 hS1]; exact huS1)
    obtain ⟨z2, w2, hw2_p, hw2_s⟩ :=
      reroot_path_ending_at G (w T hT) (hw_path T hT) (hall_cyc T hT)
        (by rw [hw_supp T hT]; exact hvT)
    rw [hw_supp S1 hS1] at hw1_s
    rw [hw_supp T hT] at hw2_s
    have hw2_rev_s : w2.reverse.support.toFinset = T := by
      rw [SimpleGraph.Walk.support_reverse, List.toFinset_reverse, hw2_s]
    have hdisj_w : Disjoint w1.support.toFinset w2.reverse.support.toFinset := by
      rw [hw1_s, hw2_rev_s]; exact hFdisj S1 hS1 T hT hS1T
    obtain ⟨hp, hs⟩ :=
      path_append_cons_of_disjoint G w1 w2.reverse hw1_p hw2_p.reverse hdisj_w huv
    rw [hw1_s, hw2_rev_s] at hs
    exact hno_merge S1 hS1 T hT hS1T ⟨z1, z2, _, hp, hs⟩

theorem isAcyclic_induce_insert_two_of_common_nbr_le_one {A : Finset V} {x y : V}
    (hxA : x ∉ A) (hyA : y ∉ A) (hxy : x ≠ y) (hnadj_xy : ¬ G.Adj x y)
    (hind : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hcomm : ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj x a1 → G.Adj y a1 → G.Adj x a2 → G.Adj y a2 → a1 = a2) :
    (G.induce ((insert x (insert y A) : Finset V) : Set V)).IsAcyclic := by
  intro v c hc
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnodup : c.support.tail.Nodup := hc.support_nodup
  have hlen_s : c.support.length = c.length + 1 := SimpleGraph.Walk.length_support c
  have htail_len : c.support.tail.length = c.length := by
    rw [List.length_tail, hlen_s]; omega

  have hget_ne : ∀ i j, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → i ≠ j →
      c.getVert i ≠ c.getVert j := by
    intro i j hi1 hi2 hj1 hj2 hij heq
    have hAi : c.support.tail[i - 1]'(by omega) = c.getVert i := by
      rw [List.getElem_tail]
      simpa [Nat.sub_add_cancel hi1] using (SimpleGraph.Walk.getVert_eq_support_getElem c hi2).symm
    have hAj : c.support.tail[j - 1]'(by omega) = c.getVert j := by
      rw [List.getElem_tail]
      simpa [Nat.sub_add_cancel hj1] using (SimpleGraph.Walk.getVert_eq_support_getElem c hj2).symm
    have hidx : (⟨i - 1, by omega⟩ : Fin c.support.tail.length) = ⟨j - 1, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hnodup) (by simp [hAi, hAj, heq])
    have : i - 1 = j - 1 := congrArg Fin.val hidx
    omega

  have hside : ∀ u : ((insert x (insert y A) : Finset V) : Set V),
      (u.1 = x ∨ u.1 = y) ∨ u.1 ∈ A := by
    intro u
    rcases Finset.mem_insert.mp u.2 with hux | hu'
    · exact Or.inl (Or.inl hux)
    · rcases Finset.mem_insert.mp hu' with huy | huA
      · exact Or.inl (Or.inr huy)
      · exact Or.inr huA
  have hno_xy : ∀ u w : ((insert x (insert y A) : Finset V) : Set V),
      (u.1 = x ∨ u.1 = y) → (w.1 = x ∨ w.1 = y) → ¬ G.Adj u.1 w.1 := by
    intro u w hu hw hadj
    rcases hu with hux | huy <;> rcases hw with hwx | hwy
    · exact G.loopless.irrefl _ (by rwa [hux, hwx] at hadj)
    · exact hnadj_xy (by rwa [hux, hwy] at hadj)
    · exact hnadj_xy (SimpleGraph.Adj.symm (by rwa [huy, hwx] at hadj))
    · exact G.loopless.irrefl _ (by rwa [huy, hwy] at hadj)
  have halt : ∀ i, i < c.length →
      (((c.getVert i).1 = x ∨ (c.getVert i).1 = y) ↔ (c.getVert (i + 1)).1 ∈ A) := by
    intro i hi
    have hadj : G.Adj (c.getVert i).1 (c.getVert (i + 1)).1 := c.adj_getVert_succ hi
    constructor
    · intro h1
      rcases hside (c.getVert (i + 1)) with h2 | h2
      · exact False.elim (hno_xy _ _ h1 h2 hadj)
      · exact h2
    · intro h2
      rcases hside (c.getVert i) with h1 | h1
      · exact h1
      · exact False.elim (hind _ h1 _ h2 hadj)
  have halt' : ∀ i, i < c.length →
      ((c.getVert i).1 ∈ A ↔ ((c.getVert (i + 1)).1 = x ∨ (c.getVert (i + 1)).1 = y)) := by
    intro i hi
    have hadj : G.Adj (c.getVert i).1 (c.getVert (i + 1)).1 := c.adj_getVert_succ hi
    constructor
    · intro h1
      rcases hside (c.getVert (i + 1)) with h2 | h2
      · exact h2
      · exact False.elim (hind _ h1 _ h2 hadj)
    · intro h2
      rcases hside (c.getVert i) with h1 | h1
      · exact False.elim (hno_xy _ _ h1 h2 hadj)
      · exact h1

  have hlen_le4 : c.length ≤ 4 := by
    by_contra hgt
    push Not at hgt
    have hthree : ∀ i j k, 1 ≤ i → i ≤ c.length → 1 ≤ j → j ≤ c.length → 1 ≤ k → k ≤ c.length →
        i ≠ j → i ≠ k → j ≠ k →
        ((c.getVert i).1 = x ∨ (c.getVert i).1 = y) →
        ((c.getVert j).1 = x ∨ (c.getVert j).1 = y) →
        ((c.getVert k).1 = x ∨ (c.getVert k).1 = y) → False := by
      intro i j k hi1 hi2 hj1 hj2 hk1 hk2 hij hik hjk hi hj hk
      rcases hi with hix | hiy <;> rcases hj with hjx | hjy <;> rcases hk with hkx | hky
      · exact hget_ne i j hi1 hi2 hj1 hj2 hij (Subtype.ext (hix.trans hjx.symm))
      · exact hget_ne i j hi1 hi2 hj1 hj2 hij (Subtype.ext (hix.trans hjx.symm))
      · exact hget_ne i k hi1 hi2 hk1 hk2 hik (Subtype.ext (hix.trans hkx.symm))
      · exact hget_ne j k hj1 hj2 hk1 hk2 hjk (Subtype.ext (hjy.trans hky.symm))
      · exact hget_ne j k hj1 hj2 hk1 hk2 hjk (Subtype.ext (hjx.trans hkx.symm))
      · exact hget_ne i k hi1 hi2 hk1 hk2 hik (Subtype.ext (hiy.trans hky.symm))
      · exact hget_ne i j hi1 hi2 hj1 hj2 hij (Subtype.ext (hiy.trans hjy.symm))
      · exact hget_ne i j hi1 hi2 hj1 hj2 hij (Subtype.ext (hiy.trans hjy.symm))
    rcases hside (c.getVert 1) with h1 | h1
    · have h2 : (c.getVert 2).1 ∈ A := (halt 1 (by omega)).mp h1
      have h3 := (halt' 2 (by omega)).mp h2
      have h4 : (c.getVert 4).1 ∈ A := (halt 3 (by omega)).mp h3
      have h5 := (halt' 4 (by omega)).mp h4
      exact hthree 1 3 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) h1 h3 h5
    · have h2 := (halt' 1 (by omega)).mp h1
      have h3 : (c.getVert 3).1 ∈ A := (halt 2 (by omega)).mp h2
      have h4 := (halt' 3 (by omega)).mp h3

      have h0 := (halt 0 (by omega)).mpr h1
      have hL : (c.getVert c.length).1 = x ∨ (c.getVert c.length).1 = y := by
        rwa [SimpleGraph.Walk.getVert_length, ← SimpleGraph.Walk.getVert_zero c]
      exact hthree 2 4 c.length (by omega) (by omega) (by omega) (by omega) (by omega) (le_refl _)
        (by omega) (by omega) (by omega) h2 h4 hL

  have hlen4 : c.length = 4 := by
    by_contra hne4
    have hlen3 : c.length = 3 := by omega
    have h30 : c.getVert 3 = c.getVert 0 := by
      rw [← hlen3, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
    rcases hside (c.getVert 0) with h0 | h0
    · have h1 := (halt 0 (by omega)).mp h0
      have h2 := (halt' 1 (by omega)).mp h1
      have h3 := (halt 2 (by omega)).mp h2
      rw [h30] at h3
      rcases h0 with hx0 | hy0
      · exact hxA (hx0 ▸ h3)
      · exact hyA (hy0 ▸ h3)
    · have h1 := (halt' 0 (by omega)).mp h0
      have h2 := (halt 1 (by omega)).mp h1
      have h3 := (halt' 2 (by omega)).mp h2
      rw [h30] at h3
      rcases h3 with hx0 | hy0
      · exact hxA (hx0 ▸ h0)
      · exact hyA (hy0 ▸ h0)

  have h40 : c.getVert 4 = c.getVert 0 := by
    rw [← hlen4, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
  have hadj01 : G.Adj (c.getVert 0).1 (c.getVert 1).1 := c.adj_getVert_succ (by omega)
  have hadj12 : G.Adj (c.getVert 1).1 (c.getVert 2).1 := c.adj_getVert_succ (by omega)
  have hadj23 : G.Adj (c.getVert 2).1 (c.getVert 3).1 := c.adj_getVert_succ (by omega)
  have hadj30 : G.Adj (c.getVert 3).1 (c.getVert 0).1 := by
    have := c.adj_getVert_succ (by omega : 3 < c.length)
    rwa [h40] at this
  rcases hside (c.getVert 1) with h1 | h1
  · have h2 := (halt 1 (by omega)).mp h1
    have h3 := (halt' 2 (by omega)).mp h2
    have h4 := (halt 3 (by omega)).mp h3
    rw [h40] at h4
    have hne13 : c.getVert 1 ≠ c.getVert 3 := hget_ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne24 : c.getVert 2 ≠ c.getVert 4 := hget_ne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h40] at hne24
    rcases h1 with h1x | h1y <;> rcases h3 with h3x | h3y
    · exact hne13 (Subtype.ext (h1x.trans h3x.symm))
    · rw [h1x] at hadj12 hadj01
      rw [h3y] at hadj23 hadj30
      have heq := hcomm (c.getVert 2).1 h2 (c.getVert 0).1 h4
        hadj12 (SimpleGraph.Adj.symm hadj23) (SimpleGraph.Adj.symm hadj01) hadj30
      exact hne24 (Subtype.ext heq)
    · rw [h1y] at hadj12 hadj01
      rw [h3x] at hadj23 hadj30
      have heq := hcomm (c.getVert 2).1 h2 (c.getVert 0).1 h4
        (SimpleGraph.Adj.symm hadj23) hadj12 hadj30 (SimpleGraph.Adj.symm hadj01)
      exact hne24 (Subtype.ext heq)
    · exact hne13 (Subtype.ext (h1y.trans h3y.symm))
  · have h2 := (halt' 1 (by omega)).mp h1
    have h3 := (halt 2 (by omega)).mp h2
    have h4 := (halt' 3 (by omega)).mp h3
    rw [h40] at h4
    have hne13 : c.getVert 1 ≠ c.getVert 3 := hget_ne 1 3 (by omega) (by omega) (by omega) (by omega) (by omega)
    have hne24 : c.getVert 2 ≠ c.getVert 4 := hget_ne 2 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [h40] at hne24
    rcases h2 with h2x | h2y <;> rcases h4 with h4x | h4y
    · exact hne24 (Subtype.ext (h2x.trans h4x.symm))
    · rw [h2x] at hadj12 hadj23
      rw [h4y] at hadj01 hadj30
      have heq := hcomm (c.getVert 1).1 h1 (c.getVert 3).1 h3
        (SimpleGraph.Adj.symm hadj12) hadj01 hadj23 (SimpleGraph.Adj.symm hadj30)
      exact hne13 (Subtype.ext heq)
    · rw [h2y] at hadj12 hadj23
      rw [h4x] at hadj01 hadj30
      have heq := hcomm (c.getVert 1).1 h1 (c.getVert 3).1 h3
        hadj01 (SimpleGraph.Adj.symm hadj12) (SimpleGraph.Adj.symm hadj30) hadj23
      exact hne13 (Subtype.ext heq)
    · exact hne24 (Subtype.ext (h2y.trans h4y.symm))

theorem exterior_deg_ge_four_of_k3 [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 4)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 3) (hB : B.card = 3)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {x : V} (hxA : x ∉ A) (hxB : x ∉ B) :
    (A.filter (G.Adj x)).Nonempty ∧ (B.filter (G.Adj x)).Nonempty ∧
      4 ≤ ((A ∪ B).filter (G.Adj x)).card := by
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hbdd : BddAbove Sf := ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have hA_ne : (A.filter (G.Adj x)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hind' : ∀ u ∈ insert x A, ∀ v ∈ insert x A, ¬ G.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huA <;>
        rcases Finset.mem_insert.mp hv with rfl | hvA
      · exact G.loopless.irrefl _ hadj
      · have : v ∈ A.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvA, hadj⟩
        rw [h] at this; exact Finset.notMem_empty v this
      · have : u ∈ A.filter (G.Adj v) := Finset.mem_filter.mpr ⟨huA, SimpleGraph.Adj.symm hadj⟩
        rw [h] at this; exact Finset.notMem_empty u this
      · exact hindA u huA v hvA hadj
    have hle := indep_le_three_of_connected_forest_le_four G hconn hf hind'
    rw [Finset.card_insert_of_notMem hxA, hA] at hle
    omega
  have hB_ne : (B.filter (G.Adj x)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hind' : ∀ u ∈ insert x B, ∀ v ∈ insert x B, ¬ G.Adj u v := by
      intro u hu v hv hadj
      rcases Finset.mem_insert.mp hu with rfl | huB <;>
        rcases Finset.mem_insert.mp hv with rfl | hvB
      · exact G.loopless.irrefl _ hadj
      · have : v ∈ B.filter (G.Adj u) := Finset.mem_filter.mpr ⟨hvB, hadj⟩
        rw [h] at this; exact Finset.notMem_empty v this
      · have : u ∈ B.filter (G.Adj v) := Finset.mem_filter.mpr ⟨huB, SimpleGraph.Adj.symm hadj⟩
        rw [h] at this; exact Finset.notMem_empty u this
      · exact hindB u huB v hvB hadj
    have hle := indep_le_three_of_connected_forest_le_four G hconn hf hind'
    rw [Finset.card_insert_of_notMem hxB, hB] at hle
    omega

  have hA1 : (A.filter (G.Adj x)).card ≤ 1 → ∀ b ∈ B, G.Adj x b := by
    intro hle1 b hb
    by_contra hnadj
    have hbA : b ∉ A := Finset.disjoint_right.mp hdisj hb
    have hxb : x ≠ b := fun h => hxB (h ▸ hb)
    have hx_not : x ∉ insert b A := by
      simp [Finset.mem_insert, hxb, hxA]
    have hTacyc : (G.induce ((insert b A : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_induce_insert_of_indep G b hindA
    have hdeg : ∀ y ∈ insert b A, ∀ z ∈ insert b A, G.Adj x y → G.Adj x z → y = z := by
      intro y hy z hz hxy hxz
      rcases Finset.mem_insert.mp hy with rfl | hyA
      · exact False.elim (hnadj hxy)
      · rcases Finset.mem_insert.mp hz with rfl | hzA
        · exact False.elim (hnadj hxz)
        · exact Finset.card_le_one.mp hle1 y (Finset.mem_filter.mpr ⟨hyA, hxy⟩)
            z (Finset.mem_filter.mpr ⟨hzA, hxz⟩)
    have h5acyc := isAcyclic_induce_insert_of_deg_le_one G hx_not hTacyc hdeg
    have h5le : (insert x (insert b A)).card ≤ sSup Sf :=
      le_csSup hbdd ⟨insert x (insert b A), rfl, h5acyc⟩
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hbA, hA] at h5le
    omega
  have hB1 : (B.filter (G.Adj x)).card ≤ 1 → ∀ a ∈ A, G.Adj x a := by
    intro hle1 a ha
    by_contra hnadj
    have haB : a ∉ B := Finset.disjoint_left.mp hdisj ha
    have hxa : x ≠ a := fun h => hxA (h ▸ ha)
    have hx_not : x ∉ insert a B := by
      simp [Finset.mem_insert, hxa, hxB]
    have hTacyc : (G.induce ((insert a B : Finset V) : Set V)).IsAcyclic :=
      isAcyclic_induce_insert_of_indep G a hindB
    have hdeg : ∀ y ∈ insert a B, ∀ z ∈ insert a B, G.Adj x y → G.Adj x z → y = z := by
      intro y hy z hz hxy hxz
      rcases Finset.mem_insert.mp hy with rfl | hyB
      · exact False.elim (hnadj hxy)
      · rcases Finset.mem_insert.mp hz with rfl | hzB
        · exact False.elim (hnadj hxz)
        · exact Finset.card_le_one.mp hle1 y (Finset.mem_filter.mpr ⟨hyB, hxy⟩)
            z (Finset.mem_filter.mpr ⟨hzB, hxz⟩)
    have h5acyc := isAcyclic_induce_insert_of_deg_le_one G hx_not hTacyc hdeg
    have h5le : (insert x (insert a B)).card ≤ sSup Sf :=
      le_csSup hbdd ⟨insert x (insert a B), rfl, h5acyc⟩
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem haB, hB] at h5le
    omega
  refine ⟨hA_ne, hB_ne, ?_⟩
  have hsplit : ((A ∪ B).filter (G.Adj x)).card =
      (A.filter (G.Adj x)).card + (B.filter (G.Adj x)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisj
  rw [hsplit]
  have hApos : 1 ≤ (A.filter (G.Adj x)).card := Finset.Nonempty.card_pos hA_ne
  have hBpos : 1 ≤ (B.filter (G.Adj x)).card := Finset.Nonempty.card_pos hB_ne
  by_cases hA_le : (A.filter (G.Adj x)).card ≤ 1
  · have hBall : B.filter (G.Adj x) = B := Finset.filter_true_of_mem (hA1 hA_le)
    rw [hBall, hB]; omega
  · by_cases hB_le : (B.filter (G.Adj x)).card ≤ 1
    · have hAall : A.filter (G.Adj x) = A := Finset.filter_true_of_mem (hB1 hB_le)
      rw [hAall, hA]; omega
    · omega

theorem k3_hamiltonian_path_between
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 4)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 3) (hB : B.card = 3)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) :
    ∃ w : G.Walk a b, w.IsPath ∧ w.support.toFinset = A ∪ B := by
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hbdd : BddAbove Sf := ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩

  have hcommA : ∀ a1 ∈ A, ∀ a2 ∈ A, a1 ≠ a2 →
      ∃ b1 ∈ B, ∃ b2 ∈ B, b1 ≠ b2 ∧ G.Adj a1 b1 ∧ G.Adj a2 b1 ∧ G.Adj a1 b2 ∧ G.Adj a2 b2 := by
    intro a1 ha1 a2 ha2 hne
    by_contra hno
    have hle1 : ∀ b1 ∈ B, ∀ b2 ∈ B, G.Adj a1 b1 → G.Adj a2 b1 → G.Adj a1 b2 → G.Adj a2 b2 → b1 = b2 := by
      intro b1 hb1 b2 hb2 h11 h21 h12 h22
      by_contra hbne
      exact hno ⟨b1, hb1, b2, hb2, hbne, h11, h21, h12, h22⟩
    have ha1B : a1 ∉ B := Finset.disjoint_left.mp hdisj ha1
    have ha2B : a2 ∉ B := Finset.disjoint_left.mp hdisj ha2
    have hacyc := isAcyclic_induce_insert_two_of_common_nbr_le_one G ha1B ha2B hne
      (hindA a1 ha1 a2 ha2) hindB hle1
    have hle := le_csSup hbdd ⟨insert a1 (insert a2 B), rfl, hacyc⟩
    have ha1_not : a1 ∉ insert a2 B := by simp [Finset.mem_insert, hne, ha1B]
    rw [Finset.card_insert_of_notMem ha1_not, Finset.card_insert_of_notMem ha2B, hB] at hle
    omega

  have hcommB : ∀ b1 ∈ B, ∀ b2 ∈ B, b1 ≠ b2 →
      ∃ a1 ∈ A, ∃ a2 ∈ A, a1 ≠ a2 ∧ G.Adj b1 a1 ∧ G.Adj b2 a1 ∧ G.Adj b1 a2 ∧ G.Adj b2 a2 := by
    intro b1 hb1 b2 hb2 hne
    by_contra hno
    have hle1 : ∀ a1 ∈ A, ∀ a2 ∈ A, G.Adj b1 a1 → G.Adj b2 a1 → G.Adj b1 a2 → G.Adj b2 a2 → a1 = a2 := by
      intro a1 ha1 a2 ha2 h11 h21 h12 h22
      by_contra hane
      exact hno ⟨a1, ha1, a2, ha2, hane, h11, h21, h12, h22⟩
    have hb1A : b1 ∉ A := Finset.disjoint_right.mp hdisj hb1
    have hb2A : b2 ∉ A := Finset.disjoint_right.mp hdisj hb2
    have hacyc := isAcyclic_induce_insert_two_of_common_nbr_le_one G hb1A hb2A hne
      (hindB b1 hb1 b2 hb2) hindA hle1
    have hle := le_csSup hbdd ⟨insert b1 (insert b2 A), rfl, hacyc⟩
    have hb1_not : b1 ∉ insert b2 A := by simp [Finset.mem_insert, hne, hb1A]
    rw [Finset.card_insert_of_notMem hb1_not, Finset.card_insert_of_notMem hb2A, hA] at hle
    omega

  have hA2 : (A.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hA]
  obtain ⟨a1, a2, ha12, hAerase⟩ := Finset.card_eq_two.mp hA2
  have hAeq : A = {a, a1, a2} := by
    have := Finset.insert_erase ha
    rw [hAerase] at this
    exact this.symm
  have ha_ne1 : a ≠ a1 := by
    intro h; subst h
    have : a ∈ A.erase a := hAerase ▸ Finset.mem_insert_self a {a2}
    exact (Finset.notMem_erase a A) this
  have ha_ne2 : a ≠ a2 := by
    intro h; subst h
    have : a ∈ A.erase a := hAerase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a)
    exact (Finset.notMem_erase a A) this
  have hB2 : (B.erase b).card = 2 := by rw [Finset.card_erase_of_mem hb, hB]
  obtain ⟨b1, b2, hb12, hBerase⟩ := Finset.card_eq_two.mp hB2
  have hBeq : B = {b, b1, b2} := by
    have := Finset.insert_erase hb
    rw [hBerase] at this
    exact this.symm
  have hb_ne1 : b ≠ b1 := by
    intro h; subst h
    have : b ∈ B.erase b := hBerase ▸ Finset.mem_insert_self b {b2}
    exact (Finset.notMem_erase b B) this
  have hb_ne2 : b ≠ b2 := by
    intro h; subst h
    have : b ∈ B.erase b := hBerase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    exact (Finset.notMem_erase b B) this

  have mk6 : ∀ (x0 x1 x2 : V) (y0 y1 y2 : V),
      ({x0, x1, x2} : Finset V) = A → ({y0, y1, y2} : Finset V) = B →
      x0 ≠ x1 → x0 ≠ x2 → x1 ≠ x2 → y0 ≠ y1 → y0 ≠ y2 → y1 ≠ y2 →
      G.Adj x0 y0 → G.Adj y0 x1 → G.Adj x1 y1 → G.Adj y1 x2 → G.Adj x2 y2 →
      ∃ w : G.Walk x0 y2, w.IsPath ∧ w.support.toFinset = A ∪ B := by
    intro x0 x1 x2 y0 y1 y2 hX hY hx01 hx02 hx12 hy01 hy02 hy12 e0 e1 e2 e3 e4
    let w : G.Walk x0 y2 :=
      SimpleGraph.Walk.cons e0
        (SimpleGraph.Walk.cons e1
          (SimpleGraph.Walk.cons e2
            (SimpleGraph.Walk.cons e3
              (SimpleGraph.Walk.cons e4 SimpleGraph.Walk.nil))))
    have hxy : ∀ u ∈ ({x0, x1, x2} : Finset V), ∀ v ∈ ({y0, y1, y2} : Finset V), u ≠ v := by
      intro u hu v hv heq
      subst heq
      exact Finset.disjoint_left.mp hdisj (hX ▸ hu) (hY ▸ hv)
    refine ⟨w, ?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def]
      simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
      refine ⟨⟨hxy x0 (by simp) y0 (by simp), hx01, hxy x0 (by simp) y1 (by simp), hx02,
          hxy x0 (by simp) y2 (by simp)⟩,
        ⟨(hxy x1 (by simp) y0 (by simp)).symm, hy01, (hxy x2 (by simp) y0 (by simp)).symm, hy02⟩,
        ⟨hxy x1 (by simp) y1 (by simp), hx12, hxy x1 (by simp) y2 (by simp)⟩,
        ⟨(hxy x2 (by simp) y1 (by simp)).symm, hy12⟩,
        ⟨hxy x2 (by simp) y2 (by simp), by simp⟩⟩
    · ext z
      simp only [w, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false,
        Finset.mem_union, ← hX, ← hY, Finset.mem_singleton]
      simp only [or_comm, or_left_comm, or_assoc]

  have hsingle_nonedge : ∀ x1 ∈ A, ∀ y1 ∈ B, ∀ x2 ∈ A, ∀ y2 ∈ B,
      ¬ G.Adj x1 y1 → ¬ G.Adj x2 y2 → x1 = x2 ∧ y1 = y2 := by
    intro x1 hx1 y1 hy1 x2 hx2 y2 hy2 hn1 hn2
    have hxeq : x1 = x2 := by
      by_contra hne
      obtain ⟨c1, hc1, c2, hc2, hc12, h11, h21, h12, h22⟩ := hcommA x1 hx1 x2 hx2 hne

      have hc1_ne1 : c1 ≠ y1 := fun h => hn1 (h ▸ h11)
      have hc2_ne1 : c2 ≠ y1 := fun h => hn1 (h ▸ h12)
      have hc1_ne2 : c1 ≠ y2 := fun h => hn2 (h ▸ h21)
      have hc2_ne2 : c2 ≠ y2 := fun h => hn2 (h ▸ h22)
      by_cases hy12 : y1 = y2
      · subst hy12

        obtain ⟨d1, hd1, d2, hd2, hd12, k11, _, k12, _⟩ := hcommB y1 hy1 c1 hc1 hc1_ne1.symm
        have hd1_ne1 : d1 ≠ x1 := fun h => hn1 (SimpleGraph.Adj.symm (h ▸ k11))
        have hd1_ne2 : d1 ≠ x2 := fun h => hn2 (SimpleGraph.Adj.symm (h ▸ k11))
        have hd2_ne1 : d2 ≠ x1 := fun h => hn1 (SimpleGraph.Adj.symm (h ▸ k12))
        have hd2_ne2 : d2 ≠ x2 := fun h => hn2 (SimpleGraph.Adj.symm (h ▸ k12))
        have hsub : ({x1, x2, d1, d2} : Finset V) ⊆ A := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({x1, x2, d1, d2} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hd12]
          · simp [hd1_ne2.symm, hd2_ne2.symm]
          · simp [hne, hd1_ne1.symm, hd2_ne1.symm]
        have := Finset.card_le_card hsub
        omega
      · have hsub : ({y1, y2, c1, c2} : Finset V) ⊆ B := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hcard4 : ({y1, y2, c1, c2} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hc12]
          · simp [hc1_ne2.symm, hc2_ne2.symm]
          · simp [hy12, hc1_ne1.symm, hc2_ne1.symm]
        have := Finset.card_le_card hsub
        omega
    subst hxeq
    refine ⟨rfl, ?_⟩
    by_contra hyne
    obtain ⟨d1, hd1, d2, hd2, hd12, k11, k21, k12, k22⟩ := hcommB y1 hy1 y2 hy2 hyne
    have hd1_ne : d1 ≠ x1 := fun h => hn1 (SimpleGraph.Adj.symm (h ▸ k11))
    have hd2_ne : d2 ≠ x1 := fun h => hn1 (SimpleGraph.Adj.symm (h ▸ k12))

    obtain ⟨c1, hc1, c2, hc2, hc12, m11, _, m12, _⟩ := hcommA x1 hx1 d1 hd1 hd1_ne.symm
    have hc1_ne1 : c1 ≠ y1 := fun h => hn1 (h ▸ m11)
    have hc1_ne2 : c1 ≠ y2 := fun h => hn2 (h ▸ m11)
    have hc2_ne1 : c2 ≠ y1 := fun h => hn1 (h ▸ m12)
    have hc2_ne2 : c2 ≠ y2 := fun h => hn2 (h ▸ m12)
    have hsub : ({y1, y2, c1, c2} : Finset V) ⊆ B := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({y1, y2, c1, c2} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hc12]
      · simp [hc1_ne2.symm, hc2_ne2.symm]
      · simp [hyne, hc1_ne1.symm, hc2_ne1.symm]
    have := Finset.card_le_card hsub
    omega

  have ha1A : a1 ∈ A := hAeq ▸ by simp
  have ha2A : a2 ∈ A := hAeq ▸ by simp
  have hb1B : b1 ∈ B := hBeq ▸ by simp
  have hb2B : b2 ∈ B := hBeq ▸ by simp
  by_cases hP1 : G.Adj a b1 ∧ G.Adj b1 a1 ∧ G.Adj a1 b2 ∧ G.Adj b2 a2 ∧ G.Adj a2 b
  · exact mk6 a a1 a2 b1 b2 b hAeq.symm (by rw [hBeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
      ha_ne1 ha_ne2 ha12 hb12 hb_ne1.symm hb_ne2.symm
      hP1.1 hP1.2.1 hP1.2.2.1 hP1.2.2.2.1 hP1.2.2.2.2
  · by_cases hP2 : G.Adj a b2 ∧ G.Adj b2 a1 ∧ G.Adj a1 b1 ∧ G.Adj b1 a2 ∧ G.Adj a2 b
    · exact mk6 a a1 a2 b2 b1 b hAeq.symm (by rw [hBeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
        ha_ne1 ha_ne2 ha12 hb12.symm hb_ne2.symm hb_ne1.symm
        hP2.1 hP2.2.1 hP2.2.2.1 hP2.2.2.2.1 hP2.2.2.2.2
    · by_cases hP3 : G.Adj a b1 ∧ G.Adj b1 a2 ∧ G.Adj a2 b2 ∧ G.Adj b2 a1 ∧ G.Adj a1 b
      · exact mk6 a a2 a1 b1 b2 b (by rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
          (by rw [hBeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
          ha_ne2 ha_ne1 ha12.symm hb12 hb_ne1.symm hb_ne2.symm
          hP3.1 hP3.2.1 hP3.2.2.1 hP3.2.2.2.1 hP3.2.2.2.2
      · by_cases hP4 : G.Adj a b2 ∧ G.Adj b2 a2 ∧ G.Adj a2 b1 ∧ G.Adj b1 a1 ∧ G.Adj a1 b
        · exact mk6 a a2 a1 b2 b1 b (by rw [hAeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
            (by rw [hBeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton, or_comm, or_left_comm, or_assoc])
            ha_ne2 ha_ne1 ha12.symm hb12.symm hb_ne2.symm hb_ne1.symm
            hP4.1 hP4.2.1 hP4.2.2.1 hP4.2.2.2.1 hP4.2.2.2.2
        · exfalso

          have hex1 : ∃ x ∈ A, ∃ y ∈ B, ¬ G.Adj x y ∧
              ((x = a ∧ y = b1) ∨ (x = a1 ∧ y = b1) ∨ (x = a1 ∧ y = b2) ∨
               (x = a2 ∧ y = b2) ∨ (x = a2 ∧ y = b)) := by
            by_contra h
            apply hP1
            exact ⟨by_contra fun hm => h ⟨a, ha, b1, hb1B, hm, Or.inl ⟨rfl, rfl⟩⟩,
              by_contra fun hm => h ⟨a1, ha1A, b1, hb1B, fun e => hm (SimpleGraph.Adj.symm e), Or.inr (Or.inl ⟨rfl, rfl⟩)⟩,
              by_contra fun hm => h ⟨a1, ha1A, b2, hb2B, hm, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
              by_contra fun hm => h ⟨a2, ha2A, b2, hb2B, fun e => hm (SimpleGraph.Adj.symm e), Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩,
              by_contra fun hm => h ⟨a2, ha2A, b, hb, hm, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩⟩
          obtain ⟨x0, hx0, y0, hy0, hxy0, hcase1⟩ := hex1
          have hall_other : ∀ x ∈ A, ∀ y ∈ B, (x ≠ x0 ∨ y ≠ y0) → G.Adj x y := by
            intro x hx y hy hne
            by_contra hn
            have ⟨hx_eq, hy_eq⟩ := hsingle_nonedge x hx y hy x0 hx0 y0 hy0 hn hxy0
            rcases hne with h1 | h2
            · exact h1 hx_eq
            · exact h2 hy_eq
          rcases hcase1 with ⟨hx0_eq, hy0_eq⟩ | ⟨hx0_eq, hy0_eq⟩ | ⟨hx0_eq, hy0_eq⟩ | ⟨hx0_eq, hy0_eq⟩ | ⟨hx0_eq, hy0_eq⟩
          · rw [hx0_eq, hy0_eq] at hall_other
            apply hP2
            exact ⟨hall_other a ha b2 hb2B (Or.inr hb12.symm),
              SimpleGraph.Adj.symm (hall_other a1 ha1A b2 hb2B (Or.inl ha_ne1.symm)),
              hall_other a1 ha1A b1 hb1B (Or.inl ha_ne1.symm),
              SimpleGraph.Adj.symm (hall_other a2 ha2A b1 hb1B (Or.inl ha_ne2.symm)),
              hall_other a2 ha2A b hb (Or.inl ha_ne2.symm)⟩
          · rw [hx0_eq, hy0_eq] at hall_other
            apply hP3
            exact ⟨hall_other a ha b1 hb1B (Or.inl ha_ne1),
              SimpleGraph.Adj.symm (hall_other a2 ha2A b1 hb1B (Or.inl ha12.symm)),
              hall_other a2 ha2A b2 hb2B (Or.inl ha12.symm),
              SimpleGraph.Adj.symm (hall_other a1 ha1A b2 hb2B (Or.inr hb12.symm)),
              hall_other a1 ha1A b hb (Or.inr hb_ne1)⟩
          · rw [hx0_eq, hy0_eq] at hall_other
            apply hP4
            exact ⟨hall_other a ha b2 hb2B (Or.inl ha_ne1),
              SimpleGraph.Adj.symm (hall_other a2 ha2A b2 hb2B (Or.inl ha12.symm)),
              hall_other a2 ha2A b1 hb1B (Or.inl ha12.symm),
              SimpleGraph.Adj.symm (hall_other a1 ha1A b1 hb1B (Or.inr hb12)),
              hall_other a1 ha1A b hb (Or.inr hb_ne2)⟩
          · rw [hx0_eq, hy0_eq] at hall_other
            apply hP2
            exact ⟨hall_other a ha b2 hb2B (Or.inl ha_ne2),
              SimpleGraph.Adj.symm (hall_other a1 ha1A b2 hb2B (Or.inl ha12)),
              hall_other a1 ha1A b1 hb1B (Or.inl ha12),
              SimpleGraph.Adj.symm (hall_other a2 ha2A b1 hb1B (Or.inr hb12)),
              hall_other a2 ha2A b hb (Or.inr hb_ne2)⟩
          · rw [hx0_eq, hy0_eq] at hall_other
            apply hP3
            exact ⟨hall_other a ha b1 hb1B (Or.inl ha_ne2),
              SimpleGraph.Adj.symm (hall_other a2 ha2A b1 hb1B (Or.inr hb_ne1.symm)),
              hall_other a2 ha2A b2 hb2B (Or.inr hb_ne2.symm),
              SimpleGraph.Adj.symm (hall_other a1 ha1A b2 hb2B (Or.inl ha12)),
              hall_other a1 ha1A b hb (Or.inl ha12)⟩

theorem pigeonhole_insert_into_six_path {s t u v : V}
    (w : G.Walk s t) (hw : w.IsPath) (hw6 : w.support.toFinset.card = 6)
    (q : G.Walk u v) (hq : q.IsPath)
    (hdisj : Disjoint w.support.toFinset q.support.toFinset)
    (hu4 : 4 ≤ (w.support.toFinset.filter (G.Adj u)).card)
    (hv4 : 4 ≤ (w.support.toFinset.filter (G.Adj v)).card) :
    ∃ w' : G.Walk s t, w'.IsPath ∧
      w'.support.toFinset = w.support.toFinset ∪ q.support.toFinset := by

  have hlen : w.length = 5 := by
    have h1 : w.support.toFinset.card = w.support.length := List.toFinset_card_of_nodup hw.support_nodup
    have h2 : w.support.length = w.length + 1 := SimpleGraph.Walk.length_support w
    omega

  cases w with
  | nil => simp at hlen
  | @cons v0 v1 _ e01 w1 =>
    cases w1 with
    | nil => simp at hlen
    | @cons _ v2 _ e12 w2 =>
      cases w2 with
      | nil => simp at hlen
      | @cons _ v3 _ e23 w3 =>
        cases w3 with
        | nil => simp at hlen
        | @cons _ v4 _ e34 w4 =>
          cases w4 with
          | nil => simp at hlen
          | @cons _ v5 _ e45 w5 =>
            cases w5 with
            | cons _ _ => simp at hlen
            | nil =>

              have hnodup := hw.support_nodup
              simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true] at hnodup
              rcases hnodup with ⟨⟨h01, h02, h03, h04, h05⟩,
                ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45, _⟩

              have hcard_ind : ∀ (P : V → Prop) [DecidablePred P],
                  (({s, v1, v2, v3, v4, t} : Finset V).filter P).card =
                    (if P s then 1 else 0) + (if P v1 then 1 else 0) +
                    (if P v2 then 1 else 0) + (if P v3 then 1 else 0) +
                    (if P v4 then 1 else 0) + (if P t then 1 else 0) := by
                intro P _
                have hnot0 : s ∉ ({v1, v2, v3, v4, t} : Finset V) := by simp [h01, h02, h03, h04, h05]
                have hnot1 : v1 ∉ ({v2, v3, v4, t} : Finset V) := by simp [h12, h13, h14, h15]
                have hnot2 : v2 ∉ ({v3, v4, t} : Finset V) := by simp [h23, h24, h25]
                have hnot3 : v3 ∉ ({v4, t} : Finset V) := by simp [h34, h35]
                have hnot4 : v4 ∉ ({t} : Finset V) := by simp [h45]
                rw [Finset.card_filter, Finset.sum_insert hnot0, Finset.sum_insert hnot1,
                  Finset.sum_insert hnot2, Finset.sum_insert hnot3, Finset.sum_insert hnot4,
                  Finset.sum_singleton]
                omega
              have hsupp_eq : (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12
                  (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34
                    (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil))))).support.toFinset =
                  ({s, v1, v2, v3, v4, t} : Finset V) := by
                simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
              rw [hsupp_eq] at hu4 hv4 hdisj ⊢
              rw [hcard_ind (G.Adj u)] at hu4
              rw [hcard_ind (G.Adj v)] at hv4

              have splice : ∀ {a b : V} (pL : G.Walk s a) (pR : G.Walk b t),
                  pL.IsPath → pR.IsPath →
                  pL.support.toFinset ∪ pR.support.toFinset = ({s, v1, v2, v3, v4, t} : Finset V) →
                  Disjoint pL.support.toFinset pR.support.toFinset →
                  G.Adj a u → G.Adj v b →
                  ∃ w' : G.Walk s t, w'.IsPath ∧
                    w'.support.toFinset = ({s, v1, v2, v3, v4, t} : Finset V) ∪ q.support.toFinset := by
                intro a b pL pR hpL hpR hunion hdisjLR hau hvb
                have hdisjLq : Disjoint pL.support.toFinset q.support.toFinset :=
                  Disjoint.mono_left (hunion ▸ Finset.subset_union_left) hdisj
                have hdisjRq : Disjoint pR.support.toFinset q.support.toFinset :=
                  Disjoint.mono_left (hunion ▸ Finset.subset_union_right) hdisj
                obtain ⟨hpLq, hsLq⟩ := path_append_cons_of_disjoint G pL q hpL hq hdisjLq hau
                have hdisjLqR : Disjoint (pL.append (SimpleGraph.Walk.cons hau q)).support.toFinset
                    pR.support.toFinset := by
                  rw [hsLq]
                  exact Finset.disjoint_union_left.mpr ⟨hdisjLR, hdisjRq.symm⟩
                obtain ⟨hpAll, hsAll⟩ := path_append_cons_of_disjoint G
                  (pL.append (SimpleGraph.Walk.cons hau q)) pR hpLq hpR hdisjLqR hvb
                refine ⟨_, hpAll, ?_⟩
                rw [hsAll, hsLq, Finset.union_right_comm, hunion]

              have hpig : (G.Adj u s ∧ G.Adj v v1) ∨ (G.Adj u v1 ∧ G.Adj v v2) ∨
                  (G.Adj u v2 ∧ G.Adj v v3) ∨ (G.Adj u v3 ∧ G.Adj v v4) ∨
                  (G.Adj u v4 ∧ G.Adj v t) := by
                by_contra hno
                push Not at hno
                rcases hno with ⟨h0, h1, h2, h3, h4⟩
                have hp0 : (if G.Adj u s then 1 else 0) + (if G.Adj v v1 then 1 else 0) ≤ 1 := by
                  split_ifs with ha hb
                  · exact absurd hb (h0 ha)
                  · omega
                  · omega
                  · omega
                have hp1 : (if G.Adj u v1 then 1 else 0) + (if G.Adj v v2 then 1 else 0) ≤ 1 := by
                  split_ifs with ha hb
                  · exact absurd hb (h1 ha)
                  · omega
                  · omega
                  · omega
                have hp2 : (if G.Adj u v2 then 1 else 0) + (if G.Adj v v3 then 1 else 0) ≤ 1 := by
                  split_ifs with ha hb
                  · exact absurd hb (h2 ha)
                  · omega
                  · omega
                  · omega
                have hp3 : (if G.Adj u v3 then 1 else 0) + (if G.Adj v v4 then 1 else 0) ≤ 1 := by
                  split_ifs with ha hb
                  · exact absurd hb (h3 ha)
                  · omega
                  · omega
                  · omega
                have hp4 : (if G.Adj u v4 then 1 else 0) + (if G.Adj v t then 1 else 0) ≤ 1 := by
                  split_ifs with ha hb
                  · exact absurd hb (h4 ha)
                  · omega
                  · omega
                  · omega
                have ha5 : (if G.Adj u t then 1 else 0) ≤ 1 := by split_ifs <;> omega
                have hb0 : (if G.Adj v s then 1 else 0) ≤ 1 := by split_ifs <;> omega
                omega
              rcases hpig with ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩
              ·
                refine splice SimpleGraph.Walk.nil
                  (SimpleGraph.Walk.cons e12 (SimpleGraph.Walk.cons e23
                    (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil))))
                  SimpleGraph.Walk.IsPath.nil ?_ ?_ ?_ (SimpleGraph.Adj.symm hu) hv
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
                · ext z
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                · rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                    Finset.notMem_empty, or_false] at hz1 hz2
                  subst hz1
                  rcases hz2 with rfl | rfl | rfl | rfl | rfl
                  · exact h01 rfl
                  · exact h02 rfl
                  · exact h03 rfl
                  · exact h04 rfl
                  · exact h05 rfl
              ·
                refine splice (SimpleGraph.Walk.cons e01 SimpleGraph.Walk.nil)
                  (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34
                    (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil))) ?_ ?_ ?_ ?_
                  (SimpleGraph.Adj.symm hu) hv
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact h01
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
                · ext z
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                · rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                    Finset.notMem_empty, or_false] at hz1 hz2
                  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl | rfl | rfl
                  · exact h02 rfl
                  · exact h03 rfl
                  · exact h04 rfl
                  · exact h05 rfl
                  · exact h12 rfl
                  · exact h13 rfl
                  · exact h14 rfl
                  · exact h15 rfl
              ·
                refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12 SimpleGraph.Walk.nil))
                  (SimpleGraph.Walk.cons e34 (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil)) ?_ ?_ ?_ ?_
                  (SimpleGraph.Adj.symm hu) hv
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h01, h02⟩, h12⟩
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h34, h35⟩, h45⟩
                · ext z
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                · rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                    Finset.notMem_empty, or_false] at hz1 hz2
                  rcases hz1 with rfl | rfl | rfl <;> rcases hz2 with rfl | rfl | rfl
                  · exact h03 rfl
                  · exact h04 rfl
                  · exact h05 rfl
                  · exact h13 rfl
                  · exact h14 rfl
                  · exact h15 rfl
                  · exact h23 rfl
                  · exact h24 rfl
                  · exact h25 rfl
              ·
                refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12
                    (SimpleGraph.Walk.cons e23 SimpleGraph.Walk.nil)))
                  (SimpleGraph.Walk.cons e45 SimpleGraph.Walk.nil) ?_ ?_ ?_ ?_
                  (SimpleGraph.Adj.symm hu) hv
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact h45
                · ext z
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                · rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                    Finset.notMem_empty, or_false] at hz1 hz2
                  rcases hz1 with rfl | rfl | rfl | rfl <;> rcases hz2 with rfl | rfl
                  · exact h04 rfl
                  · exact h05 rfl
                  · exact h14 rfl
                  · exact h15 rfl
                  · exact h24 rfl
                  · exact h25 rfl
                  · exact h34 rfl
                  · exact h35 rfl
              ·
                refine splice (SimpleGraph.Walk.cons e01 (SimpleGraph.Walk.cons e12
                    (SimpleGraph.Walk.cons e23 (SimpleGraph.Walk.cons e34 SimpleGraph.Walk.nil))))
                  SimpleGraph.Walk.nil ?_ SimpleGraph.Walk.IsPath.nil ?_ ?_
                  (SimpleGraph.Adj.symm hu) hv
                · rw [SimpleGraph.Walk.isPath_def]
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true]
                  exact ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
                · ext z
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert,
                    Finset.mem_singleton, Finset.notMem_empty, or_false, or_assoc]
                · rw [Finset.disjoint_left]
                  intro z hz1 hz2
                  simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                    List.toFinset_cons, List.toFinset_nil, Finset.mem_insert,
                    Finset.notMem_empty, or_false] at hz1 hz2
                  subst hz2
                  rcases hz1 with rfl | rfl | rfl | rfl | rfl
                  · exact h05 rfl
                  · exact h15 rfl
                  · exact h25 rfl
                  · exact h35 rfl
                  · exact h45 rfl

theorem indep_add_one_le_forest [Nontrivial V]
    (hconn : G.Connected) {I : Finset V} (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    I.card + 1 ≤ sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} := by
  set Sf : Set ℕ := {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hbdd : BddAbove Sf := ⟨Fintype.card V, by rintro _ ⟨S, rfl, _⟩; exact Finset.card_le_univ S⟩
  have hne_univ : I ≠ Finset.univ := by
    intro huniv
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hreach : G.Reachable u v := hconn u v
    obtain ⟨w⟩ := hreach
    cases w with
    | nil => exact huv rfl
    | @cons _ z _ hadj _ =>
      exact hI u (huniv ▸ Finset.mem_univ u) z (huniv ▸ Finset.mem_univ z) hadj
  have hex : ∃ x : V, x ∉ I := by
    by_contra hall
    push Not at hall
    exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hx⟩ := hex
  have hmem : (insert x I).card ∈ Sf :=
    ⟨insert x I, rfl, isAcyclic_induce_insert_of_indep G x hI⟩
  have hle := le_csSup hbdd hmem
  rw [Finset.card_insert_of_notMem hx] at hle
  exact hle

theorem bipartite_add_two_le_two_mul_forest [Nontrivial V] (hconn : G.Connected) :
    sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2} + 2 ≤
      2 * sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} := by
  set Sb : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
  set f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
  have hne_b : Sb.Nonempty := ⟨0, ∅, rfl, ⟨SimpleGraph.Coloring.mk (fun v => False.elim (by simpa using v.2)) (by intro v; exact False.elim (by simpa using v.2))⟩⟩
  have hle_b : sSup Sb ≤ 2 * f - 2 := by
    refine csSup_le hne_b ?_
    rintro m ⟨S, rfl, ⟨col⟩⟩
    let A : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 0)
    let B : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 1)
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      obtain ⟨_, hvS, h0⟩ := Finset.mem_filter.mp hvA
      obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvB
      have : (0 : Fin 2) = 1 := h0.symm.trans h1
      exact absurd this (by decide)
    have hunionAB : A ∪ B = S := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, A, B]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        have hc : col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 := by
          have hv2 := col ⟨v, hv⟩; omega
        rcases hc with h0 | h1
        · exact Or.inl ⟨hv, hv, h0⟩
        · exact Or.inr ⟨hv, hv, h1⟩
    have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨_, huS, hu0⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hvS, hv0⟩ := Finset.mem_filter.mp hv
      have hadj' : (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
      exact col.valid hadj' (hu0.trans hv0.symm)
    have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
      intro u hu v hv hadj
      obtain ⟨_, huS, hu1⟩ := Finset.mem_filter.mp hu
      obtain ⟨_, hvS, hv1⟩ := Finset.mem_filter.mp hv
      have hadj' : (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ := hadj
      exact col.valid hadj' (hu1.trans hv1.symm)
    have hAf : A.card + 1 ≤ f := indep_add_one_le_forest G hconn hindA
    have hBf : B.card + 1 ≤ f := indep_add_one_le_forest G hconn hindB
    have hcard : S.card = A.card + B.card := by
      rw [← hunionAB, Finset.card_union_of_disjoint hdisjAB]
    omega
  have hf1 : 1 ≤ f := by
    have := indep_add_one_le_forest G hconn (I := ∅) (by simp)
    simpa using this
  omega

theorem hamiltonian_path_of_k3_forest_le_four [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 4)
    {A B : Finset V} (hdisj : Disjoint A B) (hA : A.card = 3) (hB : B.card = 3)
    (hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v)
    (hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v) :
    ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = Finset.univ := by
  let X : Finset V := Finset.univ \ (A ∪ B)
  have hXind : ∀ I : Finset V, I ⊆ X → (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) → I.card ≤ 3 := by
    intro I _ hI
    exact indep_le_three_of_connected_forest_le_four G hconn hf hI
  obtain ⟨Q, hQ, hQle⟩ := exists_pathCover_of_indep_le G X 3 hXind

  have hX_notAB : ∀ z ∈ X, z ∉ A ∧ z ∉ B := by
    intro z hz
    have hnot : z ∉ A ∪ B := (Finset.mem_sdiff.mp hz).2
    exact ⟨fun h => hnot (Finset.mem_union_left B h), fun h => hnot (Finset.mem_union_right A h)⟩

  have hQ_disjAB : ∀ S ∈ Q, Disjoint S (A ∪ B) := by
    intro S hS
    rw [Finset.disjoint_left]
    intro z hzS hzAB
    have hzX : z ∈ X := hQ.2.1 S hS hzS
    exact (Finset.mem_sdiff.mp hzX).2 hzAB

  have hQcases : Q.card = 0 ∨ Q.card = 1 ∨ Q.card = 2 ∨ Q.card = 3 := by omega
  rcases hQcases with hQ0 | hQ1 | hQ2 | hQ3
  ·
    have hQempty : Q = ∅ := Finset.card_eq_zero.mp hQ0
    have hAB_univ : A ∪ B = Finset.univ := by
      ext z
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hnot⟩
      obtain ⟨S, hSQ, _⟩ := hQ.2.2.2.1 z hzX
      simp [hQempty] at hSQ
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨w, hw, hsupp⟩ := k3_hamiltonian_path_between G hf hdisj hA hB hindA hindB ha hb
    exact ⟨a, b, w, hw, hsupp.trans hAB_univ⟩
  ·
    obtain ⟨S1, rfl⟩ := Finset.card_eq_one.mp hQ1
    have hS1Q : S1 ∈ ({S1} : Finset (Finset V)) := Finset.mem_singleton_self S1
    obtain ⟨x1, y1, q1, hq1, hq1s⟩ := hQ.2.2.2.2 S1 hS1Q
    have hy1X : y1 ∈ X := hQ.2.1 S1 hS1Q (hq1s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q1))
    obtain ⟨hy1A, hy1B⟩ := hX_notAB y1 hy1X
    obtain ⟨⟨a, ha_f⟩, _, _⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hy1A hy1B
    obtain ⟨haA, hy1a⟩ := Finset.mem_filter.mp ha_f
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    obtain ⟨w, hw, hws⟩ := k3_hamiltonian_path_between G hf hdisj hA hB hindA hindB haA hbB
    have hdisj1 : Disjoint q1.support.toFinset w.support.toFinset := by
      rw [hq1s, hws]; exact hQ_disjAB S1 hS1Q
    obtain ⟨hp, hs⟩ := path_append_cons_of_disjoint G q1 w hq1 hw hdisj1 hy1a
    refine ⟨x1, b, _, hp, ?_⟩
    rw [hs, hq1s, hws]
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hzAB : z ∈ A ∪ B
    · exact Or.inr (Finset.mem_union.mp hzAB)
    · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzAB⟩
      obtain ⟨T, hTQ, hzT⟩ := hQ.2.2.2.1 z hzX
      rw [Finset.mem_singleton.mp hTQ] at hzT
      exact Or.inl hzT
  ·
    obtain ⟨S1, S2, hne12, rfl⟩ := Finset.card_eq_two.mp hQ2
    have hS1Q : S1 ∈ ({S1, S2} : Finset (Finset V)) := by simp
    have hS2Q : S2 ∈ ({S1, S2} : Finset (Finset V)) := by simp
    obtain ⟨x1, y1, q1, hq1, hq1s⟩ := hQ.2.2.2.2 S1 hS1Q
    obtain ⟨x2, y2, q2, hq2, hq2s⟩ := hQ.2.2.2.2 S2 hS2Q
    have hy1X : y1 ∈ X := hQ.2.1 S1 hS1Q (hq1s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q1))
    have hx2X : x2 ∈ X := hQ.2.1 S2 hS2Q (hq2s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q2))
    obtain ⟨hy1A, hy1B⟩ := hX_notAB y1 hy1X
    obtain ⟨hx2A, hx2B⟩ := hX_notAB x2 hx2X
    obtain ⟨⟨a, ha_f⟩, _, _⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hy1A hy1B
    obtain ⟨haA, hy1a⟩ := Finset.mem_filter.mp ha_f
    obtain ⟨_, ⟨b, hb_f⟩, _⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hx2A hx2B
    obtain ⟨hbB, hx2b⟩ := Finset.mem_filter.mp hb_f
    obtain ⟨w, hw, hws⟩ := k3_hamiltonian_path_between G hf hdisj hA hB hindA hindB haA hbB
    have hdisj1w : Disjoint q1.support.toFinset w.support.toFinset := by
      rw [hq1s, hws]; exact hQ_disjAB S1 hS1Q
    obtain ⟨hp1w, hs1w⟩ := path_append_cons_of_disjoint G q1 w hq1 hw hdisj1w hy1a
    have hdisj1w2 : Disjoint (q1.append (SimpleGraph.Walk.cons hy1a w)).support.toFinset q2.support.toFinset := by
      rw [hs1w, hq1s, hws, hq2s, Finset.disjoint_union_left]
      exact ⟨hQ.2.2.1 S1 hS1Q S2 hS2Q hne12, (hQ_disjAB S2 hS2Q).symm⟩
    obtain ⟨hpAll, hsAll⟩ := path_append_cons_of_disjoint G _ q2 hp1w hq2 hdisj1w2 (SimpleGraph.Adj.symm hx2b)
    refine ⟨x1, y2, _, hpAll, ?_⟩
    rw [hsAll, hs1w, hq1s, hws, hq2s]
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hzAB : z ∈ A ∪ B
    · exact Or.inl (Or.inr (Finset.mem_union.mp hzAB))
    · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzAB⟩
      obtain ⟨T, hTQ, hzT⟩ := hQ.2.2.2.1 z hzX
      rcases Finset.mem_insert.mp hTQ with rfl | hT2
      · exact Or.inl (Or.inl hzT)
      · rw [Finset.mem_singleton.mp hT2] at hzT
        exact Or.inr hzT
  ·
    obtain ⟨S1, S2, S3, hne12, hne13, hne23, rfl⟩ := Finset.card_eq_three.mp hQ3
    have hS1Q : S1 ∈ ({S1, S2, S3} : Finset (Finset V)) := by simp
    have hS2Q : S2 ∈ ({S1, S2, S3} : Finset (Finset V)) := by simp
    have hS3Q : S3 ∈ ({S1, S2, S3} : Finset (Finset V)) := by simp
    obtain ⟨x1, y1, q1, hq1, hq1s⟩ := hQ.2.2.2.2 S1 hS1Q
    obtain ⟨x2, y2, q2, hq2, hq2s⟩ := hQ.2.2.2.2 S2 hS2Q
    obtain ⟨x3, y3, q3, hq3, hq3s⟩ := hQ.2.2.2.2 S3 hS3Q
    have hy1X : y1 ∈ X := hQ.2.1 S1 hS1Q (hq1s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q1))
    have hx2X : x2 ∈ X := hQ.2.1 S2 hS2Q (hq2s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q2))
    have hy2X : y2 ∈ X := hQ.2.1 S2 hS2Q (hq2s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.end_mem_support q2))
    have hx3X : x3 ∈ X := hQ.2.1 S3 hS3Q (hq3s ▸ List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support q3))
    obtain ⟨hy1A, hy1B⟩ := hX_notAB y1 hy1X
    obtain ⟨hx2A, hx2B⟩ := hX_notAB x2 hx2X
    obtain ⟨hy2A, hy2B⟩ := hX_notAB y2 hy2X
    obtain ⟨hx3A, hx3B⟩ := hX_notAB x3 hx3X
    obtain ⟨⟨a, ha_f⟩, _, _⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hy1A hy1B
    obtain ⟨haA, hy1a⟩ := Finset.mem_filter.mp ha_f
    obtain ⟨_, _, hx2_4⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hx2A hx2B
    obtain ⟨_, _, hy2_4⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hy2A hy2B
    obtain ⟨_, ⟨b, hb_f⟩, _⟩ := exterior_deg_ge_four_of_k3 G hconn hf hdisj hA hB hindA hindB hx3A hx3B
    obtain ⟨hbB, hx3b⟩ := Finset.mem_filter.mp hb_f
    obtain ⟨w, hw, hws⟩ := k3_hamiltonian_path_between G hf hdisj hA hB hindA hindB haA hbB
    have hwcard : w.support.toFinset.card = 6 := by
      rw [hws, Finset.card_union_of_disjoint hdisj, hA, hB]
    have hdisj_w2 : Disjoint w.support.toFinset q2.support.toFinset := by
      rw [hws, hq2s]; exact (hQ_disjAB S2 hS2Q).symm
    obtain ⟨w', hw', hw's⟩ := pigeonhole_insert_into_six_path G w hw hwcard q2 hq2 hdisj_w2
      (hws ▸ hx2_4) (hws ▸ hy2_4)
    rw [hws, hq2s] at hw's
    have hdisj1w' : Disjoint q1.support.toFinset w'.support.toFinset := by
      rw [hq1s, hw's, Finset.disjoint_union_right]
      exact ⟨hQ_disjAB S1 hS1Q, hQ.2.2.1 S1 hS1Q S2 hS2Q hne12⟩
    obtain ⟨hp1w', hs1w'⟩ := path_append_cons_of_disjoint G q1 w' hq1 hw' hdisj1w' hy1a
    have hdisj1w'3 : Disjoint (q1.append (SimpleGraph.Walk.cons hy1a w')).support.toFinset q3.support.toFinset := by
      rw [hs1w', hq1s, hw's, hq3s, Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨hQ.2.2.1 S1 hS1Q S3 hS3Q hne13, ⟨(hQ_disjAB S3 hS3Q).symm, hQ.2.2.1 S2 hS2Q S3 hS3Q hne23⟩⟩
    obtain ⟨hpAll, hsAll⟩ := path_append_cons_of_disjoint G _ q3 hp1w' hq3 hdisj1w'3 (SimpleGraph.Adj.symm hx3b)
    refine ⟨x1, y3, _, hpAll, ?_⟩
    rw [hsAll, hs1w', hq1s, hw's, hq3s]
    ext z
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hzAB : z ∈ A ∪ B
    · exact Or.inl (Or.inr (Or.inl (Finset.mem_union.mp hzAB)))
    · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzAB⟩
      obtain ⟨T, hTQ, hzT⟩ := hQ.2.2.2.1 z hzX
      rcases Finset.mem_insert.mp hTQ with rfl | hT23
      · exact Or.inl (Or.inl hzT)
      · rcases Finset.mem_insert.mp hT23 with rfl | hT3
        · exact Or.inl (Or.inr (Or.inr hzT))
        · rw [Finset.mem_singleton.mp hT3] at hzT
          exact Or.inr hzT

theorem forestCoverBipartite_of_forest_le_four [Nontrivial V]
    (hconn : G.Connected)
    (hf : sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic} ≤ 4) :
    let p := sInf {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
      (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
      (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
      ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S}
    let b := sSup {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
    let f := sSup {k : ℕ | ∃ S : Finset V, S.card = k ∧ (G.induce (S : Set V)).IsAcyclic}
    p + b + 1 ≤ 2 * f := by
  intro p b f
  have hb2f : b + 2 ≤ 2 * f := bipartite_add_two_le_two_mul_forest G hconn
  by_cases hp1 : p ≤ 1
  · omega
  · have hp2 : 2 ≤ p := by omega
    obtain ⟨I, hindI, hIge⟩ := pathCover_add_one_le_indep_of_connected G hconn hp2
    have hIle3 : I.card ≤ 3 := indep_le_three_of_connected_forest_le_four G hconn hf hindI
    have hp_eq2 : p = 2 := by omega
    have hI_eq3 : I.card = 3 := by omega
    have hf4 : 4 ≤ f := by
      have := indep_add_one_le_forest G hconn hindI
      omega
    have hf_eq4 : f = 4 := by omega
    by_cases hb5 : b ≤ 5
    · omega
    ·
      have hb_eq6 : b = 6 := by omega
      set Sb : Set ℕ := {m : ℕ | ∃ S : Finset V, S.card = m ∧ (G.induce (S : Set V)).Colorable 2}
      have hSb_fin : Sb.Finite := by
        refine (Set.finite_Iic (Fintype.card V)).subset ?_
        rintro _ ⟨S, rfl, _⟩
        exact Finset.card_le_univ S
      have hSb_ne : Sb.Nonempty := ⟨0, ∅, rfl, ⟨SimpleGraph.Coloring.mk (fun v => False.elim (by simpa using v.2)) (by intro v; exact False.elim (by simpa using v.2))⟩⟩
      have hb_mem : b ∈ Sb := Nat.sSup_mem hSb_ne (hSb_fin.bddAbove)
      rw [hb_eq6] at hb_mem
      obtain ⟨S, hScard, ⟨col⟩⟩ := hb_mem
      let A : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 0)
      let B : Finset V := S.filter (fun v => ∃ hv : v ∈ S, col ⟨v, hv⟩ = 1)
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro v hvA hvB
        obtain ⟨_, _, h0⟩ := Finset.mem_filter.mp hvA
        obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hvB
        exact absurd (h0.symm.trans h1) (by decide)
      have hunionAB : A ∪ B = S := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, A, B]
        constructor
        · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
        · intro hv
          rcases (show col ⟨v, hv⟩ = 0 ∨ col ⟨v, hv⟩ = 1 by have := col ⟨v, hv⟩; omega) with h0 | h1
          · exact Or.inl ⟨hv, hv, h0⟩
          · exact Or.inr ⟨hv, hv, h1⟩
      have hindA : ∀ u ∈ A, ∀ v ∈ A, ¬ G.Adj u v := by
        intro u hu v hv hadj
        obtain ⟨_, huS, hu0⟩ := Finset.mem_filter.mp hu
        obtain ⟨_, hvS, hv0⟩ := Finset.mem_filter.mp hv
        exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu0.trans hv0.symm)
      have hindB : ∀ u ∈ B, ∀ v ∈ B, ¬ G.Adj u v := by
        intro u hu v hv hadj
        obtain ⟨_, huS, hu1⟩ := Finset.mem_filter.mp hu
        obtain ⟨_, hvS, hv1⟩ := Finset.mem_filter.mp hv
        exact col.valid (show (G.induce (S : Set V)).Adj ⟨u, huS⟩ ⟨v, hvS⟩ from hadj) (hu1.trans hv1.symm)
      have hAle3 : A.card ≤ 3 := indep_le_three_of_connected_forest_le_four G hconn hf hindA
      have hBle3 : B.card ≤ 3 := indep_le_three_of_connected_forest_le_four G hconn hf hindB
      have hABsum : A.card + B.card = 6 := by
        rw [← Finset.card_union_of_disjoint hdisjAB, hunionAB, hScard]
      have hA3 : A.card = 3 := by omega
      have hB3 : B.card = 3 := by omega
      obtain ⟨x, y, w, hw, hws⟩ :=
        hamiltonian_path_of_k3_forest_le_four G hconn hf hdisjAB hA3 hB3 hindA hindB

      have h1_mem : 1 ∈ {k : ℕ | ∃ F : Finset (Finset V), F.card = k ∧
          (∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T) ∧
          (∀ v : V, ∃ S ∈ F, v ∈ S) ∧
          ∀ S ∈ F, ∃ x y : V, ∃ w : G.Walk x y, w.IsPath ∧ w.support.toFinset = S} := by
        refine ⟨{Finset.univ}, Finset.card_singleton _, ?_, ?_, ?_⟩
        · intro T1 hT1 T2 hT2 hne
          rw [Finset.mem_singleton.mp hT1, Finset.mem_singleton.mp hT2] at hne
          exact False.elim (hne rfl)
        · intro v
          exact ⟨Finset.univ, Finset.mem_singleton_self _, Finset.mem_univ v⟩
        · intro T hT
          rw [Finset.mem_singleton.mp hT]
          exact ⟨x, y, w, hw, hws⟩
      have hple1 : p ≤ 1 := Nat.sInf_le h1_mem
      omega

end ForestCoverBipartiteF4
