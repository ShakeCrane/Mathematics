module
public import QuartileTwoDomination.Switch

@[expose] public section

/-! The order statistic uses the same sorted list as the reduction lemmas. -/
open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core
open scoped Classical
namespace WrittenOnTheWall.QuartileTwoDomination.Barrier

lemma quartile_upper {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (q : ℕ) (hi : 0 < Fintype.card V / 4)
    (hc : Fintype.card V / 4 ≤ (univ.filter fun v => G.degree v ≤ q).card) :
    quartileDeg G ≤ q := by
  let j := Fintype.card V / 4 - 1
  have hlen : (sortedDegs G).length = Fintype.card V := by simp [sortedDegs]
  have hj : j < (sortedDegs G).length := by unfold j; omega
  change (sortedDegs G).getD j 0 ≤ q
  rw [List.getD_eq_getElem _ _ hj]
  by_contra! h
  let P := fun x : ℕ => decide (x ≤ q)
  have hz : ((sortedDegs G).drop j).countP P = 0 := by
    apply List.countP_eq_zero.mpr
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_drop]
    have hjr : j+r < (sortedDegs G).length := by rw [List.length_drop] at hr; omega
    have he : (sortedDegs G)[j] ≤ (sortedDegs G)[j+r] := by
      by_cases e : r = 0
      · subst r; exact le_rfl
      · have hp : List.Pairwise (· ≤ ·) (sortedDegs G) := Multiset.pairwise_sort _ _
        exact List.pairwise_iff_getElem.mp hp j (j+r) hj hjr (by omega)
    exact fun hp => (not_le_of_gt (h.trans_le he)) (of_decide_eq_true hp)
  have hcount : (sortedDegs G).countP P = (univ.filter fun v => G.degree v ≤ q).card := by
    have hp : (sortedDegs G : Multiset ℕ) = univ.val.map (fun v => G.degree v) :=
      Multiset.sort_eq _ _
    rw [← Multiset.coe_countP,hp,Multiset.countP_map]
    simp [Finset.card_def]
  rw [← hcount,← List.take_append_drop j (sortedDegs G),List.countP_append,hz] at hc
  have ht : ((sortedDegs G).take j).countP P ≤ ((sortedDegs G).take j).length :=
    List.countP_le_length
  rw [List.length_take] at ht
  unfold j at *
  omega

lemma count_first {k m : ℕ} (r : ℕ) (hr : r ≤ k) :
    (univ.filter fun v : Fin k × Fin m => v.1.val < r).card = r*m := by
  have he : (univ.filter fun v : Fin k × Fin m => v.1.val < r) =
      (univ.filter fun i : Fin k => i.val < r) ×ˢ (univ : Finset (Fin m)) := by
    ext; simp
  rw [he,card_product,Fin.card_filter_val_lt,min_eq_right hr,card_fin]

abbrev Blocks (t : ℕ) := Fin (4*t)
abbrev Vertices (t m : ℕ) := Blocks t × Fin m

theorem profile {t m : ℕ} (ht : 2 ≤ t) (hm : 0 < m) (G : SimpleGraph (Vertices t m))
    (hd : ∀ (i : Blocks t) (x : Fin m), G.degree (i,x) = i.val + 3) :
    2 < Fintype.card (Vertices t m) ∧ 4 ∣ Fintype.card (Vertices t m) ∧
    lowDegCount G = 0 ∧ maxDegMult G = m ∧ quartileDeg G = t+2 := by
  have hcard : Fintype.card (Vertices t m) = 4*(t*m) := by
    simp [Vertices,Blocks,mul_assoc]
  have htm : 0 < t*m := Nat.mul_pos (by omega) hm
  have hn : 2 < Fintype.card (Vertices t m) := by omega
  have h4 : 4 ∣ Fintype.card (Vertices t m) := ⟨_,hcard⟩
  have hi : Fintype.card (Vertices t m) / 4 = t*m := by omega
  refine ⟨hn,h4,?_,?_,le_antisymm ?_ ?_⟩
  · simp [lowDegCount,hd]
  · have fiber (v : Vertices t m) :
        (univ.filter fun w => G.degree w = G.degree v).card = m := by
      have eq : (univ.filter fun w => G.degree w = G.degree v) =
          ({v.1} : Finset (Blocks t)) ×ˢ (univ : Finset (Fin m)) := by
        rcases v with ⟨j,y⟩
        ext ⟨i,x⟩
        simp [hd,Fin.ext_iff,eq_comm]
      rw [eq,card_product,card_singleton,one_mul,card_fin]
    have : Nonempty (Vertices t m) := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := this
    exact le_antisymm (Finset.sup_le fun w _ => (fiber w).le)
      ((fiber v).ge.trans (le_sup (f := fun w =>
        (univ.filter fun z => G.degree z = G.degree w).card) (mem_univ v)))
  · apply quartile_upper _ _ (by omega)
    rw [hi,← count_first (k := 4*t) (m := m) t (by omega)]
    apply card_le_card
    rintro ⟨i,x⟩ hx
    simp only [mem_filter,mem_univ,true_and,hd] at hx ⊢
    omega
  · by_contra! h
    have h1 := quartile_le_count_deg_le G hn h4
    have h2 : (univ.filter fun v => G.degree v ≤ quartileDeg G) ⊆
        (univ.filter fun v : Vertices t m => v.1.val < t-1) := by
      rintro ⟨i,x⟩ hx
      simp only [mem_filter,mem_univ,true_and,hd] at hx ⊢
      omega
    have h3 := h1.trans (card_le_card h2)
    rw [hi,count_first _ (by omega)] at h3
    exact (Nat.mul_lt_mul_of_pos_right (show t-1 < t by omega) hm).not_ge h3

theorem regular_ring {t m : ℕ} (ht : 2 ≤ t) (hm : 0 < m)
    (H : Blocks t → SimpleGraph (Fin m)) (hc : ∀ i, (H i).Connected)
    (hd : ∀ i, (H i).IsRegularOfDegree (i.val + 3)) :
    ∃ G : SimpleGraph (Vertices t m), G.Connected ∧
      2 < Fintype.card (Vertices t m) ∧ 4 ∣ Fintype.card (Vertices t m) ∧
      lowDegCount G = 0 ∧ maxDegMult G = m ∧ quartileDeg G = t+2 ∧
      Fintype.card (Vertices t m) = 4*t*m ∧
      (∀ (i : Blocks t) (x : Fin m), G.degree (i,x) = i.val + 3) ∧
      ∑ i, gamma2 (H i) ≤ gamma2 G + 4*t := by
  obtain ⟨G,c,hg,loss⟩ := Switch.cyclic_switch H (by omega) hc
    (fun i v => by rw [hd i v]; omega)
  have deg (i : Blocks t) (x : Fin m) : G.degree (i,x) = i.val + 3 :=
    (hg i x).trans (hd i x)
  obtain ⟨n,d,a,b,q⟩ := profile ht hm G deg
  exact ⟨G,c,n,d,a,b,q,by simp [Vertices, Blocks],deg,loss⟩

end WrittenOnTheWall.QuartileTwoDomination.Barrier
