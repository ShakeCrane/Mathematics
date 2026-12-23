module
public import QuartileTwoDomination.Core

@[expose] public section

/-! A cyclic switch. Every block loses at most one unit of two-domination. -/
open Finset SimpleGraph
open scoped Classical
namespace WrittenOnTheWall.QuartileTwoDomination.Switch
open WrittenOnTheWall.QuartileTwoDomination.Core

variable {V : Type} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma minimum (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Finset V, D.card = gamma2 G ∧ IsTwoDom G D := by
  have hs : {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsTwoDom G D}.Nonempty :=
    ⟨_, univ, rfl, by intro v hv; simp at hv⟩
  exact Nat.sInf_mem hs

lemma removable (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ v, 2 ≤ G.degree v) :
    ∃ a b, G.Adj a b ∧ (G.deleteEdges {s(a,b)}).Connected := by
  obtain ⟨v⟩ := hc.nonempty
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    (lt_trans (show 1 < G.degree v from hd v) (G.degree_lt_card_verts v))
  by_contra! h
  have ht : G.IsTree := ⟨hc, isAcyclic_iff_forall_adj_isBridge.mpr
    (fun a b hab => Classical.byContradiction fun hn =>
      h a b hab (hc.preconnected.connected_deleteEdges_of_not_isBridge hn))⟩
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  have := hd x
  omega

variable {k : ℕ} (H : Fin k → SimpleGraph V) (a b : Fin k → V)

def link (u v : Fin k × V) : Prop :=
  u.1 ≠ v.1 ∧ u.2 = b u.1 ∧ v.1 = finRotate k u.1 ∧ v.2 = a v.1

def join : SimpleGraph (Fin k × V) where
  Adj u v :=
    (u.1 = v.1 ∧ ((H u.1).deleteEdges {s(a u.1,b u.1)}).Adj u.2 v.2) ∨
    link a b u v ∨ link a b v u
  symm := ⟨by
    rintro ⟨i,x⟩ ⟨j,y⟩ (⟨h,e⟩|h|h)
    · change i = j at h
      subst j
      exact .inl ⟨rfl, e.symm⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)⟩
  loopless := ⟨by
    rintro ⟨i,x⟩ (⟨_,e⟩|h|h)
    · exact e.ne rfl
    all_goals simp [link] at h⟩

lemma rotate_ne (hk : 2 ≤ k) (i : Fin k) : i ≠ finRotate k i := by
  cases k with
  | zero => omega
  | succ m =>
    intro eq
    have h := congrArg Fin.val eq
    rw [finRotate_apply, Fin.val_add_one] at h
    split at h
    · next hi => rw [hi, Fin.val_last] at h; omega
    · omega

omit [Fintype V] [DecidableEq V] in
lemma connected (hk : 2 ≤ k)
    (hc : ∀ i, ((H i).deleteEdges {s(a i,b i)}).Connected) :
    (join H a b).Connected := by
  have : NeZero k := ⟨by omega⟩
  have within : ∀ i x y, (join H a b).Reachable (i,x) (i,y) := by
    intro i x y
    let f : ((H i).deleteEdges {s(a i,b i)}) →g join H a b :=
      ⟨fun x => (i,x), fun {_ _} h => Or.inl ⟨rfl,h⟩⟩
    exact ((hc i) x y).map f
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(0,a 0), ?_⟩
  rintro ⟨i,x⟩
  have go (r : ℕ) : (join H a b).Reachable (0,a 0)
      (((finRotate k)^[r]) 0, a (((finRotate k)^[r]) 0)) := by
    induction r with
    | zero => exact Reachable.refl _
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      let j := ((finRotate k)^[r]) 0
      have e : (join H a b).Adj (j,b j) (finRotate k j, a (finRotate k j)) :=
        Or.inr (Or.inl ⟨rotate_ne hk j, rfl, rfl, rfl⟩)
      exact ih.trans ((within j _ _).trans e.reachable)
  have h := go i.val
  rw [← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add] at h
  exact h.trans (within i _ _)

/-- Route each old neighbour to its new location. -/
def route (i : Fin k) (x y : V) : Fin k × V :=
  if x = b i ∧ y = a i then (finRotate k i, a (finRotate k i))
  else if x = a i ∧ y = b i then ((finRotate k).symm i, b ((finRotate k).symm i))
  else (i,y)

omit [Fintype V] in
lemma routes (hk : 2 ≤ k) (he : ∀ i, (H i).Adj (a i) (b i))
    (i : Fin k) (x : V) (z : Fin k × V) :
    (join H a b).Adj (i,x) z ↔ ∃ y, (H i).Adj x y ∧ route a b i x y = z := by
  have hn := (he i).ne
  have hr := rotate_ne hk i
  have hp : (finRotate k).symm i ≠ i := by
    intro h
    have h1 := (finRotate k).apply_symm_apply i
    rw [h] at h1
    exact hr h1.symm
  rcases z with ⟨j,z⟩
  simp only [join, link, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (⟨rfl,h,e⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,h,rfl⟩)
    · exact ⟨z,h, by unfold route; split_ifs <;> grind⟩
    · exact ⟨a i,(he i).symm,by simp [route]⟩
    · have hj : (finRotate k).symm i = j := by rw [h, Equiv.symm_apply_apply]
      exact ⟨b i,he i,by simp [route,hn,hj]⟩
  · rintro ⟨y,h,e⟩
    unfold route at e
    split_ifs at e
    · exact Or.inr (Or.inl (by grind))
    · have hi := (finRotate k).apply_symm_apply i
      exact Or.inr (Or.inr (by grind))
    · exact Or.inl (by grind)

omit [Fintype V] in
lemma route_injective (hk : 2 ≤ k) (he : ∀ i, (H i).Adj (a i) (b i))
    (i : Fin k) (x : V) : Function.Injective (route a b i x) := by
  have hn := (he i).ne
  have hr := rotate_ne hk i
  have hp : (finRotate k).symm i ≠ i := by
    intro h
    have h1 := (finRotate k).apply_symm_apply i
    rw [h] at h1
    exact hr h1.symm
  intro u v e
  unfold route at e
  split_ifs at e <;> grind

lemma degree (hk : 2 ≤ k) (he : ∀ i, (H i).Adj (a i) (b i))
    (i : Fin k) (x : V) :
    (join H a b).degree (i,x) = (H i).degree x := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  symm
  apply card_bij (fun y _ => route a b i x y)
  · intro y hy
    exact (mem_neighborFinset _ _ _).mpr ((routes H a b hk he i x _).mpr
      ⟨_,(mem_neighborFinset _ _ _).mp hy,rfl⟩)
  · exact fun _ _ _ _ e => route_injective H a b hk he i x e
  · intro z hz
    obtain ⟨y,hy,e⟩ := (routes H a b hk he i x z).mp ((mem_neighborFinset _ _ _).mp hz)
    exact ⟨y,(mem_neighborFinset _ _ _).mpr hy,e⟩
/-- In each block adding the incoming endpoint suffices. Its mate regains
the deleted edge, even when both endpoints used outside neighbours. -/
lemma restrict (hk : 2 ≤ k) (he : ∀ i, (H i).Adj (a i) (b i))
    {D : Finset (Fin k × V)} (hD : IsTwoDom (join H a b) D) (i : Fin k) :
    IsTwoDom (H i) (insert (a i) (univ.filter fun x => (i,x) ∈ D)) := by
  intro x hx
  simp only [mem_insert,mem_filter,mem_univ,true_and,not_or] at hx
  let T := insert (a i) (univ.filter fun x => (i,x) ∈ D)
  have pull (z) (hz : z ∈ D.filter ((join H a b).Adj (i,x))) :
      ∃ y ∈ T.filter ((H i).Adj x), route a b i x y = z := by
    obtain ⟨hm,hadj⟩ := mem_filter.mp hz
    obtain ⟨y,hy,rfl⟩ := (routes H a b hk he i x z).mp hadj
    refine ⟨y,mem_filter.mpr ⟨?_,hy⟩,rfl⟩
    by_cases h : y = a i
    · simp [T,h]
    · simp [route,h,hx.1] at hm
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hm⟩)
  obtain ⟨u,hu,v,hv,huv⟩ := one_lt_card.mp (hD (i,x) hx.2)
  obtain ⟨y,hy,ey⟩ := pull u hu
  obtain ⟨z,hz,ez⟩ := pull v hv
  exact one_lt_card.mpr ⟨y,hy,z,hz,fun h => huv (ey.symm.trans ((congrArg _ h).trans ez))⟩

lemma loss (hk : 2 ≤ k) (he : ∀ i, (H i).Adj (a i) (b i)) :
    ∑ i, gamma2 (H i) ≤ gamma2 (join H a b) + k := by
  obtain ⟨D,hc,hD⟩ := minimum (join H a b)
  have parts : ∑ i, (univ.filter fun x => (i,x) ∈ D).card = D.card := by
    simp_rw [card_filter]
    rw [← Fintype.sum_prod_type (fun z => if z ∈ D then (1 : ℕ) else 0)]
    simp
  calc
    _ ≤ ∑ i, ((univ.filter fun x => (i,x) ∈ D).card + 1) :=
      sum_le_sum fun i _ => (gamma2_le_card _ (restrict H a b hk he hD i)).trans
        (card_insert_le _ _)
    _ = _ := by rw [sum_add_distrib,parts,hc]; simp

theorem cyclic_switch (hk : 2 ≤ k) (hc : ∀ i, (H i).Connected)
    (hd : ∀ i v, 2 ≤ (H i).degree v) :
    ∃ G : SimpleGraph (Fin k × V), G.Connected ∧
      (∀ i x, G.degree (i,x) = (H i).degree x) ∧
      ∑ i, gamma2 (H i) ≤ gamma2 G + k := by
  choose a b he hcut using fun i => removable (H i) (hc i) (hd i)
  exact ⟨join H a b, connected H a b hk hcut, degree H a b hk he, loss H a b hk he⟩

end WrittenOnTheWall.QuartileTwoDomination.Switch
