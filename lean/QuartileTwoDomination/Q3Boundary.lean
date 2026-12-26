module
public import Mathlib

@[expose] public section

namespace QuartileQ3Boundary

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A 2-dominating set in `G`. -/
def IsTwoDom (D : Finset V) : Prop :=
  ∀ v : V, v ∉ D → 2 ≤ (D.filter (G.Adj v)).card

/-- The 2-domination number `γ_2(G)`. -/
noncomputable def gamma2 : ℕ :=
  sInf {k : ℕ | ∃ D : Finset V, D.card = k ∧ IsTwoDom G D}

/-- The set of vertices of degree at most 2. -/
def lowDegSet : Finset V :=
  Finset.univ.filter (fun v : V => G.degree v ≤ 2)

/-- Number of ordered cut edges from `S` to `Sᶜ`. -/
def cutSize (S : Finset V) : ℕ :=
  ∑ v ∈ S, (Sᶜ.filter (G.Adj v)).card

/-- Single-vertex pruning lemma: if `x ∈ D` has at least 2 neighbors in `D` and every
    outside neighbor `y ∈ N(x) \ D` has at least 3 neighbors in `D`, then `D.erase x`
    remains 2-dominating. -/
theorem isTwoDom_erase_of_redundant {D : Finset V} (hD : IsTwoDom G D) {x : V} (hx : x ∈ D)
    (hx_self : 2 ≤ (D.filter (G.Adj x)).card)
    (hx_nbrs : ∀ y : V, y ∉ D → G.Adj x y → 3 ≤ (D.filter (G.Adj y)).card) :
    IsTwoDom G (D.erase x) := by
  intro v hv
  by_cases hvx : v = x
  · subst hvx
    have hfilt : (D.erase v).filter (G.Adj v) = D.filter (G.Adj v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨⟨_, hw⟩, hadj⟩; exact ⟨hw, hadj⟩
      · intro ⟨hw, hadj⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, hw⟩, hadj⟩
    rw [hfilt]; exact hx_self
  · have hvD : v ∉ D := fun h => hv (Finset.mem_erase.mpr ⟨hvx, h⟩)
    by_cases hadj : G.Adj x v
    · have h3 := hx_nbrs v hvD hadj
      have hfilt : (D.erase x).filter (G.Adj v) = (D.filter (G.Adj v)).erase x := by
        ext w; simp [Finset.mem_filter, Finset.mem_erase]; tauto
      have hxmem : x ∈ D.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hx, hadj.symm⟩
      rw [hfilt, Finset.card_erase_of_mem hxmem]
      omega
    · have hfilt : (D.erase x).filter (G.Adj v) = D.filter (G.Adj v) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · intro ⟨⟨_, hw⟩, h⟩; exact ⟨hw, h⟩
        · intro ⟨hw, h⟩
          exact ⟨⟨fun heq => hadj (heq ▸ h.symm), hw⟩, h⟩
      rw [hfilt]; exact hD v hvD

lemma gamma2_le_card_erase_of_redundant {D : Finset V} (hD : IsTwoDom G D) {x : V} (hx : x ∈ D)
    (hx_self : 2 ≤ (D.filter (G.Adj x)).card)
    (hx_nbrs : ∀ y : V, y ∉ D → G.Adj x y → 3 ≤ (D.filter (G.Adj y)).card) :
    gamma2 G + 1 ≤ D.card := by
  have her := isTwoDom_erase_of_redundant G hD hx hx_self hx_nbrs
  have hle : gamma2 G ≤ (D.erase x).card := Nat.sInf_le ⟨D.erase x, rfl, her⟩
  have hcard : (D.erase x).card + 1 = D.card := Finset.card_erase_add_one hx
  omega

/-- Degree split across a partition `(S, Sᶜ)`. -/
lemma deg_eq_add_compl (S : Finset V) (v : V) :
    G.degree v = (S.filter (G.Adj v)).card + (Sᶜ.filter (G.Adj v)).card := by
  have hdisj : Disjoint (S.filter (G.Adj v)) (Sᶜ.filter (G.Adj v)) :=
    disjoint_compl_right.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hun : S.filter (G.Adj v) ∪ Sᶜ.filter (G.Adj v) = Finset.univ.filter (G.Adj v) := by
    rw [← Finset.filter_union, Finset.union_compl]
  rw [← Finset.card_union_of_disjoint hdisj, hun]
  have heq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
    ext w; simp [SimpleGraph.mem_neighborFinset]
  rw [heq, SimpleGraph.card_neighborFinset_eq_degree]

/-- Moving `v ∈ S` to `Sᶜ` changes `cutSize` by `|N(v) ∩ S| - |N(v) ∩ Sᶜ|`. -/
lemma cutSize_erase_eq {S : Finset V} {v : V} (hv : v ∈ S) :
    cutSize G (S.erase v) + (Sᶜ.filter (G.Adj v)).card =
      cutSize G S + (S.filter (G.Adj v)).card := by
  unfold cutSize
  rw [← Finset.add_sum_erase S (fun u => (Sᶜ.filter (G.Adj u)).card) hv]
  have hsum :
      ∑ u ∈ S.erase v, ((S.erase v)ᶜ.filter (G.Adj u)).card =
        ∑ u ∈ S.erase v, (Sᶜ.filter (G.Adj u)).card + (S.filter (G.Adj v)).card := by
    have hstep : ∀ u ∈ S.erase v,
        ((S.erase v)ᶜ.filter (G.Adj u)).card =
          (Sᶜ.filter (G.Adj u)).card + if G.Adj v u then 1 else 0 := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have hsub : (S.erase v)ᶜ.filter (G.Adj u) =
          Sᶜ.filter (G.Adj u) ∪ (if G.Adj v u then {v} else ∅) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_erase, Finset.mem_union]
        by_cases hG : G.Adj v u
        · simp only [ite_eq_left hG, Finset.mem_singleton]
          constructor
          · intro ⟨hnot, hadj⟩
            by_cases hwv : w = v
            · exact Or.inr hwv
            · exact Or.inl ⟨fun hw => hnot ⟨hwv, hw⟩, hadj⟩
          · intro hor
            rcases hor with ⟨hw, hadj⟩ | rfl
            · exact ⟨fun h => hw h.2, hadj⟩
            · exact ⟨fun h => h.1 rfl, hG.symm⟩
        · simp only [ite_eq_right hG, Finset.notMem_empty, or_false]
          constructor
          · intro ⟨hnot, hadj⟩
            exact ⟨fun hw => hnot ⟨fun heq => hG (heq ▸ hadj.symm), hw⟩, hadj⟩
          · intro ⟨hw, hadj⟩
            exact ⟨fun h => hw h.2, hadj⟩
      rw [hsub]
      by_cases hG : G.Adj v u
      · simp only [ite_eq_left hG]
        have hdisj : Disjoint (Sᶜ.filter (G.Adj u)) {v} := by
          simp [Finset.disjoint_singleton_right, Finset.mem_filter, hv]
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      · simp [ite_eq_right hG]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    congr 1
    have hfilt_eq : ((S.erase v).filter (G.Adj v)) = S.filter (G.Adj v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨⟨_, hw⟩, h⟩; exact ⟨hw, h⟩
      · intro ⟨hw, h⟩; exact ⟨⟨(G.ne_of_adj h).symm, hw⟩, h⟩
    rw [Finset.sum_boole, Nat.cast_id, hfilt_eq]
  omega

/-- Every vertex `v ∈ S` in a Max-Cut has at least half its neighbors in `Sᶜ`. -/
lemma maxCut_mem_le_compl {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S)
    {v : V} (hv : v ∈ S) :
    (S.filter (G.Adj v)).card ≤ (Sᶜ.filter (G.Adj v)).card := by
  have h1 := cutSize_erase_eq G hv
  have h2 := hmax (S.erase v)
  omega

/-- Symmetry of `cutSize`. -/
lemma cutSize_compl (S : Finset V) : cutSize G Sᶜ = cutSize G S := by
  unfold cutSize
  have h1 : ∀ u ∈ Sᶜ, (Sᶜᶜ.filter (G.Adj u)).card = (S.filter (G.Adj u)).card := by
    intro u _; simp [compl_compl]
  rw [Finset.sum_congr rfl h1]
  have swap : ∀ (A B : Finset V),
      ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
    intro A B
    calc ∑ u ∈ A, (B.filter (G.Adj u)).card
        = ∑ u ∈ A, ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
          apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ v ∈ B, ∑ u ∈ A, if G.Adj u v then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ B, ∑ u ∈ A, if G.Adj v u then 1 else 0 := by
          apply Finset.sum_congr rfl; intro v _
          apply Finset.sum_congr rfl; intro u _
          by_cases h : G.Adj u v
          · simp [h, h.symm]
          · simp [h, show ¬ G.Adj v u from fun h' => h h'.symm]
      _ = ∑ v ∈ B, (A.filter (G.Adj v)).card := by
          apply Finset.sum_congr rfl; intro v _; rw [Finset.sum_boole, Nat.cast_id]
  exact swap Sᶜ S

/-- Every vertex `v ∉ S` in a Max-Cut has at least half its neighbors in `S`. -/
lemma maxCut_not_mem_le {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S)
    {v : V} (hv : v ∉ S) :
    (Sᶜ.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card := by
  have hmax' : ∀ T : Finset V, cutSize G T ≤ cutSize G Sᶜ := by
    intro T; rw [cutSize_compl]; exact hmax T
  have h := maxCut_mem_le_compl G hmax' (Finset.mem_compl.mpr hv)
  simpa [compl_compl] using h

/-- Standard Max-Cut 2-dominating set `D1(S) = S ∪ (Sᶜ ∩ lowDegSet)`. -/
def maxCutD1 (S : Finset V) : Finset V := S ∪ (Sᶜ ∩ lowDegSet G)

lemma maxCutD1_isTwoDom {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S) :
    IsTwoDom G (maxCutD1 G S) := by
  intro v hv
  have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
  have hvA : v ∉ lowDegSet G := fun h =>
    hv (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvS, h⟩))
  have hdeg3 : 3 ≤ G.degree v := by
    have : ¬ G.degree v ≤ 2 := fun h => hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
    omega
  have hsp := deg_eq_add_compl G S v
  have hle := maxCut_not_mem_le G hmax hvS
  exact le_trans (by omega : 2 ≤ (S.filter (G.Adj v)).card)
    (Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_left))

lemma card_maxCutD1_add_compl (S : Finset V) :
    (maxCutD1 G S).card + (maxCutD1 G Sᶜ).card = Fintype.card V + (lowDegSet G).card := by
  have h1 : (maxCutD1 G S).card = S.card + (Sᶜ ∩ lowDegSet G).card := by
    unfold maxCutD1
    apply Finset.card_union_of_disjoint
    exact disjoint_compl_right.mono_right Finset.inter_subset_left
  have h2 : (maxCutD1 G Sᶜ).card = Sᶜ.card + (S ∩ lowDegSet G).card := by
    unfold maxCutD1
    rw [compl_compl]
    apply Finset.card_union_of_disjoint
    exact disjoint_compl_left.mono_right Finset.inter_subset_left
  have hS : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  have hA : (S ∩ lowDegSet G).card + (Sᶜ ∩ lowDegSet G).card = (lowDegSet G).card := by
    have hdisj : Disjoint (S ∩ lowDegSet G) (Sᶜ ∩ lowDegSet G) :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.union_inter_distrib_right,
      Finset.union_compl, Finset.univ_inter]
  omega

/-- Rigidity: if `2 * γ_2(G) = n + a`, then in ANY Max-Cut `(S, Sᶜ)`, every degree-2 vertex
    has exactly 1 neighbor in `S` and 1 neighbor in `Sᶜ`. -/
theorem deg_two_split_of_two_mul_gamma2_eq {S : Finset V}
    (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S)
    (heq : 2 * gamma2 G = Fintype.card V + (lowDegSet G).card)
    {v : V} (hvdeg : G.degree v = 2) :
    (S.filter (G.Adj v)).card = 1 ∧ (Sᶜ.filter (G.Adj v)).card = 1 := by
  have hsum := card_maxCutD1_add_compl G S
  have hD1_dom := maxCutD1_isTwoDom G hmax
  have hmax' : ∀ T : Finset V, cutSize G T ≤ cutSize G Sᶜ := by
    intro T; rw [cutSize_compl]; exact hmax T
  have hD2_dom := maxCutD1_isTwoDom G hmax'
  have hγ1 : gamma2 G ≤ (maxCutD1 G S).card := Nat.sInf_le ⟨_, rfl, hD1_dom⟩
  have hγ2 : gamma2 G ≤ (maxCutD1 G Sᶜ).card := Nat.sInf_le ⟨_, rfl, hD2_dom⟩
  have hD1_eq : (maxCutD1 G S).card = gamma2 G := by omega
  have hD2_eq : (maxCutD1 G Sᶜ).card = gamma2 G := by omega
  have hsp := deg_eq_add_compl G S v
  by_cases hvS : v ∈ S
  · have hle := maxCut_mem_le_compl G hmax hvS
    have hne : (Sᶜ.filter (G.Adj v)).card ≠ 2 := by
      intro h2
      have hv_in : v ∈ maxCutD1 G Sᶜ :=
        Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨by simpa [compl_compl] using hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩)
      have hdom' : IsTwoDom G ((maxCutD1 G Sᶜ).erase v) := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          have hsub : Sᶜ.filter (G.Adj w) ⊆ ((maxCutD1 G Sᶜ).erase w).filter (G.Adj w) := by
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, Finset.mem_union_left _ hu.1⟩, hu.2⟩
          exact le_trans (by omega : 2 ≤ (Sᶜ.filter (G.Adj w)).card) (Finset.card_le_card hsub)
        · have hwD : w ∉ maxCutD1 G Sᶜ := fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
          have hwS : w ∈ S := by
            by_contra hn
            exact hwD (Finset.mem_union_left _ (Finset.mem_compl.mpr hn))
          have hwA : w ∉ lowDegSet G := fun h =>
            hwD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨by simpa [compl_compl] using hwS, h⟩))
          have hdeg3 : 3 ≤ G.degree w := by
            have : ¬ G.degree w ≤ 2 := fun h => hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
            omega
          have hw_sp := deg_eq_add_compl G S w
          have hw_le := maxCut_mem_le_compl G hmax hwS
          have hsub : Sᶜ.filter (G.Adj w) ⊆ ((maxCutD1 G Sᶜ).erase v).filter (G.Adj w) := by
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_compl.mp hu.1) (heq ▸ hvS),
              Finset.mem_union_left _ hu.1⟩, hu.2⟩
          exact le_trans (by omega : 2 ≤ (Sᶜ.filter (G.Adj w)).card) (Finset.card_le_card hsub)
      have hlt : gamma2 G ≤ ((maxCutD1 G Sᶜ).erase v).card := Nat.sInf_le ⟨_, rfl, hdom'⟩
      have hcard := Finset.card_erase_add_one hv_in
      omega
    omega
  · have hle := maxCut_not_mem_le G hmax hvS
    have hne : (S.filter (G.Adj v)).card ≠ 2 := by
      intro h2
      have hv_in : v ∈ maxCutD1 G S :=
        Finset.mem_union_right _ (Finset.mem_inter.mpr
          ⟨Finset.mem_compl.mpr hvS, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩⟩)
      have hdom' : IsTwoDom G ((maxCutD1 G S).erase v) := by
        intro w hw
        by_cases hwv : w = v
        · subst hwv
          have hsub : S.filter (G.Adj w) ⊆ ((maxCutD1 G S).erase w).filter (G.Adj w) := by
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hu.2).symm, Finset.mem_union_left _ hu.1⟩, hu.2⟩
          exact le_trans (by omega : 2 ≤ (S.filter (G.Adj w)).card) (Finset.card_le_card hsub)
        · have hwD : w ∉ maxCutD1 G S := fun h => hw (Finset.mem_erase.mpr ⟨hwv, h⟩)
          have hwS : w ∉ S := fun h => hwD (Finset.mem_union_left _ h)
          have hwA : w ∉ lowDegSet G := fun h =>
            hwD (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hwS, h⟩))
          have hdeg3 : 3 ≤ G.degree w := by
            have : ¬ G.degree w ≤ 2 := fun h => hwA (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩)
            omega
          have hw_sp := deg_eq_add_compl G S w
          have hw_le := maxCut_not_mem_le G hmax hwS
          have hsub : S.filter (G.Adj w) ⊆ ((maxCutD1 G S).erase v).filter (G.Adj w) := by
            intro u hu
            simp only [Finset.mem_filter] at hu ⊢
            exact ⟨Finset.mem_erase.mpr ⟨fun heq => hvS (heq ▸ hu.1),
              Finset.mem_union_left _ hu.1⟩, hu.2⟩
          exact le_trans (by omega : 2 ≤ (S.filter (G.Adj w)).card) (Finset.card_le_card hsub)
      have hlt : gamma2 G ≤ ((maxCutD1 G S).erase v).card := Nat.sInf_le ⟨_, rfl, hdom'⟩
      have hcard := Finset.card_erase_add_one hv_in
      omega
    omega

/-- Flipping a split degree-2 vertex preserves `cutSize` (producing another Max-Cut). -/
theorem flip_deg_two_preserves_cutSize {S : Finset V} {v : V} (hv : v ∈ S)
    (hsplit : (S.filter (G.Adj v)).card = 1 ∧ (Sᶜ.filter (G.Adj v)).card = 1) :
    cutSize G (S.erase v) = cutSize G S := by
  have h := cutSize_erase_eq G hv
  omega

/-- Exact degree-multiplicity forcing for `(m = 2, a = 4)` on a connected graph of order `n > 2`:
    there are EXACTLY 2 leaves (`deg = 1`) and EXACTLY 2 vertices of degree `2`. -/
theorem q3_boundary_exact_low_degs (hconn : G.Connected) (hn : 2 < Fintype.card V)
    (hm : ∀ k : ℕ, (Finset.univ.filter (fun v : V => G.degree v = k)).card ≤ 2)
    (ha : (lowDegSet G).card = 4) :
    (Finset.univ.filter (fun v : V => G.degree v = 1)).card = 2 ∧
    (Finset.univ.filter (fun v : V => G.degree v = 2)).card = 2 := by
  have hpos : ∀ v : V, 1 ≤ G.degree v := by
    intro v
    have hcard : 1 < Fintype.card V := by omega
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hcard v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons hadj _ =>
      have : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset G v _).mpr hadj⟩
      rw [SimpleGraph.card_neighborFinset_eq_degree] at this; exact this
  have hsplit : lowDegSet G =
      Finset.univ.filter (fun v : V => G.degree v = 1) ∪
      Finset.univ.filter (fun v : V => G.degree v = 2) := by
    ext v
    simp only [lowDegSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    have := hpos v
    omega
  have hdisj : Disjoint
      (Finset.univ.filter (fun v : V => G.degree v = 1))
      (Finset.univ.filter (fun v : V => G.degree v = 2)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hsum : (Finset.univ.filter (fun v : V => G.degree v = 1)).card +
      (Finset.univ.filter (fun v : V => G.degree v = 2)).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, ha]
  have h1 := hm 1
  have h2 := hm 2
  omega

/-- Exact high-degree side-balance on `(n = 24, a = 4, γ_2 = 14)`: for EVERY Max-Cut `(S, Sᶜ)`,
    BOTH `S \ lowDegSet G` and `Sᶜ \ lowDegSet G` have cardinality **exactly `10`**! -/
theorem q3_boundary_high_side_cards_eq_ten
    (hn : Fintype.card V = 24)
    (ha : (lowDegSet G).card = 4)
    (hγ : gamma2 G = 14)
    {S : Finset V} (hmax : ∀ T : Finset V, cutSize G T ≤ cutSize G S) :
    (S \ lowDegSet G).card = 10 ∧ (Sᶜ \ lowDegSet G).card = 10 := by
  have hsum := card_maxCutD1_add_compl G S
  have hD1_dom := maxCutD1_isTwoDom G hmax
  have hmax' : ∀ T : Finset V, cutSize G T ≤ cutSize G Sᶜ := by
    intro T; rw [cutSize_compl]; exact hmax T
  have hD2_dom := maxCutD1_isTwoDom G hmax'
  have hγ1 : gamma2 G ≤ (maxCutD1 G S).card := Nat.sInf_le ⟨_, rfl, hD1_dom⟩
  have hγ2 : gamma2 G ≤ (maxCutD1 G Sᶜ).card := Nat.sInf_le ⟨_, rfl, hD2_dom⟩
  have hD1_eq : (maxCutD1 G S).card = 14 := by omega
  have hD2_eq : (maxCutD1 G Sᶜ).card = 14 := by omega
  have h1 : (maxCutD1 G S).card = S.card + (Sᶜ ∩ lowDegSet G).card := by
    unfold maxCutD1
    exact Finset.card_union_of_disjoint (disjoint_compl_right.mono_right Finset.inter_subset_left)
  have h2 : (maxCutD1 G Sᶜ).card = Sᶜ.card + (S ∩ lowDegSet G).card := by
    unfold maxCutD1
    have hcc : Sᶜᶜ = S := compl_compl S
    rw [hcc]
    exact Finset.card_union_of_disjoint (disjoint_compl_left.mono_right Finset.inter_subset_left)
  have hcard : S.card + Sᶜ.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl, Finset.card_univ]
  have hs1 : (S \ lowDegSet G).card + (S ∩ lowDegSet G).card = S.card :=
    Finset.card_sdiff_add_card_inter S (lowDegSet G)
  have hs2 : (Sᶜ \ lowDegSet G).card + (Sᶜ ∩ lowDegSet G).card = Sᶜ.card :=
    Finset.card_sdiff_add_card_inter Sᶜ (lowDegSet G)
  have ha_split : (S ∩ lowDegSet G).card + (Sᶜ ∩ lowDegSet G).card = (lowDegSet G).card := by
    rw [← Finset.card_union_of_disjoint (disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left)]
    congr 1; ext v; simp [Finset.mem_union, Finset.mem_inter]; tauto
  omega


end QuartileQ3Boundary
