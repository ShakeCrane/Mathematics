module
public import Mathlib
public import QuartileTwoDomination.Core

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.Hypergeom

open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact hypergeometric upper-bound kernel for a vertex of degree `d` in `H` (`|H| = nH`,
sample size `k`). Equals `0` whenever `nH - 1 - d < k - 1` (i.e. `d > nH - k`). -/
def gH (nH k d : ℕ) : ℕ :=
  Nat.choose (nH - 1 - d) k + d * Nat.choose (nH - 1 - d) (k - 1)

lemma gH_eq_zero_of_gt {nH k d : ℕ} (hk : 2 ≤ k) (hd : nH - k < d) : gH nH k d = 0 := by
  have h1 : nH - 1 - d < k := by omega
  have h2 : nH - 1 - d < k - 1 := by omega
  simp [gH, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

/-- General fixed-size `k`-subset hypergeometric averaging theorem on `H = univ \ L`. -/
theorem universal_hypergeom_gamma2_lt
    (nH k a B : ℕ) (hk : 1 ≤ k) (_hk_le : k ≤ nH)
    (ha : lowDegCount G = a)
    (hnH : Fintype.card V = a + nH)
    (hbound : (a + k) * Nat.choose nH k + ∑ v ∈ Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)),
        gH nH k (G.degree v) < B * Nat.choose nH k) :
    gamma2 G < B := by
  set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  set H : Finset V := Finset.univ \ L
  have hL_card : L.card = a := ha
  have hH_card : H.card = nH := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    change H.card + L.card = Finset.univ.card at h
    rw [Finset.card_univ, hnH, hL_card] at h
    omega
  set F : Finset (Finset V) := H.powersetCard k
  have hF_card : F.card = Nat.choose nH k := by
    rw [Finset.card_powersetCard, hH_card]
  let bad : Finset V → Finset V :=
    fun A => (H \ A).filter (fun v => ((L ∪ A).filter (G.Adj v)).card ≤ 1)
  let D : Finset V → Finset V :=
    fun A => L ∪ A ∪ bad A
  have hD_dom : ∀ A ∈ F, IsTwoDom G (D A) := by
    intro A _ v hv
    have hvL : v ∉ L := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvA : v ∉ A := fun h => hv (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hvbad : v ∉ bad A := fun h => hv (Finset.mem_union_right _ h)
    have hvH : v ∈ H := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvL⟩
    have hvHA : v ∈ H \ A := Finset.mem_sdiff.mpr ⟨hvH, hvA⟩
    have hgt : ¬ ((L ∪ A).filter (G.Adj v)).card ≤ 1 := fun hle =>
      hvbad (Finset.mem_filter.mpr ⟨hvHA, hle⟩)
    have hsub : (L ∪ A).filter (G.Adj v) ⊆ (D A).filter (G.Adj v) := fun w hw =>
      Finset.mem_filter.mpr
        ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
    have hle := Finset.card_le_card hsub
    omega
  have hD_card : ∀ A ∈ F, (D A).card = (a + k) + (bad A).card := by
    intro A hA
    have hAsub : A ⊆ H := (Finset.mem_powersetCard.mp hA).1
    have hAcard : A.card = k := (Finset.mem_powersetCard.mp hA).2
    have hLA_disj : Disjoint L A := Finset.disjoint_left.mpr fun w hwL hwA =>
      (Finset.mem_sdiff.mp (hAsub hwA)).2 hwL
    have hLAbad_disj : Disjoint (L ∪ A) (bad A) := Finset.disjoint_left.mpr fun w hwLA hwbad => by
      have hwHA := (Finset.mem_filter.mp hwbad).1
      rcases Finset.mem_union.mp hwLA with hwL | hwA
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hwHA).1).2 hwL
      · exact (Finset.mem_sdiff.mp hwHA).2 hwA
    rw [show D A = (L ∪ A) ∪ bad A from rfl,
      Finset.card_union_of_disjoint hLAbad_disj,
      Finset.card_union_of_disjoint hLA_disj, hL_card, hAcard]
  have hdouble :
      ∑ A ∈ F, (bad A).card =
      ∑ v ∈ H, (F.filter (fun A => v ∈ bad A)).card := by
    calc ∑ A ∈ F, (bad A).card
        = ∑ A ∈ F, ∑ v ∈ H, if v ∈ bad A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext v
          simp only [Finset.mem_filter, bad, Finset.mem_sdiff]
          tauto
      _ = ∑ v ∈ H, ∑ A ∈ F, if v ∈ bad A then 1 else 0 := Finset.sum_comm
      _ = ∑ v ∈ H, (F.filter (fun A => v ∈ bad A)).card := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.card_filter]
  have hper_v : ∀ v ∈ H, (F.filter (fun A => v ∈ bad A)).card ≤ gH nH k (G.degree v) := by
    intro v hvH
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
    have hdeg_ge3 : 3 ≤ G.degree v := by
      by_contra hlt; push Not at hlt
      exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    set NL : Finset V := L.filter (G.Adj v)
    set NH : Finset V := (H.erase v).filter (G.Adj v)
    set M : Finset V := (H.erase v) \ NH
    have hHerase_card : (H.erase v).card = nH - 1 := by
      rw [Finset.card_erase_of_mem hvH, hH_card]
    have hdeg_split : G.degree v = NL.card + NH.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hdisj : Disjoint NL NH := Finset.disjoint_left.mpr fun w hw1 hw2 =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hw2).1).2).2
          (Finset.mem_filter.mp hw1).1
      have hunion : G.neighborFinset v = NL ∪ NH := by
        ext w
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, NL, NH,
          Finset.mem_filter, Finset.mem_erase, H, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          by_cases hwL : w ∈ L
          · exact Or.inl ⟨hwL, hadj⟩
          · exact Or.inr ⟨⟨fun h => G.loopless.irrefl v (h ▸ hadj), hwL⟩, hadj⟩
        · rintro (⟨_, hadj⟩ | ⟨_, hadj⟩) <;> exact hadj
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hM_card : M.card = nH - 1 - NH.card := by
      have hsub : NH ⊆ H.erase v := Finset.filter_subset _ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change M.card + NH.card = (H.erase v).card at h
      omega
    have hA_prop : ∀ A ∈ F.filter (fun A => v ∈ bad A),
        A ⊆ H.erase v ∧ A.card = k ∧ NL.card + (A ∩ NH).card ≤ 1 := by
      intro A hA
      have hAF := (Finset.mem_filter.mp hA).1
      have hvbad := (Finset.mem_filter.mp hA).2
      have hAsubH := (Finset.mem_powersetCard.mp hAF).1
      have hAcard := (Finset.mem_powersetCard.mp hAF).2
      have hvA : v ∉ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hvbad).1).2
      have hAsub : A ⊆ H.erase v := fun w hw =>
        Finset.mem_erase.mpr ⟨fun h => hvA (h ▸ hw), hAsubH hw⟩
      have hcard1 : ((L ∪ A).filter (G.Adj v)).card ≤ 1 := (Finset.mem_filter.mp hvbad).2
      have hdisj_LN : Disjoint NL (A ∩ NH) := Finset.disjoint_left.mpr fun w hw1 hw2 =>
        (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).1).2).2
          (Finset.mem_filter.mp hw1).1
      have hsub_LA : NL ∪ (A ∩ NH) ⊆ (L ∪ A).filter (G.Adj v) := by
        intro w hw
        rcases Finset.mem_union.mp hw with hw1 | hw2
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_filter.mp hw1).1, (Finset.mem_filter.mp hw1).2⟩
        · exact Finset.mem_filter.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hw2).1,
             (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2⟩
      have hle := Finset.card_le_card hsub_LA
      rw [Finset.card_union_of_disjoint hdisj_LN] at hle
      exact ⟨hAsub, hAcard, le_trans hle hcard1⟩
    by_cases hNL2 : 2 ≤ NL.card
    · have hempty : F.filter (fun A => v ∈ bad A) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro A hA
        have := (hA_prop A hA).2.2
        omega
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · by_cases hNL1 : NL.card = 1
      · have hsubM : F.filter (fun A => v ∈ bad A) ⊆ M.powersetCard k := by
          intro A hA
          obtain ⟨hAsub, hAcard, hsum⟩ := hA_prop A hA
          refine Finset.mem_powersetCard.mpr ⟨?_, hAcard⟩
          intro w hw
          refine Finset.mem_sdiff.mpr ⟨hAsub hw, fun hwNH => ?_⟩
          have hpos : 0 < (A ∩ NH).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, hwNH⟩⟩
          omega
        have hle := Finset.card_le_card hsubM
        rw [Finset.card_powersetCard, hM_card] at hle
        by_cases hd_hi : nH ≤ G.degree v
        · have hNH_le : NH.card ≤ nH - 1 := by
            rw [← hHerase_card]; exact Finset.card_le_card (Finset.filter_subset _ _)
          have hNH_eq : NH.card = nH - 1 := by omega
          rw [hNH_eq] at hle
          have hcz : Nat.choose (nH - 1 - (nH - 1)) k = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [hcz] at hle
          exact le_trans hle (Nat.zero_le _)
        · have heq_sub : nH - 1 - NH.card = (nH - 1 - G.degree v) + 1 := by omega
          have hk_eq : k = (k - 1).succ := by omega
          have hch : Nat.choose (nH - 1 - NH.card) k =
              Nat.choose (nH - 1 - G.degree v) (k - 1) + Nat.choose (nH - 1 - G.degree v) k := by
            rw [heq_sub, hk_eq, Nat.choose_succ_succ, ← hk_eq]
          rw [hch] at hle
          have hmul : Nat.choose (nH - 1 - G.degree v) (k - 1) ≤
              G.degree v * Nat.choose (nH - 1 - G.degree v) (k - 1) :=
            Nat.le_mul_of_pos_left _ (by omega)
          unfold gH
          omega
      · have hNL0 : NL.card = 0 := by omega
        have hNH_eq : NH.card = G.degree v := by omega
        have hsub_union : F.filter (fun A => v ∈ bad A) ⊆
            M.powersetCard k ∪ NH.biUnion (fun u => (M.powersetCard (k - 1)).image (insert u)) := by
          intro A hA
          obtain ⟨hAsub, hAcard, hsum⟩ := hA_prop A hA
          by_cases h0 : (A ∩ NH).card = 0
          · refine Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨?_, hAcard⟩)
            intro w hw
            refine Finset.mem_sdiff.mpr ⟨hAsub hw, fun hwNH => ?_⟩
            have hpos : 0 < (A ∩ NH).card := Finset.card_pos.mpr ⟨w, Finset.mem_inter.mpr ⟨hw, hwNH⟩⟩
            omega
          · have h1 : (A ∩ NH).card = 1 := by omega
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp h1
            have hu_mem : u ∈ A ∩ NH := hu_eq ▸ Finset.mem_singleton_self u
            have huA : u ∈ A := (Finset.mem_inter.mp hu_mem).1
            have huNH : u ∈ NH := (Finset.mem_inter.mp hu_mem).2
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huNH, ?_⟩)
            refine Finset.mem_image.mpr ⟨A.erase u, ?_, Finset.insert_erase huA⟩
            refine Finset.mem_powersetCard.mpr ⟨?_, by rw [Finset.card_erase_of_mem huA, hAcard]⟩
            intro w hw
            have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
            have hwA : w ∈ A := (Finset.mem_erase.mp hw).2
            refine Finset.mem_sdiff.mpr ⟨hAsub hwA, fun hwNH => ?_⟩
            have hw_int : w ∈ A ∩ NH := Finset.mem_inter.mpr ⟨hwA, hwNH⟩
            rw [hu_eq] at hw_int
            exact hwu (Finset.mem_singleton.mp hw_int)
        have hle := Finset.card_le_card hsub_union
        have hle_u := le_trans hle (Finset.card_union_le _ _)
        have hbi_le : (NH.biUnion (fun u => (M.powersetCard (k - 1)).image (insert u))).card ≤
            G.degree v * Nat.choose (nH - 1 - G.degree v) (k - 1) := by
          calc (NH.biUnion (fun u => (M.powersetCard (k - 1)).image (insert u))).card
              ≤ ∑ u ∈ NH, ((M.powersetCard (k - 1)).image (insert u)).card := Finset.card_biUnion_le
            _ ≤ ∑ _u ∈ NH, (M.powersetCard (k - 1)).card :=
                Finset.sum_le_sum fun _ _ => Finset.card_image_le
            _ = NH.card * Nat.choose M.card (k - 1) := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]
            _ = G.degree v * Nat.choose (nH - 1 - G.degree v) (k - 1) := by rw [hNH_eq, hM_card, hNH_eq]
        rw [Finset.card_powersetCard, hM_card, hNH_eq] at hle_u
        exact le_trans hle_u (Nat.add_le_add_left hbi_le _)
  have htot_lt : ∑ A ∈ F, (D A).card < B * F.card := by
    have hsum_D : ∑ A ∈ F, (D A).card = (a + k) * F.card + ∑ A ∈ F, (bad A).card := by
      rw [Finset.sum_congr rfl hD_card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      ring
    have hbad_le : ∑ A ∈ F, (bad A).card ≤ ∑ v ∈ H, gH nH k (G.degree v) := by
      rw [hdouble]
      exact Finset.sum_le_sum hper_v
    rw [hF_card] at hsum_D ⊢
    omega
  have hex : ∃ A ∈ F, (D A).card < B := by
    by_contra hall; push Not at hall
    have hge : B * F.card ≤ ∑ A ∈ F, (D A).card := by
      calc B * F.card = ∑ _A ∈ F, B := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ A ∈ F, (D A).card := Finset.sum_le_sum hall
    omega
  obtain ⟨A, hAF, hltB⟩ := hex
  exact lt_of_le_of_lt (gamma2_le_card G (hD_dom A hAF)) hltB

/-- Degree-multiplicity upper bound on `∑_{v ∈ H} gH nH k (deg v)` using `maxDegMult G ≤ m`. -/
lemma sum_gH_le_mult_sum
    (nH k m : ℕ) (hk : 2 ≤ k) (hm : maxDegMult G ≤ m) :
    ∑ v ∈ Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)), gH nH k (G.degree v) ≤
    ∑ d ∈ Finset.Ico 3 (nH - k + 1), m * gH nH k d := by
  set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  set H : Finset V := Finset.univ \ L
  have hzero : ∑ v ∈ H, gH nH k (G.degree v) =
      ∑ v ∈ H.filter (fun v => G.degree v ∈ Finset.Ico 3 (nH - k + 1)), gH nH k (G.degree v) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun v hvH hvnot => ?_
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
    have hge3 : 3 ≤ G.degree v := by
      by_contra hlt; push Not at hlt
      exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
    have hgt : nH - k < G.degree v := by
      by_contra hle; push Not at hle
      exact hvnot (Finset.mem_filter.mpr ⟨hvH, Finset.mem_Ico.mpr ⟨hge3, by omega⟩⟩)
    exact gH_eq_zero_of_gt hk hgt
  rw [hzero]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := H.filter (fun v => G.degree v ∈ Finset.Ico 3 (nH - k + 1)))
    (t := Finset.Ico 3 (nH - k + 1))
    (g := fun v => G.degree v)
    (f := fun v => gH nH k (G.degree v))
    (fun v hv => (Finset.mem_filter.mp hv).2)
  rw [← hfib]
  refine Finset.sum_le_sum fun d hd => ?_
  have heq_f : (H.filter (fun v => G.degree v ∈ Finset.Ico 3 (nH - k + 1))).filter
      (fun v => G.degree v = d) = H.filter (fun v => G.degree v = d) := by
    ext v; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hvH, _⟩, hvd⟩; exact ⟨hvH, hvd⟩
    · rintro ⟨hvH, hvd⟩; exact ⟨⟨hvH, hvd ▸ hd⟩, hvd⟩
  rw [heq_f, Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2]),
    Finset.sum_const, smul_eq_mul]
  have hcard_le : (H.filter (fun v => G.degree v = d)).card ≤ m := by
    have hsub : H.filter (fun v => G.degree v = d) ⊆ Finset.univ.filter (fun v => G.degree v = d) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans (card_filter_deg_eq_le G d) hm)
  exact Nat.mul_le_mul_right _ hcard_le

end WrittenOnTheWall.QuartileTwoDomination.Hypergeom
