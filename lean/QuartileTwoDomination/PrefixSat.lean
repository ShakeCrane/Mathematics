module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.SumBridge

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.PrefixSat

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom
open WrittenOnTheWall.QuartileTwoDomination.SumBridge

set_option maxRecDepth 4096

lemma card_deg_eq_le_mult
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m t : ℕ) (hmult : maxDegMult G ≤ m) :
    (Finset.univ.filter (fun v : V => G.degree v = t)).card ≤ m := by
  have hle_max : (Finset.univ.filter (fun v : V => G.degree v = t)).card ≤ maxDegMult G := by
    unfold maxDegMult
    by_cases hne : (Finset.univ.filter (fun v : V => G.degree v = t)).Nonempty
    · obtain ⟨w, hw⟩ := hne
      have ht : G.degree w = t := (Finset.mem_filter.mp hw).2
      rw [← ht]
      exact Finset.le_sup
        (f := fun v : V => (Finset.univ.filter (fun u => G.degree u = G.degree v)).card)
        (Finset.mem_univ w)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  exact le_trans hle_max hmult

/-- General prefix-saturation dichotomy from a single worst-case (`t = D`) `Nat` inequality. -/
theorem gamma2_lt_or_prefix_sat
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nH k m a D B : ℕ)
    (hk : 2 ≤ k) (hk_le : k ≤ nH) (hm : 1 ≤ m) (hD : 3 ≤ D)
    (hpref_le : (D - 3) * m + (m - 1) ≤ nH)
    (ha : lowDegCount G = a)
    (hmult : maxDegMult G ≤ m)
    (hnH : Fintype.card V = a + nH)
    (hdec : (a + k) * Nat.choose nH k +
      ((List.range ((D - 3) * m)).foldl (fun acc i => acc + gH nH k (3 + i / m)) 0 +
       (m - 1) * gH nH k D +
       (List.range (nH - (D - 3) * m - (m - 1))).foldl (fun acc i => acc + gH nH k (D + 1 + i / m)) 0) <
      B * Nat.choose nH k) :
    gamma2 G < B ∨
    ∀ t ∈ Finset.Ico 3 (D + 1), (Finset.univ.filter (fun v : V => G.degree v = t)).card = m := by
  by_cases hsat : ∀ t ∈ Finset.Ico 3 (D + 1),
      (Finset.univ.filter (fun v : V => G.degree v = t)).card = m
  · exact Or.inr hsat
  · left
    push Not at hsat
    obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := hsat
    have ht₀_le : (Finset.univ.filter (fun v : V => G.degree v = t₀)).card ≤ m :=
      card_deg_eq_le_mult G m t₀ hmult
    have ht₀_lt : (Finset.univ.filter (fun v : V => G.degree v = t₀)).card ≤ m - 1 := by omega
    set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
    set H : Finset V := Finset.univ \ L
    set S₁ : Finset V := H.filter (fun v => G.degree v ≤ D)
    set S₂ : Finset V := H.filter (fun v => D + 1 ≤ G.degree v)
    set n₁ : ℕ := (D - 3) * m + (m - 1)
    have hH_card : H.card = nH := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
      rw [Finset.card_univ, hnH] at h
      change H.card + lowDegCount G = a + nH at h
      rw [ha] at h
      omega
    have hpart : H = S₁ ∪ S₂ := by
      ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; constructor
      · intro hv
        by_cases h : G.degree v ≤ D
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, by omega⟩
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
      have := (Finset.mem_filter.mp hv1).2
      have := (Finset.mem_filter.mp hv2).2
      omega
    have hS1_sum :
        ∑ v ∈ S₁, gH nH k (G.degree v) ≤
        ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t - gH nH k t₀ := by
      have hfib : ∑ v ∈ S₁, gH nH k (G.degree v) =
          ∑ t ∈ Finset.Ico 3 (D + 1),
            (S₁.filter (fun v => G.degree v = t)).card * gH nH k t := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := S₁) (t := Finset.Ico 3 (D + 1)) (g := fun v => G.degree v)
          (f := fun v => gH nH k (G.degree v))]
        · refine Finset.sum_congr rfl fun t _ => ?_
          calc ∑ v ∈ S₁.filter (fun v => G.degree v = t), gH nH k (G.degree v)
              = ∑ _v ∈ S₁.filter (fun v => G.degree v = t), gH nH k t :=
                Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
            _ = (S₁.filter (fun v => G.degree v = t)).card * gH nH k t := by
                rw [Finset.sum_const, smul_eq_mul]
        · intro v hv
          have hvH := (Finset.mem_filter.mp hv).1
          have hvD := (Finset.mem_filter.mp hv).2
          have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
          have hge3 : 3 ≤ G.degree v := by
            by_contra h; push Not at h
            exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
          exact Finset.mem_Ico.mpr ⟨hge3, Nat.lt_succ_of_le hvD⟩
      rw [hfib]
      have hpt : ∀ t ∈ Finset.Ico 3 (D + 1),
          (S₁.filter (fun v => G.degree v = t)).card * gH nH k t ≤
          if t = t₀ then (m - 1) * gH nH k t else m * gH nH k t := by
        intro t _
        split_ifs with heq
        · subst heq
          refine Nat.mul_le_mul_right _ ?_
          refine le_trans (Finset.card_le_card fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩) ht₀_lt
        · refine Nat.mul_le_mul_right _ ?_
          refine le_trans (Finset.card_le_card fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
            (card_deg_eq_le_mult G m t hmult)
      have hsum_le := Finset.sum_le_sum hpt
      have heval :
          ∑ t ∈ Finset.Ico 3 (D + 1),
            (if t = t₀ then (m - 1) * gH nH k t else m * gH nH k t) =
          ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t - gH nH k t₀ := by
        have hadd : (∑ t ∈ Finset.Ico 3 (D + 1),
            (if t = t₀ then (m - 1) * gH nH k t else m * gH nH k t)) + gH nH k t₀ =
            ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t := by
          have : ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t =
              ∑ t ∈ Finset.Ico 3 (D + 1),
                ((if t = t₀ then (m - 1) * gH nH k t else m * gH nH k t) +
                 (if t = t₀ then gH nH k t else 0)) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            split_ifs with heq
            · have : (m - 1) * gH nH k t + 1 * gH nH k t = m * gH nH k t := by
                rw [← Nat.add_mul, Nat.sub_add_cancel hm]
              simpa using this.symm
            · simp
          rw [this, Finset.sum_add_distrib]
          simp [ht₀_mem]
        omega
      omega
    have hS1_card_le : S₁.card ≤ n₁ := by
      have hfib : S₁.card = ∑ t ∈ Finset.Ico 3 (D + 1),
          (S₁.filter (fun v => G.degree v = t)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun v => G.degree v) (t := Finset.Ico 3 (D + 1))]
        intro v hv
        have hvH := (Finset.mem_filter.mp hv).1
        have hvD := (Finset.mem_filter.mp hv).2
        have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
        have hge3 : 3 ≤ G.degree v := by
          by_contra h; push Not at h
          exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
        exact Finset.mem_Ico.mpr ⟨hge3, Nat.lt_succ_of_le hvD⟩
      rw [hfib]
      have hpt : ∀ t ∈ Finset.Ico 3 (D + 1),
          (S₁.filter (fun v => G.degree v = t)).card ≤ if t = t₀ then m - 1 else m := by
        intro t _
        split_ifs with heq
        · subst heq
          exact le_trans (Finset.card_le_card fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩) ht₀_lt
        · exact le_trans (Finset.card_le_card fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
            (card_deg_eq_le_mult G m t hmult)
      calc ∑ t ∈ Finset.Ico 3 (D + 1), (S₁.filter (fun v => G.degree v = t)).card
          ≤ ∑ t ∈ Finset.Ico 3 (D + 1), (if t = t₀ then m - 1 else m) := Finset.sum_le_sum hpt
        _ = (D - 3) * m + (m - 1) := by
            have hadd : (∑ t ∈ Finset.Ico 3 (D + 1), (if t = t₀ then m - 1 else m)) + 1 =
                ∑ _t ∈ Finset.Ico 3 (D + 1), m := by
              have : ∑ _t ∈ Finset.Ico 3 (D + 1), m =
                  ∑ t ∈ Finset.Ico 3 (D + 1), ((if t = t₀ then m - 1 else m) + (if t = t₀ then 1 else 0)) := by
                refine Finset.sum_congr rfl fun t _ => ?_
                split_ifs <;> omega
              rw [this, Finset.sum_add_distrib]
              simp [ht₀_mem]
            have htot : ∑ _t ∈ Finset.Ico 3 (D + 1), m = (D - 3) * m + m := by
              rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
              have : D + 1 - 3 = (D - 3) + 1 := by omega
              rw [this]; ring
            omega
    have hcards : S₁.card + S₂.card = nH := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hH_card]
    have hsum2 := sum_gH_le_range_foldl G S₂ nH k m (D + 1) hk hm hmult
      (fun v hv => (Finset.mem_filter.mp hv).2)
    rw [list_range_foldl_add] at hsum2
    have hsplit2 : ∑ i ∈ Finset.range S₂.card, gH nH k (D + 1 + i / m) =
        ∑ i ∈ Finset.range (nH - n₁), gH nH k (D + 1 + i / m) +
        ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (D + 1 + ((nH - n₁) + i) / m) := by
      conv_lhs => rw [show S₂.card = (nH - n₁) + (n₁ - S₁.card) by omega]
      rw [Finset.sum_range_add]
    rw [hsplit2] at hsum2
    have hrange_eq :
        ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t =
        (List.range ((D - 3) * m)).foldl (fun acc i => acc + gH nH k (3 + i / m)) 0 +
        m * gH nH k D := by
      rw [list_range_foldl_add]
      have hIco : ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t =
          ∑ t ∈ Finset.Ico 3 D, m * gH nH k t + m * gH nH k D := by
        have : Finset.Ico 3 (D + 1) = insert D (Finset.Ico 3 D) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [this, Finset.sum_insert (by simp)]
        ring
      rw [hIco]
      congr 1
      have hgen : ∀ r : ℕ, ∑ i ∈ Finset.range (r * m), gH nH k (3 + i / m) =
          ∑ t ∈ Finset.Ico 3 (3 + r), m * gH nH k t := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have h1 : (r + 1) * m = r * m + m := by ring
          rw [h1, Finset.sum_range_add, ih]
          have hlast : ∑ i ∈ Finset.range m, gH nH k (3 + (r * m + i) / m) = m * gH nH k (3 + r) := by
            have hcongr : ∀ i ∈ Finset.range m, (r * m + i) / m = r := fun i hi => by
              have hilt := Finset.mem_range.mp hi
              rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (by omega : 0 < m),
                  Nat.div_eq_of_lt hilt, Nat.zero_add]
            calc ∑ i ∈ Finset.range m, gH nH k (3 + (r * m + i) / m)
                = ∑ _i ∈ Finset.range m, gH nH k (3 + r) :=
                  Finset.sum_congr rfl fun i hi => by rw [hcongr i hi]
              _ = m * gH nH k (3 + r) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
          rw [hlast]
          have hIco_s : Finset.Ico 3 (3 + (r + 1)) = insert (3 + r) (Finset.Ico 3 (3 + r)) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco_s, Finset.sum_insert (by simp)]
          ring
      have hsp := hgen (D - 3)
      rw [show 3 + (D - 3) = D by omega] at hsp
      exact hsp.symm
    -- Bound the extra `n₁ - S₁.card` terms from `S₂` plus `S₁` sum by replacing `t₀` with `D`
    -- Since `S₁.card` misses `m * (D - 2) - S₁.card = (n₁ - S₁.card) + 1` slots in `3..D`,
    -- each missing slot contributes `gH(t) - gH(D+1+...) ≥ gH(D) - gH(D+1+...) ≥ 0`.
    have hS1_exact_gap :
        ∑ v ∈ S₁, gH nH k (G.degree v) + (n₁ - S₁.card) * gH nH k D ≤
        (List.range ((D - 3) * m)).foldl (fun acc i => acc + gH nH k (3 + i / m)) 0 +
        (m - 1) * gH nH k D := by
      -- For every t ∈ Ico 3 (D+1), define deficit d_t = m - (S₁.filter (deg=t)).card
      -- Total deficit = ∑ d_t = (n₁ + 1) - S₁.card = (n₁ - S₁.card) + 1
      -- Each unit of deficit saves gH(t) ≥ gH(D).
      have hfib : ∑ v ∈ S₁, gH nH k (G.degree v) =
          ∑ t ∈ Finset.Ico 3 (D + 1),
            (S₁.filter (fun v => G.degree v = t)).card * gH nH k t := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (s := S₁) (t := Finset.Ico 3 (D + 1)) (g := fun v => G.degree v)
          (f := fun v => gH nH k (G.degree v))]
        · refine Finset.sum_congr rfl fun t _ => ?_
          calc ∑ v ∈ S₁.filter (fun v => G.degree v = t), gH nH k (G.degree v)
              = ∑ _v ∈ S₁.filter (fun v => G.degree v = t), gH nH k t :=
                Finset.sum_congr rfl fun v hv => by rw [(Finset.mem_filter.mp hv).2]
            _ = (S₁.filter (fun v => G.degree v = t)).card * gH nH k t := by
                rw [Finset.sum_const, smul_eq_mul]
        · intro v hv
          have hvH := (Finset.mem_filter.mp hv).1
          have hvD := (Finset.mem_filter.mp hv).2
          have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
          have hge3 : 3 ≤ G.degree v := by
            by_contra h; push Not at h
            exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
          exact Finset.mem_Ico.mpr ⟨hge3, Nat.lt_succ_of_le hvD⟩
      have hdef_le :
          ∑ t ∈ Finset.Ico 3 (D + 1), (m - (S₁.filter (fun v => G.degree v = t)).card) * gH nH k D ≤
          ∑ t ∈ Finset.Ico 3 (D + 1), (m - (S₁.filter (fun v => G.degree v = t)).card) * gH nH k t := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htD : t ≤ D := by have := (Finset.mem_Ico.mp ht).2; omega
        exact Nat.mul_le_mul_left _ (gH_antitone nH k hk htD)
      have hdef_sum :
          ∑ t ∈ Finset.Ico 3 (D + 1), (m - (S₁.filter (fun v => G.degree v = t)).card) =
          (n₁ - S₁.card) + 1 := by
        have htot_m : ∑ _t ∈ Finset.Ico 3 (D + 1), m = n₁ + 1 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Ico]
          have : D + 1 - 3 = (D - 3) + 1 := by omega
          rw [this]; change ((D - 3) + 1) * m = (D - 3) * m + (m - 1) + 1
          have : ((D - 3) + 1) * m = (D - 3) * m + m := by ring
          omega
        have hS1_fib : S₁.card = ∑ t ∈ Finset.Ico 3 (D + 1),
            (S₁.filter (fun v => G.degree v = t)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := fun v => G.degree v) (t := Finset.Ico 3 (D + 1))]
          intro v hv
          have hvH := (Finset.mem_filter.mp hv).1
          have hvD := (Finset.mem_filter.mp hv).2
          have hvL : v ∉ L := (Finset.mem_sdiff.mp hvH).2
          have hge3 : 3 ≤ G.degree v := by
            by_contra h; push Not at h
            exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
          exact Finset.mem_Ico.mpr ⟨hge3, Nat.lt_succ_of_le hvD⟩
        have hadd_eq :
            (∑ t ∈ Finset.Ico 3 (D + 1), (m - (S₁.filter (fun v => G.degree v = t)).card)) +
            (∑ t ∈ Finset.Ico 3 (D + 1), (S₁.filter (fun v => G.degree v = t)).card) =
            ∑ _t ∈ Finset.Ico 3 (D + 1), m := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hle : (S₁.filter (fun v => G.degree v = t)).card ≤ m :=
            le_trans (Finset.card_le_card fun v hv =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
              (card_deg_eq_le_mult G m t hmult)
          exact Nat.sub_add_cancel hle
        omega
      have hcomb :
          (∑ t ∈ Finset.Ico 3 (D + 1),
            (S₁.filter (fun v => G.degree v = t)).card * gH nH k t) +
          (∑ t ∈ Finset.Ico 3 (D + 1),
            (m - (S₁.filter (fun v => G.degree v = t)).card) * gH nH k t) =
          ∑ t ∈ Finset.Ico 3 (D + 1), m * gH nH k t := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hle : (S₁.filter (fun v => G.degree v = t)).card ≤ m :=
          le_trans (Finset.card_le_card fun v hv =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩)
            (card_deg_eq_le_mult G m t hmult)
        rw [← Nat.add_mul, Nat.add_sub_of_le hle]
      have hdef_mul :
          ∑ t ∈ Finset.Ico 3 (D + 1), (m - (S₁.filter (fun v => G.degree v = t)).card) * gH nH k D =
          ((n₁ - S₁.card) + 1) * gH nH k D := by
        rw [← Finset.sum_mul, hdef_sum]
      have hm_split : (m - 1) * gH nH k D + gH nH k D = m * gH nH k D := by
        have : (m - 1) * gH nH k D + 1 * gH nH k D = m * gH nH k D := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hm]
        simpa using this
      rw [hfib]
      have hadd_dist : ((n₁ - S₁.card) + 1) * gH nH k D = (n₁ - S₁.card) * gH nH k D + gH nH k D := by
        ring
      omega
    have hextra_le :
        ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (D + 1 + ((nH - n₁) + i) / m) ≤
        (n₁ - S₁.card) * gH nH k D := by
      calc ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (D + 1 + ((nH - n₁) + i) / m)
          ≤ ∑ _i ∈ Finset.range (n₁ - S₁.card), gH nH k D :=
            Finset.sum_le_sum fun i _ =>
              gH_antitone nH k hk (Nat.le_trans (Nat.le_succ D) (Nat.le_add_right _ _))
        _ = (n₁ - S₁.card) * gH nH k D := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
    rw [list_range_foldl_add] at hdec hS1_exact_gap
    have hH_sum : ∑ v ∈ H, gH nH k (G.degree v) =
        ∑ v ∈ S₁, gH nH k (G.degree v) + ∑ v ∈ S₂, gH nH k (G.degree v) := by
      rw [hpart, Finset.sum_union hdisj]
    have hbound_tot : (a + k) * Nat.choose nH k + ∑ v ∈ H, gH nH k (G.degree v) <
        B * Nat.choose nH k := by
      have hsub_eq : nH - (D - 3) * m - (m - 1) = nH - n₁ := by
        change nH - (D - 3) * m - (m - 1) = nH - ((D - 3) * m + (m - 1)); omega
      rw [hsub_eq] at hdec
      rw [list_range_foldl_add] at hdec
      omega
    exact universal_hypergeom_gamma2_lt G nH k a B (by omega) hk_le ha hnH (by
      dsimp only [H, L] at hbound_tot; exact hbound_tot)

lemma sat_17_2_0_lt : 20 * Nat.choose 120 20 + ((List.range 26).foldl (fun acc i => acc + gH 120 20 (3 + i / 2)) 0 + 1 * gH 120 20 16 + (List.range 93).foldl (fun acc i => acc + gH 120 20 (17 + i / 2)) 0) < 34 * Nat.choose 120 20 := by decide
theorem q17_m2_a0_n120_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 120) (ha : lowDegCount G = 0) (hmult : maxDegMult G ≤ 2) : gamma2 G < 34 ∨ ∀ t ∈ Finset.Ico 3 17, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 2 :=
  gamma2_lt_or_prefix_sat G 120 20 2 0 16 34 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_17_2_0_lt

lemma sat_18_5_0_lt : 54 * Nat.choose 320 54 + ((List.range 70).foldl (fun acc i => acc + gH 320 54 (3 + i / 5)) 0 + 4 * gH 320 54 17 + (List.range 246).foldl (fun acc i => acc + gH 320 54 (18 + i / 5)) 0) < 90 * Nat.choose 320 54 := by decide
theorem q18_m5_a0_n320_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 320) (ha : lowDegCount G = 0) (hmult : maxDegMult G ≤ 5) : gamma2 G < 90 ∨ ∀ t ∈ Finset.Ico 3 18, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 5 :=
  gamma2_lt_or_prefix_sat G 320 54 5 0 17 90 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_18_5_0_lt

lemma sat_14_3_2_lt : 30 * Nat.choose 150 28 + ((List.range 30).foldl (fun acc i => acc + gH 150 28 (3 + i / 3)) 0 + 2 * gH 150 28 13 + (List.range 118).foldl (fun acc i => acc + gH 150 28 (14 + i / 3)) 0) < 48 * Nat.choose 150 28 := by decide
theorem q14_m3_a2_n152_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 152) (ha : lowDegCount G = 2) (hmult : maxDegMult G ≤ 3) : gamma2 G < 48 ∨ ∀ t ∈ Finset.Ico 3 14, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 3 :=
  gamma2_lt_or_prefix_sat G 150 28 3 2 13 48 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_14_3_2_lt

lemma sat_16_2_1_lt : 21 * Nat.choose 115 20 + ((List.range 22).foldl (fun acc i => acc + gH 115 20 (3 + i / 2)) 0 + 1 * gH 115 20 14 + (List.range 92).foldl (fun acc i => acc + gH 115 20 (15 + i / 2)) 0) < 34 * Nat.choose 115 20 := by decide
theorem q16_m2_a1_n116_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 116) (ha : lowDegCount G = 1) (hmult : maxDegMult G ≤ 2) : gamma2 G < 34 ∨ ∀ t ∈ Finset.Ico 3 15, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 2 :=
  gamma2_lt_or_prefix_sat G 115 20 2 1 14 34 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_16_2_1_lt

lemma sat_15_2_2_lt : 21 * Nat.choose 110 19 + ((List.range 16).foldl (fun acc i => acc + gH 110 19 (3 + i / 2)) 0 + 1 * gH 110 19 11 + (List.range 93).foldl (fun acc i => acc + gH 110 19 (12 + i / 2)) 0) < 34 * Nat.choose 110 19 := by decide
theorem q15_m2_a2_n112_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 112) (ha : lowDegCount G = 2) (hmult : maxDegMult G ≤ 2) : gamma2 G < 34 ∨ ∀ t ∈ Finset.Ico 3 12, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 2 :=
  gamma2_lt_or_prefix_sat G 110 19 2 2 11 34 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_15_2_2_lt

lemma sat_14_2_3_lt : 22 * Nat.choose 105 19 + ((List.range 14).foldl (fun acc i => acc + gH 105 19 (3 + i / 2)) 0 + 1 * gH 105 19 10 + (List.range 90).foldl (fun acc i => acc + gH 105 19 (11 + i / 2)) 0) < 34 * Nat.choose 105 19 := by decide
theorem q14_m2_a3_n108_sat_or_closed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 108) (ha : lowDegCount G = 3) (hmult : maxDegMult G ≤ 2) : gamma2 G < 34 ∨ ∀ t ∈ Finset.Ico 3 11, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 2 :=
  gamma2_lt_or_prefix_sat G 105 19 2 3 10 34 (by decide) (by decide) (by decide) (by decide) (by decide) ha hmult (by omega) sat_14_2_3_lt

end WrittenOnTheWall.QuartileTwoDomination.PrefixSat
