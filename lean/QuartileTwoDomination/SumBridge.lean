module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.SumBridge

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom

lemma gH_step_le (nH k d : ℕ) (hk : 2 ≤ k) : gH nH k (d + 1) ≤ gH nH k d := by
  unfold gH
  by_cases hM : nH - 1 ≤ d
  · have h1 : nH - 1 - d = 0 := by omega
    have h2 : nH - 1 - (d + 1) = 0 := by omega
    rw [h1, h2]
    have hc1 : Nat.choose 0 k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hc2 : Nat.choose 0 (k - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hc1, hc2]
  · have hsub : nH - 1 - d = (nH - 1 - (d + 1)) + 1 := by omega
    set M := nH - 1 - (d + 1)
    have hk_eq : k = (k - 1) + 1 := by omega
    have hk1_eq : k - 1 = (k - 2) + 1 := by omega
    have hck : Nat.choose (M + 1) k = Nat.choose M (k - 1) + Nat.choose M k := by
      conv_lhs => rw [hk_eq]
      rw [Nat.choose_succ_succ]
      congr 1; rw [show (k - 1).succ = k by omega]
    have hck1 : Nat.choose (M + 1) (k - 1) = Nat.choose M (k - 2) + Nat.choose M (k - 1) := by
      conv_lhs => rw [hk1_eq]
      rw [Nat.choose_succ_succ]
      congr 1; rw [show (k - 2).succ = k - 1 by omega]
    rw [hsub, hck, hck1]
    change Nat.choose M (k - 1) + Nat.choose M k + d * (Nat.choose M (k - 2) + Nat.choose M (k - 1)) ≥
        Nat.choose M k + (d + 1) * Nat.choose M (k - 1)
    nlinarith

lemma gH_antitone (nH k : ℕ) (hk : 2 ≤ k) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    gH nH k d₂ ≤ gH nH k d₁ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (gH_step_le nH k _ hk) ih

lemma list_range_foldl_add (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]

lemma sum_gH_le_range_foldl
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (nH k m d₀ : ℕ)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hmult : maxDegMult G ≤ m)
    (hd₀ : ∀ v ∈ S, d₀ ≤ G.degree v) :
    ∑ v ∈ S, gH nH k (G.degree v) ≤
    (List.range S.card).foldl (fun acc i => acc + gH nH k (d₀ + i / m)) 0 := by
  rw [list_range_foldl_add]
  let le_deg : V → V → Bool := fun a b => decide (G.degree a ≤ G.degree b)
  let L : List V := S.toList.mergeSort le_deg
  have hperm : L.Perm S.toList := List.mergeSort_perm S.toList le_deg
  have hlen : L.length = S.card := by rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr S.nodup_toList
  have hmem : ∀ v, v ∈ L ↔ v ∈ S := fun v => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun a b => le_deg a b = true) :=
    List.pairwise_mergeSort
      (fun a b c hab hbc => by
        simp only [le_deg, decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        simp only [le_deg]; exact Bool.or_eq_true_iff.mpr (by
          by_cases h : G.degree a ≤ G.degree b
          · exact Or.inl (decide_eq_true h)
          · exact Or.inr (decide_eq_true (by omega))))
      S.toList
  have hdeg_lb : ∀ (i : ℕ) (hi : i < L.length), d₀ + i / m ≤ G.degree L[i] := by
    intro i hi
    set d := G.degree L[i]
    have hvi : L[i] ∈ S := (hmem L[i]).mp (List.getElem_mem hi)
    have hge_d0 : d₀ ≤ d := hd₀ L[i] hvi
    let pref : Finset V := (Finset.range (i + 1)).attach.image
      (fun j => L[j.1]'(by
        have hj := Finset.mem_range.mp j.2; omega))
    have hpref_card : pref.card = i + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro j₁ j₂ heq
        ext
        have h1 : j₁.1 < L.length := by have := Finset.mem_range.mp j₁.2; omega
        have h2 : j₂.1 < L.length := by have := Finset.mem_range.mp j₂.2; omega
        exact (List.Nodup.getElem_inj_iff hnodup).mp heq
    have hpref_sub : pref ⊆ Finset.univ.filter (fun v : V => d₀ ≤ G.degree v ∧ G.degree v ≤ d) := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨⟨j, hj⟩, _, rfl⟩
      have hj_le : j ≤ i := by have := Finset.mem_range.mp hj; omega
      have hj_lt : j < L.length := by omega
      have hmem_j : L[j] ∈ S := (hmem L[j]).mp (List.getElem_mem hj_lt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₀ L[j] hmem_j, ?_⟩
      rcases Nat.eq_or_lt_of_le hj_le with rfl | hlt
      · exact le_rfl
      · have hp := List.pairwise_iff_getElem.mp hsorted j i hj_lt hi hlt
        simp only [le_deg, decide_eq_true_eq] at hp
        exact hp
    have hcard_bound :
        (Finset.univ.filter (fun v : V => d₀ ≤ G.degree v ∧ G.degree v ≤ d)).card ≤
        (d - d₀ + 1) * m := by
      have hsub_u :
          Finset.univ.filter (fun v : V => d₀ ≤ G.degree v ∧ G.degree v ≤ d) ⊆
          (Finset.Icc d₀ d).biUnion (fun t => Finset.univ.filter (fun v : V => G.degree v = t)) := by
        intro v hv
        have hv' := (Finset.mem_filter.mp hv).2
        exact Finset.mem_biUnion.mpr ⟨G.degree v, Finset.mem_Icc.mpr hv',
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      calc (Finset.univ.filter (fun v : V => d₀ ≤ G.degree v ∧ G.degree v ≤ d)).card
          ≤ ((Finset.Icc d₀ d).biUnion
              (fun t => Finset.univ.filter (fun v : V => G.degree v = t))).card :=
            Finset.card_le_card hsub_u
        _ ≤ ∑ t ∈ Finset.Icc d₀ d, (Finset.univ.filter (fun v : V => G.degree v = t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.Icc d₀ d, m := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hle_max : (Finset.univ.filter (fun v : V => G.degree v = t)).card ≤ maxDegMult G := by
              unfold maxDegMult
              by_cases hne : (Finset.univ.filter (fun v : V => G.degree v = t)).Nonempty
              · obtain ⟨w, hw⟩ := hne
                have ht : G.degree w = t := (Finset.mem_filter.mp hw).2
                rw [← ht]
                exact Finset.le_sup (f := fun v : V => (Finset.univ.filter (fun u => G.degree u = G.degree v)).card)
                  (Finset.mem_univ w)
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
            exact le_trans hle_max hmult
        _ = (d - d₀ + 1) * m := by
            rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc]
            congr 1; omega
    have hi_le : i + 1 ≤ (d - d₀ + 1) * m := by
      calc i + 1 = pref.card := hpref_card.symm
        _ ≤ (Finset.univ.filter (fun v : V => d₀ ≤ G.degree v ∧ G.degree v ≤ d)).card :=
            Finset.card_le_card hpref_sub
        _ ≤ (d - d₀ + 1) * m := hcard_bound
    have hdiv : i / m ≤ d - d₀ := by
      have h1 : i < (d - d₀ + 1) * m := by omega
      have h2 : i / m < d - d₀ + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr h1
      omega
    omega
  calc ∑ v ∈ S, gH nH k (G.degree v)
      = (S.toList.map (fun v => gH nH k (G.degree v))).sum := by
        simp [Finset.sum_map_toList]
    _ = (L.map (fun v => gH nH k (G.degree v))).sum := by
        exact (hperm.map _).sum_eq.symm
    _ = ∑ i ∈ Finset.range L.length,
          if hi : i < L.length then gH nH k (G.degree L[i]) else 0 := by
        rw [List.sum_eq_foldl]
        clear hdeg_lb hsorted hnodup hmem hperm
        induction L with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.foldl_cons, List.length_cons]
          rw [Finset.sum_range_succ']
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
          have : ∑ i ∈ Finset.range xs.length,
              (if hi : i + 1 < xs.length + 1 then gH nH k (G.degree (x :: xs)[i + 1]) else 0) =
              ∑ i ∈ Finset.range xs.length,
              (if hi : i < xs.length then gH nH k (G.degree xs[i]) else 0) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hilt := Finset.mem_range.mp hi
            simp [hilt, Nat.succ_lt_succ hilt]
          rw [this, ← ih, add_comm]
          have hfold_acc : ∀ (l : List ℕ) (a : ℕ), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
            intro l
            induction l with
            | nil => intro a; simp
            | cons y ys ihy =>
              intro a
              simp only [List.foldl_cons, Nat.zero_add]
              rw [ihy (a + y), ihy y]; ring
          rw [hfold_acc]; ring
    _ ≤ ∑ i ∈ Finset.range L.length, gH nH k (d₀ + i / m) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hilt := Finset.mem_range.mp hi
        simp only [hilt, ↓reduceDIte]
        exact gH_antitone nH k hk (hdeg_lb i hilt)
    _ = ∑ i ∈ Finset.range S.card, gH nH k (d₀ + i / m) := by rw [hlen]

/-- Splits `H = univ \ univ.filter (deg ≤ 2)` at degree threshold `q` into low-side (`3 ≤ deg < q`)
    and high-side (`q ≤ deg`). -/
theorem sum_gH_split_le_foldl
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (nH k m q n₁ n₂ : ℕ)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hmult : maxDegMult G ≤ m)
    (hS1_le : ((Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))).filter
      (fun v => G.degree v < q)).card ≤ n₁)
    (hH_card : (Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))).card = n₁ + n₂)
    (hq_ge3 : 3 ≤ q)
    (hn₁_le : n₁ ≤ m * (q - 3)) :
    ∑ v ∈ Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2)),
      gH nH k (G.degree v) ≤
    (List.range n₁).foldl (fun acc i => acc + gH nH k (3 + i / m)) 0 +
    (List.range n₂).foldl (fun acc i => acc + gH nH k (q + i / m)) 0 := by
  set H : Finset V := Finset.univ \ (Finset.univ.filter (fun v : V => G.degree v ≤ 2))
  set S₁ : Finset V := H.filter (fun v => G.degree v < q)
  set S₂ : Finset V := H.filter (fun v => q ≤ G.degree v)
  have hpart : H = S₁ ∪ S₂ := by
    ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]; constructor
    · intro hv; by_cases h : G.degree v < q <;> [exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, by omega⟩]
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    have := (Finset.mem_filter.mp hv1).2
    have := (Finset.mem_filter.mp hv2).2
    omega
  have hsum_split : ∑ v ∈ H, gH nH k (G.degree v) =
      ∑ v ∈ S₁, gH nH k (G.degree v) + ∑ v ∈ S₂, gH nH k (G.degree v) := by
    rw [hpart, Finset.sum_union hdisj]
  have hcards : S₁.card + S₂.card = n₁ + n₂ := by
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart, hH_card]
  have hS1_lb : ∀ v ∈ S₁, 3 ≤ G.degree v := fun v hv => by
    have hvH := (Finset.mem_filter.mp hv).1
    have hvL := (Finset.mem_sdiff.mp hvH).2
    by_contra hlt; push Not at hlt
    exact hvL (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by omega⟩)
  have hS2_lb : ∀ v ∈ S₂, q ≤ G.degree v := fun v hv => (Finset.mem_filter.mp hv).2
  have hb1 := sum_gH_le_range_foldl G S₁ nH k m 3 hk hm hmult hS1_lb
  have hb2 := sum_gH_le_range_foldl G S₂ nH k m q hk hm hmult hS2_lb
  rw [hsum_split]
  rw [list_range_foldl_add] at hb1 hb2 ⊢
  rw [list_range_foldl_add]
  have hS1_eq_or_lt : S₁.card ≤ n₁ := hS1_le
  have hsplit2 : ∑ i ∈ Finset.range S₂.card, gH nH k (q + i / m) =
      ∑ i ∈ Finset.range n₂, gH nH k (q + i / m) +
      ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (q + (n₂ + i) / m) := by
    have : S₂.card = n₂ + (n₁ - S₁.card) := by omega
    rw [this, Finset.sum_range_add]
  have hsplit1 : ∑ i ∈ Finset.range n₁, gH nH k (3 + i / m) =
      ∑ i ∈ Finset.range S₁.card, gH nH k (3 + i / m) +
      ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (3 + (S₁.card + i) / m) := by
    conv_lhs => rw [show n₁ = S₁.card + (n₁ - S₁.card) by omega]
    rw [Finset.sum_range_add]
  rw [hsplit2] at hb2
  rw [hsplit1]
  have hdom : ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (q + (n₂ + i) / m) ≤
      ∑ i ∈ Finset.range (n₁ - S₁.card), gH nH k (3 + (S₁.card + i) / m) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hilt := Finset.mem_range.mp hi
    refine gH_antitone nH k hk ?_
    have hlt_mul : S₁.card + i < (q - 3) * m := by
      calc S₁.card + i < n₁ := by omega
        _ ≤ m * (q - 3) := hn₁_le
        _ = (q - 3) * m := by ring
    have hdiv_lt : (S₁.card + i) / m < q - 3 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt_mul
    have hq_le : 3 + (S₁.card + i) / m ≤ q := by omega
    exact le_trans hq_le (Nat.le_add_right q _)
  omega

end WrittenOnTheWall.QuartileTwoDomination.SumBridge
