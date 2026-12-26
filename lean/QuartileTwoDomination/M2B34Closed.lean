module
public import Mathlib
public import QuartileTwoDomination.Core
public import QuartileTwoDomination.Hypergeom
public import QuartileTwoDomination.PoolExclude
public import QuartileTwoDomination.PoolDom
public import QuartileTwoDomination.PrefixSat
public import QuartileTwoDomination.SumBridge

@[expose] public section

namespace WrittenOnTheWall.QuartileTwoDomination.M2B34Closed

open Finset SimpleGraph
open WrittenOnTheWall.QuartileTwoDomination.Core
open WrittenOnTheWall.QuartileTwoDomination.Hypergeom
open WrittenOnTheWall.QuartileTwoDomination.PoolExclude
open WrittenOnTheWall.QuartileTwoDomination.PoolDom
open WrittenOnTheWall.QuartileTwoDomination.PrefixSat
open WrittenOnTheWall.QuartileTwoDomination.SumBridge

set_option maxRecDepth 4096

lemma bad0UGood_mono_su {nP k tv su₁ su₂ : ℕ} (hk : 2 ≤ k) (hle : su₁ ≤ su₂) :
    bad0UGood nP k tv su₁ ≤ bad0UGood nP k tv su₂ := by
  unfold bad0UGood
  have h := gOut_anti (q := nP - 1 - tv) hk hle
  omega

lemma bad1UGood_mono_su {nP k tv su₁ su₂ : ℕ} (hk : 3 ≤ k) (hle : su₁ ≤ su₂) :
    bad1UGood nP k tv su₁ ≤ bad1UGood nP k tv su₂ := by
  unfold bad1UGood
  refine Finset.sup_le fun c hc => ?_
  have hc_lt : c < min su₁ tv + 1 := Finset.mem_range.mp hc
  have hc_mem2 : c ∈ Finset.range (min su₂ tv + 1) := by
    rw [Finset.mem_range]; omega
  refine le_trans ?_ (Finset.le_sup hc_mem2)
  have hsub : su₁ - c ≤ su₂ - c := by omega
  have hch : Nat.choose (nP - 1 - tv - (su₂ - c)) (k - 1) ≤
      Nat.choose (nP - 1 - tv - (su₁ - c)) (k - 1) :=
    Nat.choose_le_choose (k - 1) (by omega)
  have hg : gOut (nP - 1 - tv) (k - 1) (su₂ - c) ≤
      gOut (nP - 1 - tv) (k - 1) (su₁ - c) :=
    gOut_anti (by omega) hsub
  have h1 : Nat.choose (nP - 1 - tv) (k - 1) - Nat.choose (nP - 1 - tv - (su₁ - c)) (k - 1) ≤
      Nat.choose (nP - 1 - tv) (k - 1) - Nat.choose (nP - 1 - tv - (su₂ - c)) (k - 1) := by omega
  have h2 : Nat.choose (nP - 1 - tv) (k - 1) - gOut (nP - 1 - tv) (k - 1) (su₁ - c) ≤
      Nat.choose (nP - 1 - tv) (k - 1) - gOut (nP - 1 - tv) (k - 1) (su₂ - c) := by omega
  exact Nat.add_le_add (Nat.mul_le_mul_left c h1) (Nat.mul_le_mul_left (tv - c) h2)

/-- Pure `List`-based `bad1UGood` for fast kernel `decide` reduction. -/
def bad1Term (nP k tv su c : ℕ) : ℕ :=
  c * (Nat.choose (nP - 1 - tv) (k - 1) - Nat.choose (nP - 1 - tv - (su - c)) (k - 1)) +
  (tv - c) * (Nat.choose (nP - 1 - tv) (k - 1) - gOut (nP - 1 - tv) (k - 1) (su - c))

def listMax (l : List ℕ) (f : ℕ → ℕ) : ℕ :=
  l.foldl (fun acc x => max acc (f x)) 0

lemma le_foldl_max {l : List ℕ} {f : ℕ → ℕ} {init : ℕ} :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_refl _
  | cons a t ih => exact le_trans (le_max_left _ _) ih

lemma mem_le_foldl_max {l : List ℕ} {f : ℕ → ℕ} {init x : ℕ} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact le_trans (le_max_right _ _) le_foldl_max
    · exact ih hxt

def bad1UGoodL (nP k tv su : ℕ) : ℕ :=
  listMax (List.range (min su tv + 1)) (bad1Term nP k tv su)

lemma bad1UGood_le_L (nP k tv su : ℕ) : bad1UGood nP k tv su ≤ bad1UGoodL nP k tv su := by
  unfold bad1UGood bad1UGoodL listMax
  refine Finset.sup_le fun c hc => ?_
  have hmem : c ∈ List.range (min su tv + 1) := List.mem_range.mpr (Finset.mem_range.mp hc)
  exact mem_le_foldl_max (f := bad1Term nP k tv su) hmem

def allIcc (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  (List.range' lo (hi + 1 - lo)).all p

lemma allIcc_eq_true {lo hi : ℕ} {p : ℕ → Bool} (h : allIcc lo hi p = true)
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) : p x = true := by
  have hmem : x ∈ List.range' lo (hi + 1 - lo) := by
    rw [List.mem_range']; exact ⟨x - lo, by omega, by omega⟩
  exact List.all_eq_true.mp h x hmem

lemma abel_five_buckets_le {c₃ c₄ c₅ c₆ c₇ s f₃ f₄ f₅ f₆ f₇ : ℕ}
    (hc3 : c₃ ≤ 2) (hc4 : c₄ ≤ 2) (hc5 : c₅ ≤ 2) (hc6 : c₆ ≤ 2)
    (hsum : c₃ + c₄ + c₅ + c₆ + c₇ = s)
    (hf34 : f₄ ≤ f₃) (hf45 : f₅ ≤ f₄) (hf56 : f₆ ≤ f₅) (hf67 : f₇ ≤ f₆) :
    c₃ * f₃ + c₄ * f₄ + c₅ * f₅ + c₆ * f₆ + c₇ * f₇ ≤
      s * f₇ + min s 8 * (f₆ - f₇) + min s 6 * (f₅ - f₆) +
      min s 4 * (f₄ - f₅) + min s 2 * (f₃ - f₄) := by
  have h1 : c₃ ≤ min s 2 := le_min (by omega) hc3
  have h2 : c₃ + c₄ ≤ min s 4 := le_min (by omega) (by omega)
  have h3 : c₃ + c₄ + c₅ ≤ min s 6 := le_min (by omega) (by omega)
  have h4 : c₃ + c₄ + c₅ + c₆ ≤ min s 8 := le_min (by omega) (by omega)
  have hmul1 := Nat.mul_le_mul_right (f₃ - f₄) h1
  have hmul2 := Nat.mul_le_mul_right (f₄ - f₅) h2
  have hmul3 := Nat.mul_le_mul_right (f₅ - f₆) h3
  have hmul4 := Nat.mul_le_mul_right (f₆ - f₇) h4
  have hab : c₃ * f₃ + c₄ * f₄ + c₅ * f₅ + c₆ * f₆ + c₇ * f₇ =
      s * f₇ + (c₃ + c₄ + c₅ + c₆) * (f₆ - f₇) + (c₃ + c₄ + c₅) * (f₅ - f₆) +
      (c₃ + c₄) * (f₄ - f₅) + c₃ * (f₃ - f₄) := by
    zify [hf34, hf45, hf56, hf67, ← hsum]; ring
  omega

/-- Pigeonhole lemma: in any set `S` of vertices of degree `≤ 7` with multiplicity `≤ 2`,
    there exists `u ∈ S` with `deg u ≤ 7 - (S.card - 1) / 2`. -/
lemma exists_low_deg_le7 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmult : maxDegMult G ≤ 2)
    (S : Finset V) (hS_pos : 1 ≤ S.card) (hS_le7 : ∀ u ∈ S, G.degree u ≤ 7) :
    ∃ u ∈ S, G.degree u ≤ 7 - (S.card - 1) / 2 := by
  by_contra hnone
  push Not at hnone
  set j : ℕ := (S.card - 1) / 2
  have hsub : S ⊆ (Finset.Icc (8 - j) 7).biUnion (fun d => Finset.univ.filter (fun v : V => G.degree v = d)) := by
    intro u hu
    have hgt : 7 - j < G.degree u := hnone u hu
    have hle : G.degree u ≤ 7 := hS_le7 u hu
    refine Finset.mem_biUnion.mpr ⟨G.degree u, Finset.mem_Icc.mpr ⟨by omega, hle⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hcard : S.card ≤ 2 * j := by
    calc S.card
        ≤ ((Finset.Icc (8 - j) 7).biUnion (fun d => Finset.univ.filter (fun v : V => G.degree v = d))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ d ∈ Finset.Icc (8 - j) 7, (Finset.univ.filter (fun v : V => G.degree v = d)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc (8 - j) 7, 2 :=
          Finset.sum_le_sum fun d _ => le_trans (card_filter_deg_eq_le G d) hmult
      _ = (Finset.Icc (8 - j) 7).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ j * 2 := by rw [Nat.card_Icc]; exact Nat.mul_le_mul_right 2 (by omega)
      _ = 2 * j := Nat.mul_comm j 2
  omega

/-- Two distinct low-degree witnesses in `S` when `2 ≤ S.card`. -/
lemma exists_two_low_deg_le7 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmult : maxDegMult G ≤ 2)
    (S : Finset V) (hS2 : 2 ≤ S.card) (hS_le7 : ∀ u ∈ S, G.degree u ≤ 7) :
    ∃ u₁ ∈ S, ∃ u₂ ∈ S, u₁ ≠ u₂ ∧
      G.degree u₁ ≤ 7 - (S.card - 1) / 2 ∧
      G.degree u₂ ≤ 7 - (S.card - 2) / 2 := by
  obtain ⟨u₁, hu₁, hd1⟩ := exists_low_deg_le7 G hmult S (by omega) hS_le7
  set S' := S.erase u₁
  have hS'_card : S'.card = S.card - 1 := Finset.card_erase_of_mem hu₁
  obtain ⟨u₂, hu₂', hd2⟩ := exists_low_deg_le7 G hmult S' (by omega)
    (fun u hu => hS_le7 u (Finset.mem_of_mem_erase hu))
  rw [hS'_card] at hd2
  exact ⟨u₁, hu₁, u₂, Finset.mem_of_mem_erase hu₂', (Finset.ne_of_mem_erase hu₂').symm, hd1, hd2⟩

/-- Computable verifier for `m = 2, D = 7, B = 34` with `Delta = C(nP, k) / 2000`, `S_low = C(nP, k) / 17`. -/
def deg1 (e : ℕ) : ℕ := 7 - (e - 1) / 2
def deg2 (e : ℕ) : ℕ := 7 - (e - 2) / 2

def topDiffSum (nP k s : ℕ) : ℕ :=
  let f3 := gOut nP k 3 - gH nP k 3
  let f4 := gOut nP k 4 - gH nP k 4
  let f5 := gOut nP k 5 - gH nP k 5
  let f6 := gOut nP k 6 - gH nP k 6
  let f7 := gOut nP k 7 - gH nP k 7
  s * f7 + min s 8 * (f6 - f7) + min s 6 * (f5 - f6) + min s 4 * (f4 - f5) + min s 2 * (f3 - f4)

def checkOneS (a nH k s : ℕ) : Bool :=
  let nP := nH - s
  let denom := Nat.choose nP k
  let delta := denom / 2000
  let sLow := denom / 17
  let f3 := gOut nP k 3 - gH nP k 3
  let f4 := gOut nP k 4 - gH nP k 4
  let f5 := gOut nP k 5 - gH nP k 5
  let f6 := gOut nP k 6 - gH nP k 6
  let f7 := gOut nP k 7 - gH nP k 7
  let monoOk :=
    decide (gH nP k 3 ≤ gOut nP k 3 ∧ gH nP k 4 ≤ gOut nP k 4 ∧ gH nP k 5 ≤ gOut nP k 5 ∧
            gH nP k 6 ≤ gOut nP k 6 ∧ gH nP k 7 ≤ gOut nP k 7 ∧
            f4 ≤ f3 ∧ f5 ≤ f4 ∧ f6 ≤ f5 ∧ f7 ≤ f6)
  let restOk := allIcc 8 nH fun dv =>
    let g := gH nP k dv
    let c1 := decide (Nat.choose (nP - dv) k + bad1UGoodL nP k (dv - 1) 6 ≤ g + delta)
    let c2 := allIcc 2 s fun e =>
      let su1 := deg1 e - 1
      let su2 := deg2 e - 1
      decide (min (gH nP k (dv - e))
        (bad0UGood nP k (dv - e) su1 + bad0UGood nP k (dv - e) su2 + bad1UGoodL nP k (dv - e) su1) ≤
        g + e * delta)
    let cL := allIcc 1 s fun e =>
      let su1 := deg1 e - 1
      decide (min (Nat.choose (nP - 1 - (dv - 1 - e)) k) (bad0UGood nP k (dv - 1 - e) su1) ≤
        g + e * delta)
    c1 && c2 && cL
  let lowOk := allIcc 3 7 fun dv =>
    let g := gH nP k dv
    let cS := decide (sLow ≤ g)
    let cL0 := decide (Nat.choose (nP - dv) k + sLow ≤ g)
    let cLe := allIcc 1 s fun e =>
      let su1 := deg1 e - 1
      decide (min (Nat.choose (nP - 1 - (dv - 1 - e)) k) (bad0UGood nP k (dv - 1 - e) su1) + sLow ≤ g)
    let c1 := decide (Nat.choose (nP - dv) k + bad1UGoodL nP k (dv - 1) 6 + sLow ≤ g)
    let c2 := allIcc 2 s fun e =>
      let su1 := deg1 e - 1
      let su2 := deg2 e - 1
      decide (min (gH nP k (dv - e))
        (bad0UGood nP k (dv - e) su1 + bad0UGood nP k (dv - e) su2 + bad1UGoodL nP k (dv - e) su1) + sLow ≤ g)
    cS && cL0 && cLe && c1 && c2
  let baseSum := (List.range nH).foldl (fun acc i => acc + gH nP k (3 + i / 2)) 0
  let sumOk := decide ((a + k) * denom + baseSum + topDiffSum nP k s + 7 * s * delta <
    34 * denom + (10 - s) * sLow)
  monoOk && restOk && lowOk && sumOk

def checkM2B34 (a nH k : ℕ) : Bool :=
  allIcc 1 10 (checkOneS a nH k)

/-- Master theorem: if `checkM2B34 a nH k = true` and prefix `3..7` is saturated, then `gamma2 G < 34`. -/
theorem gamma2_lt_34_of_checkM2B34
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a nH k : ℕ) (ha_le : a ≤ 3) (hk : 3 ≤ k) (hk_le : k ≤ nH - 10)
    (hcard : Fintype.card V = a + nH)
    (ha : lowDegCount G = a)
    (hmult : maxDegMult G ≤ 2)
    (hprefix : ∀ t ∈ Finset.Icc 3 7, (Finset.univ.filter (fun v : V => G.degree v = t)).card = 2)
    (hcheck : checkM2B34 a nH k = true) :
    gamma2 G < 34 := by
  set L : Finset V := Finset.univ.filter (fun v : V => G.degree v ≤ 2)
  set H : Finset V := Finset.univ \ L
  have hL_card : L.card = a := ha
  have hH_card : H.card = nH := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ L)
    rw [Finset.card_univ, hcard, hL_card] at h
    change H.card + a = a + nH at h; omega
  have hH_deg3 : ∀ v ∈ H, 3 ≤ G.degree v := by
    intro v hv
    have hvL : v ∉ L := (Finset.mem_sdiff.mp hv).2
    simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hvL; omega
  -- U₀ = {v ∈ H : deg v ≤ 7}, card = 10
  set U₀ : Finset V := H.filter (fun v => G.degree v ≤ 7)
  have hU0_eq : U₀ = (Finset.Icc 3 7).biUnion (fun t => Finset.univ.filter (fun v : V => G.degree v = t)) := by
    ext v
    simp only [U₀, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvH, hle7⟩
      exact ⟨G.degree v, ⟨hH_deg3 v hvH, hle7⟩, rfl⟩
    · rintro ⟨t, ⟨h3, h7⟩, hdeg⟩
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩, by omega⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_le]; omega
  have hU0_card : U₀.card = 10 := by
    rw [hU0_eq, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => 2) (fun t ht => hprefix t ht)]
      simp
    · intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.mpr fun v hv1 hv2 =>
        hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  -- W = {v ∈ U₀ : no L-neighbor}; |W| ≥ 10 - 2a ≥ 4 ≥ 1
  set W : Finset V := U₀.filter (fun v => (L.filter (G.Adj v)).card = 0)
  have hW_nonempty : W.Nonempty := by
    set NL_all : Finset V := L.biUnion (fun x => G.neighborFinset x)
    have hNL_card : NL_all.card ≤ 2 * a := by
      calc NL_all.card
          ≤ ∑ x ∈ L, (G.neighborFinset x).card := Finset.card_biUnion_le
        _ ≤ ∑ _x ∈ L, 2 := Finset.sum_le_sum fun x hx => by
            rw [SimpleGraph.card_neighborFinset_eq_degree]
            exact (Finset.mem_filter.mp hx).2
        _ = 2 * a := by rw [Finset.sum_const, smul_eq_mul, hL_card, Nat.mul_comm]
    have hsub : U₀ \ W ⊆ NL_all := by
      intro v hv
      have hvU0 := (Finset.mem_sdiff.mp hv).1
      have hvW := (Finset.mem_sdiff.mp hv).2
      have hpos : 0 < (L.filter (G.Adj v)).card := by
        by_contra h0; push Not at h0
        exact hvW (Finset.mem_filter.mpr ⟨hvU0, by omega⟩)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact Finset.mem_biUnion.mpr ⟨x, (Finset.mem_filter.mp hx).1,
        (SimpleGraph.mem_neighborFinset G x v).mpr (Finset.mem_filter.mp hx).2.symm⟩
    have hdiff_le : (U₀ \ W).card ≤ 2 * a := le_trans (Finset.card_le_card hsub) hNL_card
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U₀ : W ⊆ U₀)
    change (U₀ \ W).card + W.card = U₀.card at hsum
    rw [hU0_card] at hsum
    exact Finset.card_pos.mp (by omega)
  -- Pick maximum-cardinality independent subset U ⊆ W
  set Indep := W.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hIndep_ne : Indep.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨U, hU_mem, hU_max⟩ := Finset.exists_max_image Indep Finset.card hIndep_ne
  have hUW : U ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hU_mem).1
  have hU_indep : ∀ x ∈ U, ∀ y ∈ U, ¬ G.Adj x y := (Finset.mem_filter.mp hU_mem).2
  have hU_sub_U0 : U ⊆ U₀ := Subset.trans hUW (Finset.filter_subset _ _)
  have hU_sub_H : U ⊆ H := Subset.trans hU_sub_U0 (Finset.filter_subset _ _)
  set s : ℕ := U.card
  have hs_ge1 : 1 ≤ s := by
    obtain ⟨w₀, hw₀⟩ := hW_nonempty
    have hsing : ({w₀} : Finset V) ∈ Indep := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hw₀), ?_⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact G.loopless.irrefl w₀
    have hle := hU_max {w₀} hsing
    simpa [s] using hle
  have hs_le10 : s ≤ 10 := by rw [← hU0_card]; exact Finset.card_le_card hU_sub_U0
  -- Maximality: every w ∈ W \ U has a neighbor in U
  have hW_adj : ∀ w ∈ W, w ∉ U → 1 ≤ (U.filter (G.Adj w)).card := by
    intro w hwW hwU
    by_contra h0; push Not at h0
    have hno : ∀ u ∈ U, ¬ G.Adj w u := fun u hu hadj => by
      have hpos : 1 ≤ (U.filter (G.Adj w)).card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hadj⟩⟩
      omega
    have hins_mem : insert w U ∈ Indep := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hwW, hUW⟩), ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxw | hxU
      · subst hxw
        rcases Finset.mem_insert.mp hy with hyw | hyU
        · subst hyw; exact G.loopless.irrefl _
        · exact hno y hyU
      · rcases Finset.mem_insert.mp hy with hyw | hyU
        · subst hyw; exact fun h => hno x hxU h.symm
        · exact hU_indep x hxU y hyU
    have hle := hU_max (insert w U) hins_mem
    rw [Finset.card_insert_of_notMem hwU] at hle; omega
  -- Extract checkOneS a nH k s = true
  have hchkS : checkOneS a nH k s = true := allIcc_eq_true hcheck hs_ge1 hs_le10
  set nP : ℕ := nH - s with hnP_def
  set P : Finset V := H \ U
  have hP_card : P.card = nP := by
    have h := Finset.card_sdiff_add_card_eq_card hU_sub_H
    change P.card + s = H.card at h; omega
  have hU_nbrs : ∀ u ∈ U, ∀ x : V, G.Adj u x → x ∈ P := by
    intro u huU x hux
    have huW := hUW huU
    have hL0 : (L.filter (G.Adj u)).card = 0 := (Finset.mem_filter.mp huW).2
    have hxL : x ∉ L := fun hxL => by
      have hpos : 0 < (L.filter (G.Adj u)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxL, hux⟩⟩
      omega
    have hxU : x ∉ U := fun hxU => hU_indep u huU x hxU hux
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩, hxU⟩
  -- Unpack checkOneS booleans
  unfold checkOneS at hchkS
  simp only [← hnP_def, Bool.and_eq_true, decide_eq_true_eq] at hchkS
  rcases hchkS with ⟨⟨⟨⟨hg3, hg4, hg5, hg6, hg7, hf43, hf54, hf65, hf76⟩, hrest_all⟩, hlow_all⟩, hsum_ok⟩
  set denom := Nat.choose nP k with hdenom_def
  set delta := denom / 2000 with hdelta_def
  set sLow := denom / 17 with hsLow_def
  -- Define per-vertex bound fP on P
  let fP : V → ℕ := fun v =>
    if G.degree v ≤ 7 then gH nP k (G.degree v) - sLow
    else gH nP k (G.degree v) + (U.filter (G.Adj v)).card * delta
  have hU_le7 : ∀ u ∈ U, G.degree u ≤ 7 := fun u hu => (Finset.mem_filter.mp (hU_sub_U0 hu)).2
  have hzero_hi : ∀ dv e : ℕ, nH < dv → e ≤ s →
      Nat.choose (nP - 1 - (dv - 1 - e)) k = 0 ∧
      Nat.choose (nP - dv) k = 0 ∧
      gH nP k (dv - e) = 0 ∧
      bad1UGood nP k (dv - 1) 6 = 0 := by
    intro dv e hdv hes
    have hq1 : nP - 1 - (dv - 1 - e) = 0 := by omega
    have hq2 : nP - dv = 0 := by omega
    have hq3 : nP - 1 - (dv - e) = 0 := by omega
    have hq4 : nP - 1 - (dv - 1) = 0 := by omega
    refine ⟨by rw [hq1]; exact Nat.choose_eq_zero_of_lt (by omega),
            by rw [hq2]; exact Nat.choose_eq_zero_of_lt (by omega),
            by unfold gH; rw [hq3, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp,
            ?_⟩
    unfold bad1UGood
    refine Nat.le_zero.mp (Finset.sup_le fun c _ => ?_)
    rw [hq4, Nat.choose_eq_zero_of_lt (by omega)]; simp
  apply gamma2_lt_of_pool_dom G U nP k a 34 hk (by omega) ha hU_sub_H hP_card hU_nbrs fP
  · -- hfP_l2
    intro v _ _; exact Nat.zero_le _
  · -- hfP_l1_e0
    intro v hvP hL1 hU0
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvP).1
    have hdv3 : 3 ≤ G.degree v := hH_deg3 v hvH
    by_cases h7 : G.degree v ≤ 7
    · simp only [fP, h7, ↓reduceIte]
      have hl := allIcc_eq_true hlow_all hdv3 h7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      omega
    · simp only [fP, h7, ↓reduceIte, hU0, zero_mul, add_zero]
      by_cases hlt : G.degree v < nP
      · have hsub : nP - G.degree v = (nP - 1 - G.degree v) + 1 := by omega
        rw [hsub]
        have hpasc : Nat.choose ((nP - 1 - G.degree v) + 1) k =
            Nat.choose (nP - 1 - G.degree v) k + Nat.choose (nP - 1 - G.degree v) (k - 1) := by
          cases k with
          | zero => omega
          | succ k' =>
            change Nat.choose ((nP - 1 - G.degree v) + 1) (k' + 1) =
              Nat.choose (nP - 1 - G.degree v) (k' + 1) + Nat.choose (nP - 1 - G.degree v) k'
            rw [Nat.choose_succ_succ]; exact Nat.add_comm _ _
        rw [hpasc]; unfold gH
        have h1 : 1 * Nat.choose (nP - 1 - G.degree v) (k - 1) ≤
            G.degree v * Nat.choose (nP - 1 - G.degree v) (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have h0 : nP - G.degree v = 0 := by omega
        rw [h0, Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
  · -- hfP_l1_e1
    intro v hvP hL1 hU1
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvP).1
    have hdv3 : 3 ≤ G.degree v := hH_deg3 v hvH
    set NU := U.filter (G.Adj v)
    have hNU_sub : NU ⊆ U := Finset.filter_subset _ U
    have hNU_le_s : NU.card ≤ s := Finset.card_le_card hNU_sub
    obtain ⟨u₁, hu₁, hdu1⟩ := exists_low_deg_le7 G hmult NU hU1 (fun u hu => hU_le7 u (hNU_sub hu))
    refine ⟨u₁, hu₁, ?_⟩
    have hsu1 : G.degree u₁ - 1 ≤ deg1 NU.card - 1 := by unfold deg1; omega
    have hmono := bad0UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - 1 - NU.card) (by omega) hsu1
    by_cases h7 : G.degree v ≤ 7
    · simp only [fP, h7, ↓reduceIte]
      have hl := allIcc_eq_true hlow_all hdv3 h7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      have hle := allIcc_eq_true hl.1.1.2 hU1 hNU_le_s
      simp only [decide_eq_true_eq] at hle
      have hmin : min (Nat.choose (nP - 1 - (G.degree v - 1 - NU.card)) k)
            (bad0UGood nP k (G.degree v - 1 - NU.card) (G.degree u₁ - 1)) ≤
          min (Nat.choose (nP - 1 - (G.degree v - 1 - NU.card)) k)
            (bad0UGood nP k (G.degree v - 1 - NU.card) (deg1 NU.card - 1)) :=
        min_le_min (le_refl _) hmono
      omega
    · simp only [fP, h7, ↓reduceIte]
      by_cases hhi : G.degree v ≤ nH
      · have hr := allIcc_eq_true hrest_all (by omega) hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        have hle := allIcc_eq_true hr.2 hU1 hNU_le_s
        simp only [decide_eq_true_eq] at hle
        exact le_trans (min_le_min (le_refl _) hmono) hle
      · have hz := (hzero_hi (G.degree v) NU.card (by omega) hNU_le_s).1
        exact le_trans (min_le_left _ _) (by rw [hz]; exact Nat.zero_le _)
  · -- hfP_l0_e0
    intro v hvP hL0 hU0
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvP).1
    have hvU : v ∉ U := (Finset.mem_sdiff.mp hvP).2
    by_cases h7 : G.degree v ≤ 7
    · have hvW : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hvH, h7⟩, hL0⟩
      have hge1 := hW_adj v hvW hvU
      omega
    · simp only [fP, h7, ↓reduceIte, hU0, zero_mul, add_zero]; exact le_refl _
  · -- hfP_l0_e1
    intro v hvP hL0 hU1 u₁ hu₁
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvP).1
    have hdv3 : 3 ≤ G.degree v := hH_deg3 v hvH
    have hu1U : u₁ ∈ U := (Finset.mem_filter.mp hu₁).1
    have hsu1 : G.degree u₁ - 1 ≤ 6 := by have := hU_le7 u₁ hu1U; omega
    have hmono := le_trans (bad1UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - 1) hk hsu1)
      (bad1UGood_le_L nP k (G.degree v - 1) 6)
    by_cases h7 : G.degree v ≤ 7
    · simp only [fP, h7, ↓reduceIte]
      have hl := allIcc_eq_true hlow_all hdv3 h7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      omega
    · simp only [fP, h7, ↓reduceIte, hU1, one_mul]
      by_cases hhi : G.degree v ≤ nH
      · have hr := allIcc_eq_true hrest_all (by omega) hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        omega
      · have hz := hzero_hi (G.degree v) 1 (by omega) hs_ge1
        have h2 := hz.2.1
        have h4 := hz.2.2.2
        have hmono0 := bad1UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - 1) hk hsu1
        omega
  · -- hfP_l0_e2
    intro v hvP hL0 hU2
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvP).1
    have hdv3 : 3 ≤ G.degree v := hH_deg3 v hvH
    set NU := U.filter (G.Adj v)
    have hNU_sub : NU ⊆ U := Finset.filter_subset _ U
    have hNU_le_s : NU.card ≤ s := Finset.card_le_card hNU_sub
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, hdu1, hdu2⟩ :=
      exists_two_low_deg_le7 G hmult NU hU2 (fun u hu => hU_le7 u (hNU_sub hu))
    refine ⟨u₁, hu₁, u₂, hu₂, hne, ?_⟩
    have hsu1 : G.degree u₁ - 1 ≤ deg1 NU.card - 1 := by unfold deg1; omega
    have hsu2 : G.degree u₂ - 1 ≤ deg2 NU.card - 1 := by unfold deg2; omega
    have hm1 := bad0UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - NU.card) (by omega) hsu1
    have hm2 := bad0UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - NU.card) (by omega) hsu2
    have hm3 := le_trans (bad1UGood_mono_su (nP := nP) (k := k) (tv := G.degree v - NU.card) hk hsu1)
      (bad1UGood_le_L nP k (G.degree v - NU.card) (deg1 NU.card - 1))
    have hmin_le :
        min (gH nP k (G.degree v - NU.card))
          (bad0UGood nP k (G.degree v - NU.card) (G.degree u₁ - 1) +
           bad0UGood nP k (G.degree v - NU.card) (G.degree u₂ - 1) +
           bad1UGood nP k (G.degree v - NU.card) (G.degree u₁ - 1)) ≤
        min (gH nP k (G.degree v - NU.card))
          (bad0UGood nP k (G.degree v - NU.card) (deg1 NU.card - 1) +
           bad0UGood nP k (G.degree v - NU.card) (deg2 NU.card - 1) +
           bad1UGoodL nP k (G.degree v - NU.card) (deg1 NU.card - 1)) :=
      min_le_min (le_refl _) (by omega)
    by_cases h7 : G.degree v ≤ 7
    · simp only [fP, h7, ↓reduceIte]
      have hl := allIcc_eq_true hlow_all hdv3 h7
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
      have hle := allIcc_eq_true hl.2 hU2 hNU_le_s
      simp only [decide_eq_true_eq] at hle
      omega
    · simp only [fP, h7, ↓reduceIte]
      by_cases hhi : G.degree v ≤ nH
      · have hr := allIcc_eq_true hrest_all (by omega) hhi
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        have hle := allIcc_eq_true hr.1.2 hU2 hNU_le_s
        simp only [decide_eq_true_eq] at hle
        exact le_trans hmin_le hle
      · have hz := (hzero_hi (G.degree v) NU.card (by omega) hNU_le_s).2.2.1
        exact le_trans (min_le_left _ _) (by rw [hz]; exact Nat.zero_le _)
  · -- Final sum bound!
    set P_low : Finset V := P.filter (fun v => G.degree v ≤ 7)
    set P_hi : Finset V := P.filter (fun v => ¬ G.degree v ≤ 7)
    have hP_low_eq : P_low = U₀ \ U := by
      ext v; simp only [P_low, P, U₀, Finset.mem_filter, Finset.mem_sdiff]; tauto
    have hP_low_card : P_low.card = 10 - s := by
      rw [hP_low_eq]
      have h := Finset.card_sdiff_add_card_eq_card hU_sub_U0
      rw [hU0_card] at h; change (U₀ \ U).card + s = 10 at h; omega
    have hP_split : ∑ v ∈ P, fP v = ∑ v ∈ P_low, fP v + ∑ v ∈ P_hi, fP v := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hP_gH_split : ∑ v ∈ P, gH nP k (G.degree v) =
        ∑ v ∈ P_low, gH nP k (G.degree v) + ∑ v ∈ P_hi, gH nP k (G.degree v) := by
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
      congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hlow_sum : ∑ v ∈ P_low, fP v + (10 - s) * sLow = ∑ v ∈ P_low, gH nP k (G.degree v) := by
      have hpt : ∀ v ∈ P_low, fP v + sLow = gH nP k (G.degree v) := by
        intro v hv
        have hvP := (Finset.mem_filter.mp hv).1
        have h7 := (Finset.mem_filter.mp hv).2
        have h3 := hH_deg3 v (Finset.mem_sdiff.mp hvP).1
        have hl := allIcc_eq_true hlow_all h3 h7
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
        simp only [fP, h7, ↓reduceIte]
        omega
      calc ∑ v ∈ P_low, fP v + (10 - s) * sLow
          = ∑ v ∈ P_low, fP v + ∑ _v ∈ P_low, sLow := by rw [Finset.sum_const, smul_eq_mul, hP_low_card]
        _ = ∑ v ∈ P_low, (fP v + sLow) := (Finset.sum_add_distrib).symm
        _ = ∑ v ∈ P_low, gH nP k (G.degree v) := Finset.sum_congr rfl hpt
    have hE_U_le : ∑ v ∈ P_hi, (U.filter (G.Adj v)).card ≤ 7 * s := by
      calc ∑ v ∈ P_hi, (U.filter (G.Adj v)).card
          ≤ ∑ v ∈ P, (U.filter (G.Adj v)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
        _ = ∑ v ∈ P, ∑ u ∈ U, if G.Adj u v then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]; congr 1; ext u
            simp only [Finset.mem_filter]; exact ⟨fun ⟨h, a⟩ => ⟨h, a.symm⟩, fun ⟨h, a⟩ => ⟨h, a.symm⟩⟩
        _ = ∑ u ∈ U, ∑ v ∈ P, if G.Adj u v then 1 else 0 := Finset.sum_comm
        _ = ∑ u ∈ U, G.degree u := by
            refine Finset.sum_congr rfl fun u huU => ?_
            rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
            congr 1; ext v
            simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hU_nbrs u huU v h, h⟩⟩
        _ ≤ ∑ _u ∈ U, 7 := Finset.sum_le_sum fun u hu => hU_le7 u hu
        _ = 7 * s := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hhi_sum : ∑ v ∈ P_hi, fP v ≤ ∑ v ∈ P_hi, gH nP k (G.degree v) + 7 * s * delta := by
      have h1 : ∑ v ∈ P_hi, fP v =
          ∑ v ∈ P_hi, gH nP k (G.degree v) + (∑ v ∈ P_hi, (U.filter (G.Adj v)).card) * delta := by
        calc ∑ v ∈ P_hi, fP v
            = ∑ v ∈ P_hi, (gH nP k (G.degree v) + (U.filter (G.Adj v)).card * delta) :=
              Finset.sum_congr rfl fun v hv => by simp only [fP, (Finset.mem_filter.mp hv).2, ↓reduceIte]
          _ = ∑ v ∈ P_hi, gH nP k (G.degree v) + ∑ v ∈ P_hi, (U.filter (G.Adj v)).card * delta :=
              Finset.sum_add_distrib
          _ = _ := by rw [← Finset.sum_mul]
      rw [h1]; exact Nat.add_le_add_left (Nat.mul_le_mul_right delta hE_U_le) _
    have hU_split : ∑ u ∈ U, gOut nP k (G.degree u) =
        ∑ u ∈ U, gH nP k (G.degree u) + ∑ u ∈ U, (gOut nP k (G.degree u) - gH nP k (G.degree u)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have h3 := hH_deg3 u (hU_sub_H hu)
      have h7 := hU_le7 u hu
      have hle : gH nP k (G.degree u) ≤ gOut nP k (G.degree u) := by
        interval_cases (G.degree u) <;> assumption
      omega
    have hU_diff_le : ∑ u ∈ U, (gOut nP k (G.degree u) - gH nP k (G.degree u)) ≤ topDiffSum nP k s := by
      set U3 := U.filter (fun u => G.degree u = 3)
      set U4 := U.filter (fun u => G.degree u = 4)
      set U5 := U.filter (fun u => G.degree u = 5)
      set U6 := U.filter (fun u => G.degree u = 6)
      set U7 := U.filter (fun u => G.degree u = 7)
      have hU_part : U = ((((U3 ∪ U4) ∪ U5) ∪ U6) ∪ U7) := by
        ext u; simp only [U3, U4, U5, U6, U7, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu
          have h3 := hH_deg3 u (hU_sub_H hu)
          have h7 := hU_le7 u hu
          interval_cases hd : G.degree u
          · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hu, rfl⟩)))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hu, rfl⟩)))
          · exact Or.inl (Or.inl (Or.inr ⟨hu, rfl⟩))
          · exact Or.inl (Or.inr ⟨hu, rfl⟩)
          · exact Or.inr ⟨hu, rfl⟩
        · rintro ((((⟨hu, _⟩ | ⟨hu, _⟩) | ⟨hu, _⟩) | ⟨hu, _⟩) | ⟨hu, _⟩) <;> exact hu
      have hd34 : Disjoint U3 U4 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hd345 : Disjoint (U3 ∪ U4) U5 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have h2d := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
      have hd3456 : Disjoint ((U3 ∪ U4) ∪ U5) U6 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have h2d := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h12 | h
        · rcases Finset.mem_union.mp h12 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
        · have := (Finset.mem_filter.mp h).2; omega
      have hd34567 : Disjoint (((U3 ∪ U4) ∪ U5) ∪ U6) U7 := Finset.disjoint_left.mpr fun u h1 h2 => by
        have h2d := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h123 | h
        · rcases Finset.mem_union.mp h123 with h12 | h
          · rcases Finset.mem_union.mp h12 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
          · have := (Finset.mem_filter.mp h).2; omega
        · have := (Finset.mem_filter.mp h).2; omega
      have hcard_sum : U3.card + U4.card + U5.card + U6.card + U7.card = s := by
        have hc := congrArg Finset.card hU_part
        rw [Finset.card_union_of_disjoint hd34567, Finset.card_union_of_disjoint hd3456,
            Finset.card_union_of_disjoint hd345, Finset.card_union_of_disjoint hd34] at hc
        exact hc.symm
      have hcle : ∀ d : ℕ, (U.filter (fun u => G.degree u = d)).card ≤ 2 := fun d =>
        le_trans (Finset.card_le_card (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩))
          (le_trans (card_filter_deg_eq_le G d) hmult)
      have hsum_eq : ∑ u ∈ U, (gOut nP k (G.degree u) - gH nP k (G.degree u)) =
          U3.card * (gOut nP k 3 - gH nP k 3) + U4.card * (gOut nP k 4 - gH nP k 4) +
          U5.card * (gOut nP k 5 - gH nP k 5) + U6.card * (gOut nP k 6 - gH nP k 6) +
          U7.card * (gOut nP k 7 - gH nP k 7) := by
        conv_lhs => rw [hU_part]
        rw [Finset.sum_union hd34567, Finset.sum_union hd3456, Finset.sum_union hd345, Finset.sum_union hd34]
        have hconst : ∀ (t : ℕ) (S : Finset V), (∀ u ∈ S, G.degree u = t) →
            ∑ u ∈ S, (gOut nP k (G.degree u) - gH nP k (G.degree u)) = S.card * (gOut nP k t - gH nP k t) := by
          intro t S hS
          rw [Finset.sum_congr rfl (fun u hu => by rw [hS u hu]), Finset.sum_const, smul_eq_mul]
        rw [hconst 3 U3 (fun u hu => (Finset.mem_filter.mp hu).2),
            hconst 4 U4 (fun u hu => (Finset.mem_filter.mp hu).2),
            hconst 5 U5 (fun u hu => (Finset.mem_filter.mp hu).2),
            hconst 6 U6 (fun u hu => (Finset.mem_filter.mp hu).2),
            hconst 7 U7 (fun u hu => (Finset.mem_filter.mp hu).2)]
      rw [hsum_eq]
      exact abel_five_buckets_le (hcle 3) (hcle 4) (hcle 5) (hcle 6) hcard_sum hf43 hf54 hf65 hf76
    have hH_gH : ∑ u ∈ U, gH nP k (G.degree u) + ∑ v ∈ P, gH nP k (G.degree v) ≤
        (List.range nH).foldl (fun acc i => acc + gH nP k (3 + i / 2)) 0 := by
      have hunion : U ∪ P = H := Finset.union_sdiff_of_subset hU_sub_H
      rw [← Finset.sum_union (Finset.disjoint_sdiff : Disjoint U P), hunion]
      have h := sum_gH_le_range_foldl G H nP k 2 3 (by omega) (by omega) hmult hH_deg3
      rwa [hH_card] at h
    have hgoal_rw : (a + k) * nP.choose k + ∑ u ∈ U, gOut nP k (G.degree u) +
        ∑ v ∈ (Finset.univ \ Finset.univ.filter (fun v : V => G.degree v ≤ 2)) \ U, fP v =
        (a + k) * denom +
        (∑ u ∈ U, gH nP k (G.degree u) +
         ∑ u ∈ U, (gOut nP k (G.degree u) - gH nP k (G.degree u))) +
        (∑ v ∈ P_low, fP v + ∑ v ∈ P_hi, fP v) := by
      rw [← hdenom_def, hU_split]
      exact congrArg _ hP_split
    rw [hgoal_rw, ← hdenom_def]
    omega

-- ============================================================================
-- All 4 Remaining Tightest Frontier Cases (Unconditional)
-- ============================================================================

private lemma check_q17_m2_a0 : checkM2B34 0 120 19 = true := by decide
private lemma check_q16_m2_a1 : checkM2B34 1 115 19 = true := by decide
private lemma check_q15_m2_a2 : checkM2B34 2 110 18 = true := by decide
private lemma check_q14_m2_a3 : checkM2B34 3 105 18 = true := by decide

theorem q17_m2_a0_n120_unconditional
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 120) (ha : lowDegCount G = 0) (hmult : maxDegMult G ≤ 2) :
    gamma2 G < 34 := by
  rcases q17_m2_a0_n120_sat_or_closed G hcard ha hmult with hlt | hsat
  · exact hlt
  · exact gamma2_lt_34_of_checkM2B34 G 0 120 19 (by omega) (by omega) (by omega) hcard ha hmult
      (fun t ht => hsat t (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩))
      check_q17_m2_a0

theorem q16_m2_a1_n116_unconditional
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 116) (ha : lowDegCount G = 1) (hmult : maxDegMult G ≤ 2) :
    gamma2 G < 34 := by
  rcases q16_m2_a1_n116_sat_or_closed G hcard ha hmult with hlt | hsat
  · exact hlt
  · exact gamma2_lt_34_of_checkM2B34 G 1 115 19 (by omega) (by omega) (by omega) hcard ha hmult
      (fun t ht => hsat t (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩))
      check_q16_m2_a1

theorem q15_m2_a2_n112_unconditional
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 112) (ha : lowDegCount G = 2) (hmult : maxDegMult G ≤ 2) :
    gamma2 G < 34 := by
  rcases q15_m2_a2_n112_sat_or_closed G hcard ha hmult with hlt | hsat
  · exact hlt
  · exact gamma2_lt_34_of_checkM2B34 G 2 110 18 (by omega) (by omega) (by omega) hcard ha hmult
      (fun t ht => hsat t (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩))
      check_q15_m2_a2

theorem q14_m2_a3_n108_unconditional
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 108) (ha : lowDegCount G = 3) (hmult : maxDegMult G ≤ 2) :
    gamma2 G < 34 := by
  rcases q14_m2_a3_n108_sat_or_closed G hcard ha hmult with hlt | hsat
  · exact hlt
  · exact gamma2_lt_34_of_checkM2B34 G 3 105 18 (by omega) (by omega) (by omega) hcard ha hmult
      (fun t ht => hsat t (Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩))
      check_q14_m2_a3

end WrittenOnTheWall.QuartileTwoDomination.M2B34Closed
