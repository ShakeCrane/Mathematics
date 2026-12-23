module
public import QuartileTwoDomination.Profile

@[expose] public section

/-! Amplification and synchronisation of the orders of connected regular graphs. -/
open Finset SimpleGraph WrittenOnTheWall.QuartileTwoDomination.Core
open scoped Classical
namespace WrittenOnTheWall.QuartileTwoDomination.Barrier

lemma transport {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {F : SimpleGraph W} (e : G ≃g F) : gamma2 G ≤ gamma2 F := by
  obtain ⟨D,hd,hD⟩ := Switch.minimum F
  let S := D.image e.symm
  have mem (x : V) : x ∈ S ↔ e x ∈ D := by
    simp only [S,mem_image]
    constructor
    · rintro ⟨w,hw,rfl⟩
      simpa
    · exact fun h => ⟨_,h,e.symm_apply_apply x⟩
  have hs : IsTwoDom G S := by
    intro x hx
    obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp (hD (e x) (mt (mem x).mpr hx))
    have pull (y) (hy : y ∈ D.filter (F.Adj (e x))) : e.symm y ∈ S.filter (G.Adj x) := by
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ hy,e.map_adj_iff.mp (by simpa)⟩
    exact one_lt_card.mpr ⟨_,pull _ hu,_,pull _ hv,fun h => hne (e.symm.injective h)⟩
  exact (gamma2_le_card _ hs).trans (card_image_le.trans hd.le)

theorem amplify {d n m r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r) (hm : m = r*n)
    (H : SimpleGraph (Fin n)) (hc : H.Connected) (hg : H.IsRegularOfDegree d) :
    ∃ F : SimpleGraph (Fin m), F.Connected ∧ F.IsRegularOfDegree d ∧
      r * gamma2 H ≤ gamma2 F + r := by
  obtain ⟨G,c,g,h⟩ := Switch.cyclic_switch (fun _ : Fin r => H) hr (fun _ => hc)
    (fun _ v => hd.trans (hg v).ge)
  have hn : Fintype.card (Fin r × Fin n) = m := by simp [hm]
  let e := G.overFinIso hn
  refine ⟨_, e.connected_iff.mp c, ?_, ?_⟩
  · intro y
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective y
    exact (e.degree_eq _).trans ((g i x).trans (hg x))
  · have h' : r * gamma2 H ≤ gamma2 G + r := by simpa using h
    exact h'.trans (Nat.add_le_add_right (transport e) _)

/-- Ratios at feasible orders at least N. Empty orders play no role. -/
def ratios (d N : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, N ≤ n ∧ 0 < n ∧ ∃ H : SimpleGraph (Fin n),
    H.Connected ∧ H.IsRegularOfDegree d ∧ x = (gamma2 H : ℝ) / n}

noncomputable def cStar (d : ℕ) : ℝ :=
  ⨅ N : ℕ, sSup (ratios d N)

lemma feasible {d : ℕ} (hd : 2 ≤ d) (N : ℕ) : (ratios d N).Nonempty := by
  let H := completeGraph (Fin (d+1))
  have hc : H.Connected := connected_top
  have hg : H.IsRegularOfDegree d := fun x => by simp [H]
  obtain ⟨F,c,g,_⟩ := amplify (m := (N+2)*(d+1)) (r := N+2) hd (by omega) rfl H hc (by convert! hg using 1)
  exact ⟨_,_,by nlinarith,by positivity,F,c,g,rfl⟩

lemma upper (d N : ℕ) : BddAbove (ratios d N) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n,_,hn,H,_,_,rfl⟩
  have h : gamma2 H ≤ n := by
    simpa using gamma2_le_card H (D := univ) (by intro v hv; simp at hv)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by simpa using (Nat.cast_le.mpr h : (gamma2 H : ℝ) ≤ n))

lemma approx {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hp : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ H : SimpleGraph (Fin n), H.Connected ∧ H.IsRegularOfDegree d ∧
      (cStar d - ε) * n < (gamma2 H : ℝ) - 1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε)
  have hb : BddBelow (Set.range fun N => sSup (ratios d N)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    obtain ⟨x,hx⟩ := feasible hd k
    apply le_trans _ (le_csSup (upper d k) hx)
    obtain ⟨n,_,_,H,_,_,rfl⟩ := hx
    positivity
  have hu : cStar d ≤ sSup (ratios d N) := ciInf_le hb N
  obtain ⟨x,⟨n,hn,hn',H,c,g,rfl⟩,hx⟩ :=
    exists_lt_of_lt_csSup (feasible hd N) (show cStar d - ε/2 < sSup (ratios d N) by linarith)
  refine ⟨n,hn',H,c,g,?_⟩
  have h1 := (lt_div_iff₀ (show (0 : ℝ) < n by positivity)).mp hx
  have h2 : 2 / ε < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  linarith [(div_lt_iff₀ hp).mp h2]

/-- The loss term yields a finite lower certificate for the tail extremum. -/
lemma discounted_le {d n : ℕ} (hd : 2 ≤ d) (hn : 0 < n) (H : SimpleGraph (Fin n))
    (hc : H.Connected) (hg : H.IsRegularOfDegree d) :
    ((gamma2 H : ℝ) - 1) / n ≤ cStar d := by
  apply le_ciInf
  intro N
  let r := N+2
  have hr : 2 ≤ r := by unfold r; omega
  obtain ⟨F,c,g,h⟩ := amplify (m := r*n) hd hr rfl H hc hg
  have hf : (gamma2 F : ℝ) / ((r*n : ℕ) : ℝ) ∈ ratios d N := by
    refine ⟨r*n,?_,Nat.mul_pos (by omega) hn,F,c,g,rfl⟩
    unfold r
    nlinarith
  apply le_trans _ (le_csSup (upper d N) hf)
  have h' : (r : ℝ) * gamma2 H ≤ gamma2 F + (r : ℝ) := by exact_mod_cast h
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α := ℝ) n)]

theorem finite_formula {d : ℕ} (hd : 2 ≤ d) :
    cStar d = sSup {x : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ H : SimpleGraph (Fin n),
      H.Connected ∧ H.IsRegularOfDegree d ∧ x = ((gamma2 H : ℝ) - 1) / n} := by
  let A := {x : ℝ | ∃ n : ℕ, 0 < n ∧ ∃ H : SimpleGraph (Fin n),
      H.Connected ∧ H.IsRegularOfDegree d ∧ x = ((gamma2 H : ℝ) - 1) / n}
  have major : ∀ x ∈ A, x ≤ cStar d := by
    rintro _ ⟨n,hn,H,c,g,rfl⟩
    exact discounted_le hd hn H c g
  have minor (ε : ℝ) (he : 0 < ε) : ∃ x ∈ A, cStar d - ε < x := by
    obtain ⟨n,hn,H,c,g,h⟩ := approx hd he
    exact ⟨_,⟨n,hn,H,c,g,rfl⟩,(lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mpr h⟩
  obtain ⟨x,hx,_⟩ := minor 1 one_pos
  refine le_antisymm ?_ (csSup_le (show A.Nonempty from ⟨x,hx⟩) major)
  change cStar d ≤ sSup A
  by_contra! h
  obtain ⟨y,hy,hy'⟩ := minor _ (sub_pos.mpr h)
  linarith [le_csSup (show BddAbove A from ⟨_,major⟩) hy]

/-- Replicate a finite certificate at any sufficiently large multiple. -/
lemma replicate_bound {d n m : ℕ} (hd : 2 ≤ d) (_hn : 0 < n) (hm : 2*n ∣ m)
    (hpos : 0 < m) (H : SimpleGraph (Fin n)) (hc : H.Connected)
    (hg : H.IsRegularOfDegree d) (x : ℝ) (hx : x * n < (gamma2 H : ℝ) - 1) :
    ∃ F : SimpleGraph (Fin m), F.Connected ∧ F.IsRegularOfDegree d ∧
      x * m < (gamma2 F : ℝ) := by
  obtain ⟨j,hj⟩ := hm
  have hjp : 0 < j := Nat.pos_of_ne_zero (by intro e; simp [e] at hj; omega)
  have he : m = (2*j)*n := by rw [hj]; ring
  obtain ⟨F,c,g,h⟩ := amplify hd (show 2 ≤ 2*j by omega) he H hc hg
  refine ⟨F,c,g,?_⟩
  have h' : ((2*j : ℕ) : ℝ) * gamma2 H ≤ gamma2 F + ((2*j : ℕ) : ℝ) := by exact_mod_cast h
  have hw : (m : ℝ) = ((2*j : ℕ) : ℝ) * n := by exact_mod_cast he
  rw [hw]
  linarith [mul_lt_mul_of_pos_left hx (show (0 : ℝ) < ((2*j : ℕ) : ℝ) by positivity)]

/-- A common block order can be chosen arbitrarily far out, simultaneously for
all the degrees. The last switch costs one additional vertex per degree. -/
theorem transfer {t : ℕ} (ht : 2 ≤ t) (N : ℕ) {ε : ℝ} (hp : 0 < ε) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧ ∃ G : SimpleGraph (Vertices t m), G.Connected ∧
      2 < Fintype.card (Vertices t m) ∧ 4 ∣ Fintype.card (Vertices t m) ∧
      lowDegCount G = 0 ∧ maxDegMult G = m ∧ quartileDeg G = t+2 ∧
      Fintype.card (Vertices t m) = 4*t*m ∧
      (∀ (i : Blocks t) (x : Fin m), G.degree (i,x) = i.val + 3) ∧
      ((∑ i : Blocks t, cStar (i.val+3)) - (↑(4*t : ℕ)+1) * ε) * m < (gamma2 G : ℝ) := by
  choose n hn H hc hg hx using fun i : Blocks t => approx (d := i.val+3) (by omega) hp
  obtain ⟨K,hK⟩ := exists_nat_gt (((4*t : ℕ) : ℝ) / ε)
  let P := ∏ i, 2 * n i
  have hP : 0 < P := prod_pos fun i _ => Nat.mul_pos (by omega) (hn i)
  let m := (N+K+1)*P
  have hmk : N+K+1 ≤ m := Nat.le_mul_of_pos_right _ hP
  have hmp : 0 < m := by omega
  have dv (i) : 2*n i ∣ m :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => 2*n j) (mem_univ i)) _
  choose F c g h using fun i => replicate_bound (d := i.val+3) (by omega)
    (hn i) (dv i) hmp (H i) (hc i) (hg i) _ (hx i)
  obtain ⟨G,hG,hord,four,a,b,q,size,deg,hl⟩ := regular_ring ht hmp F c g
  refine ⟨m,by omega,hmp,G,hG,hord,four,a,b,q,size,deg,?_⟩
  have hs := sum_le_sum (s := univ) fun i _ => (h i).le
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hl' : (∑ i, (gamma2 (F i) : ℝ)) ≤ (gamma2 G : ℝ) + ((4*t : ℕ) : ℝ) := by
    exact_mod_cast hl
  have hm' : ((4*t : ℕ) : ℝ) / ε < m := hK.trans_le (Nat.cast_le.mpr (by omega))
  linarith [(div_lt_iff₀ hp).mp hm']

/-- The hypothesis is precisely the quartile inequality on admissible graphs.
It is a parameter of the implication, never assumed by the construction. -/
def QuartileInequality : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 2 < Fintype.card V → 4 ∣ Fintype.card V →
    gamma2 G + 1 ≤ maxDegMult G * (quartileDeg G + lowDegCount G)

theorem obstruction (h : QuartileInequality) {t : ℕ} (ht : 2 ≤ t) :
    (∑ i : Blocks t, cStar (i.val+3)) ≤ (t : ℝ) + 2 := by
  by_contra! hgt
  let S := ∑ i : Blocks t, cStar (i.val+3)
  let B : ℝ := ((4*t : ℕ) : ℝ)+1
  have hb : 0 < B := by unfold B; positivity
  let ε : ℝ := (S - (t+2)) / B
  have he : 0 < ε := div_pos (sub_pos.mpr hgt) hb
  obtain ⟨m,_,hm,G,c,n,four,a,b,q,_,_,hg⟩ := transfer ht 1 he
  have heq : S - B * ε = (t : ℝ)+2 := by
    unfold ε
    rw [mul_div_cancel₀ _ hb.ne']
    ring
  change (S - B * ε) * m < (gamma2 G : ℝ) at hg
  rw [heq,mul_comm] at hg
  have hf := h _ G c n four
  rw [b,q,a,add_zero] at hf
  have hw : (gamma2 G : ℝ) + 1 ≤ m * ((t : ℝ)+2) := by exact_mod_cast hf
  linarith

end WrittenOnTheWall.QuartileTwoDomination.Barrier
