module
public import QuartileTwoDomination.Ceiling
public import QuartileTwoDomination.Double
public import QuartileTwoDomination.HubMisP16Closed
public import QuartileTwoDomination.HubMisMidClosed
public import QuartileTwoDomination.HubMisSlackClosed
public import QuartileTwoDomination.HubMisK6Closed
public import QuartileTwoDomination.BernUniversalClosed

@[expose] public section
open WrittenOnTheWall.QuartileTwoDomination
open Core Ceiling HubMisP16 HubMisParam HubMisMid HubMisSlack HubMisK6 BernUniversal
namespace WrittenOnTheWall.QuartileTwoDomination.Revision

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two diagonals needed when each degree occurs at most twice. -/
theorem double_band (q a : ℕ) (hq : 14 ≤ q) (hd : 17 ≤ q + a)
    (hm : maxDegMult G = 2) (ha : lowDegCount G = a) (ha4 : a ≤ 4)
    (hn : Fintype.card V ≤ 4 * (2 * (q - 2) + a)) :
    gamma2 G < 2 * (q + a) := by
  by_cases h19 : 19 ≤ q + a
  · exact hub_mis_slack_inf_closed G q 2 a hm ha hn
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, le_rfl, h19⟩))))
  by_cases ht : q + a = 17
  · rw [ht]
    have hu : a ≤ 3 := by omega
    interval_cases a
    · exact Double.bound34_0 G (by omega) hm ha
    · exact Double.bound34_1 G (by omega) hm ha
    · exact Double.bound34_2 G (by omega) hm ha
    · exact Double.bound34_3 G (by omega) hm ha
  have he : q + a = 18 := by omega
  rw [he]
  interval_cases a
  · exact hub_mis_p16_inf_closed G 18 2 0 hm ha (by omega) (Or.inl ⟨by decide, by decide⟩)
  · exact hub_mis_p16_inf_closed G 17 2 1 hm ha (by omega)
      (Or.inr (Or.inl ⟨by decide, by decide, by decide⟩))
  · exact Double.bound36_2 G (by omega) hm ha
  · exact Double.bound36_3 G (by omega) hm ha
  · exact Double.bound36_4 G (by omega) hm ha

/-- The end ranges for the ceiling convention, hence also for exact ranks. -/
def EndRange (q m a : ℕ) : Prop :=
  q ≤ 3 ∨ 18 ≤ q ∨ (16 ≤ q ∧ 1 ≤ a) ∨ (17 ≤ q ∧ m = 2) ∨
  (15 ≤ q ∧ 2 ≤ a) ∨ (14 ≤ q ∧ 3 ≤ a)

theorem end_ranges (hc : G.Connected) (hn : 2 < Fintype.card V)
    (h : EndRange (ceilDeg G) (maxDegMult G) (lowDegCount G)) :
    gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G) := by
  set q := ceilDeg G
  set m := maxDegMult G
  set a := lowDegCount G
  have hm := two_le_maxDegMult G hc hn
  change 2 ≤ m at hm
  by_cases hs : q ≤ 3
  · exact low G hc hn hs
  have hc' := count_large G hn (by omega)
  have hb : Fintype.card V ≤ 4 * (m * (q - 2) + a) := by
    change Fintype.card V ≤ 4 * a + 4 * m * (q - 2) at hc'
    linarith
  by_cases hh : 18 ≤ q
  · exact hub_mis_p16_inf_closed G q m a rfl rfl hb (Or.inl ⟨hh, hm⟩)
  by_cases he : m = 2
  · have ha4 := lowDegCount_le_two_mul_maxDegMult G hc hn
    change a ≤ 2 * m at ha4
    have hd17 : 17 ≤ q + a := by
      rcases h with h1 | h2 | ⟨h3, h3'⟩ | ⟨h4, _⟩ | ⟨h5, h5'⟩ | ⟨h6, h6'⟩ <;> omega
    have hq14 : 14 ≤ q := by
      rcases h with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
    rw [he] at hb ⊢
    exact double_band G q a hq14 hd17 he rfl (by omega) hb
  have hm3 : 3 ≤ m := by omega
  by_cases h17 : 17 ≤ q
  · have ha1 : 1 ≤ a := by
      rcases h with h1 | h2 | ⟨_, h3'⟩ | ⟨_, h4'⟩ | ⟨_, h5'⟩ | ⟨_, h6'⟩ <;> omega
    exact hub_mis_param_inf_closed G q m a rfl rfl hb
      (Or.inr (Or.inr (Or.inr ⟨h17, hm, ha1⟩)))
  by_cases h16 : q = 16
  · have ha1 : 1 ≤ a := by
      rcases h with h1 | h2 | ⟨_, h3'⟩ | ⟨h4, _⟩ | ⟨_, h5'⟩ | ⟨_, h6'⟩ <;> omega
    exact hub_mis_param_inf_closed G q m a rfl rfl hb
      (Or.inr (Or.inr (Or.inl ⟨by omega, hm3, ha1⟩)))
  by_cases h15 : q = 15
  · have ha2 : 2 ≤ a := by
      rcases h with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h5'⟩ | ⟨_, h6'⟩ <;> omega
    exact hub_mis_mid_inf_closed G q m a rfl rfl hb
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h15, hm3, ha2⟩))))))))))))))))
  have h14 : q = 14 := by
    rcases h with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨h6, _⟩ <;> omega
  have ha3 : 3 ≤ a := by
    rcases h with h1 | h2 | ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ | ⟨_, h6'⟩ <;> omega
  exact hub_mis_mid_inf_closed G q m a rfl rfl hb
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h14, hm3, by omega⟩))))))))))))))

/-- Additional sufficient thresholds. Each row is upward closed in m and a. -/
def Middle (q m a : ℕ) : Prop :=
  (q = 4 ∧ 5 ≤ m ∧ 1 ≤ a) ∨
  (q = 5 ∧ 43 ≤ m ∧ 1 ≤ a) ∨
  (q = 14 ∧ 26 ≤ m ∧ 1 ≤ a) ∨
  (q = 15 ∧ 6 ≤ m ∧ 1 ≤ a) ∨
  (q = 4 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (q = 5 ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (q = 6 ∧ 6 ≤ m ∧ 2 ≤ a) ∨
  (q = 7 ∧ 8 ≤ m ∧ 2 ≤ a) ∨
  (q = 8 ∧ 9 ≤ m ∧ 2 ≤ a) ∨
  (q = 9 ∧ 9 ≤ m ∧ 2 ≤ a) ∨
  (q = 10 ∧ 8 ≤ m ∧ 2 ≤ a) ∨
  (q = 11 ∧ 7 ≤ m ∧ 2 ≤ a) ∨
  (q = 12 ∧ 5 ≤ m ∧ 2 ≤ a) ∨
  (q = 13 ∧ 4 ≤ m ∧ 2 ≤ a) ∨
  (q = 14 ∧ 3 ≤ m ∧ 2 ≤ a) ∨
  (q = 5 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (q = 6 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 7 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 8 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 9 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 10 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 11 ∧ 4 ≤ m ∧ 3 ≤ a) ∨
  (q = 12 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (q = 13 ∧ 3 ≤ m ∧ 3 ≤ a) ∨
  (4 ≤ q ∧ 3 ≤ m ∧ 4 ≤ a)

theorem middle (hc : G.Connected) (hn : 2 < Fintype.card V)
    (h : Middle (ceilDeg G) (maxDegMult G) (lowDegCount G)) :
    gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G) := by
  set q := ceilDeg G
  set m := maxDegMult G
  set a := lowDegCount G
  by_cases hs : q ≤ 3
  · exact low G hc hn hs
  have hc' := count_large G hn (by omega)
  have hb : Fintype.card V ≤ 4 * (m * (q - 2) + a) := by
    change Fintype.card V ≤ 4 * a + 4 * m * (q - 2) at hc'
    linarith
  unfold Middle at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24
  · exact pure_bernoulli_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h0.1, h0.2.1, h0.2.2⟩))))
  · exact hub_mis_k6_inf_closed G q m a rfl rfl hb (Or.inl ⟨h1.1, h1.2.1, h1.2.2⟩)
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2⟩)))))))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.1, h3.2.2⟩)))))))))))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inl ⟨h4.1, h4.2.1, h4.2.2⟩)
  · exact hub_mis_k6_inf_closed G q m a rfl rfl hb (Or.inr (Or.inl ⟨h5.1, h5.2.1, h5.2.2⟩))
  · exact hub_mis_k6_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6.1, h6.2.1, h6.2.2⟩))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7.1, h7.2.1, h7.2.2⟩))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8.1, h8.2.1, h8.2.2⟩))))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9.1, h9.2.1, h9.2.2⟩)))))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h10.1, h10.2.1, h10.2.2⟩))))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h11.1, h11.2.1, h11.2.2⟩)))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨h12.1, h12.2.1, h12.2.2⟩)))))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h13.1, h13.2.1, h13.2.2⟩)))))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h14.1, h14.2.1, h14.2.2⟩))))))))))))))
  · exact hub_mis_k6_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inl ⟨h15.1, h15.2.1, h15.2.2⟩)))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h16.1, h16.2.1, h16.2.2⟩)))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h17.1, h17.2.1, h17.2.2⟩)))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inl ⟨h18.1, h18.2.1, h18.2.2⟩))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inl ⟨h19.1, h19.2.1, h19.2.2⟩))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h20.1, h20.2.1, h20.2.2⟩))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h21.1, h21.2.1, h21.2.2⟩))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h22.1, h22.2.1, h22.2.2⟩))))))))))
  · exact hub_mis_mid_inf_closed G q m a rfl rfl hb (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h23.1, h23.2.1, h23.2.2⟩))))))))))))
  · exact hub_mis_slack_inf_closed G q m a rfl rfl hb (Or.inr (Or.inl ⟨h24.1, h24.2.1, h24.2.2⟩))

/-- Every connected graph with at least five vertices of degree at most two satisfies the ceiling bound. -/
theorem a_ge_five_closed (hc : G.Connected) (hn : 2 < Fintype.card V)
    (ha5 : 5 ≤ lowDegCount G) :
    gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G) := by
  by_cases hs : ceilDeg G ≤ 3
  · exact low G hc hn hs
  have ha_le := lowDegCount_le_two_mul_maxDegMult G hc hn
  have hm3 : 3 ≤ maxDegMult G := by omega
  apply middle G hc hn
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, hm3, by omega⟩))))))))))))))))))))))))

theorem order_cap (hc : G.Connected) (hn : 2 < Fintype.card V) (ha : lowDegCount G = 2)
    (hf : ¬ gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G)) :
    4 ≤ ceilDeg G ∧ ceilDeg G ≤ 14 ∧ maxDegMult G ≤ 8 ∧ Fintype.card V ≤ 232 := by
  have hl : 4 ≤ ceilDeg G := by
    by_contra hlt
    exact hf (end_ranges G hc hn (Or.inl (by omega)))
  have hu : ceilDeg G ≤ 14 := by
    by_contra hgt
    exact hf (end_ranges G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  have hm_cap : ∀ (q m : ℕ), ceilDeg G = q → maxDegMult G = m →
      (q = 4 → m ≤ 2) ∧ (q = 5 → m ≤ 3) ∧ (q = 6 → m ≤ 5) ∧ (q = 7 → m ≤ 7) ∧
      (q = 8 → m ≤ 8) ∧ (q = 9 → m ≤ 8) ∧ (q = 10 → m ≤ 7) ∧ (q = 11 → m ≤ 6) ∧
      (q = 12 → m ≤ 4) ∧ (q = 13 → m ≤ 3) ∧ (q = 14 → m ≤ 2) := by
    intro q m hq hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))))
  have hmc := hm_cap (ceilDeg G) (maxDegMult G) rfl rfl
  have hb := count_large G hn (by omega)
  rw [ha] at hb
  have hbound : maxDegMult G ≤ 8 ∧ Fintype.card V ≤ 232 := by
    generalize hqg : ceilDeg G = q at hl hu hb hmc
    interval_cases q
    · have := hmc.1 rfl; omega
    · have := hmc.2.1 rfl; omega
    · have := hmc.2.2.1 rfl; omega
    · have := hmc.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.2.2.2 rfl; omega
  exact ⟨hl, hu, hbound.1, hbound.2⟩

theorem order_cap_a3 (hc : G.Connected) (hn : 2 < Fintype.card V) (ha : lowDegCount G = 3)
    (hf : ¬ gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G)) :
    4 ≤ ceilDeg G ∧ ceilDeg G ≤ 13 ∧ maxDegMult G ≤ 3 ∧ Fintype.card V ≤ 120 := by
  have hl : 4 ≤ ceilDeg G := by
    by_contra hlt
    exact hf (end_ranges G hc hn (Or.inl (by omega)))
  have hu : ceilDeg G ≤ 13 := by
    by_contra hgt
    exact hf (end_ranges G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
  have hm_cap : ∀ (q : ℕ), ceilDeg G = q →
      (q = 4 → maxDegMult G ≤ 2) ∧ (q = 5 → maxDegMult G ≤ 2) ∧
      (q = 6 → maxDegMult G ≤ 3) ∧ (q = 7 → maxDegMult G ≤ 3) ∧
      (q = 8 → maxDegMult G ≤ 3) ∧ (q = 9 → maxDegMult G ≤ 3) ∧
      (q = 10 → maxDegMult G ≤ 3) ∧ (q = 11 → maxDegMult G ≤ 3) ∧
      (q = 12 → maxDegMult G ≤ 2) ∧ (q = 13 → maxDegMult G ≤ 2) := by
    intro q hq
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩))))))))))))))))))))))))
    · intro hq'; by_contra hgt; exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hq.trans hq', by omega, by omega⟩)))))))))))))))))))))))))
  have hmc := hm_cap (ceilDeg G) rfl
  have hb := count_large G hn (by omega)
  rw [ha] at hb
  have hbound : maxDegMult G ≤ 3 ∧ Fintype.card V ≤ 120 := by
    generalize hqg : ceilDeg G = q at hl hu hb hmc
    interval_cases q
    · have := hmc.1 rfl; omega
    · have := hmc.2.1 rfl; omega
    · have := hmc.2.2.1 rfl; omega
    · have := hmc.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.2.1 rfl; omega
    · have := hmc.2.2.2.2.2.2.2.2.2 rfl; omega
  exact ⟨hl, hu, hbound.1, hbound.2⟩

theorem order_cap_a_ge4 (hc : G.Connected) (hn : 2 < Fintype.card V) (ha4 : 4 ≤ lowDegCount G)
    (hf : ¬ gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G)) :
    4 ≤ ceilDeg G ∧ ceilDeg G ≤ 13 ∧ maxDegMult G = 2 ∧ lowDegCount G = 4 ∧ Fintype.card V ≤ 104 := by
  have ha_lt5 : lowDegCount G < 5 := by
    by_contra hge
    exact hf (a_ge_five_closed G hc hn (by omega))
  have ha_eq : lowDegCount G = 4 := by omega
  have hm_ge2 := two_le_maxDegMult G hc hn
  have hl : 4 ≤ ceilDeg G := by
    by_contra hlt
    exact hf (end_ranges G hc hn (Or.inl (by omega)))
  have hu : ceilDeg G ≤ 13 := by
    by_contra hgt
    exact hf (end_ranges G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
  have hm_lt3 : maxDegMult G < 3 := by
    by_contra hge
    exact hf (middle G hc hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨hl, by omega, by omega⟩))))))))))))))))))))))))))
  have hm_eq : maxDegMult G = 2 := by omega
  have hb := count_large G hn (by omega)
  rw [ha_eq, hm_eq] at hb
  exact ⟨hl, hu, hm_eq, ha_eq, by omega⟩

theorem order_cap_a_ge2 (hc : G.Connected) (hn : 2 < Fintype.card V) (ha2 : 2 ≤ lowDegCount G)
    (hf : ¬ gamma2 G < maxDegMult G * (ceilDeg G + lowDegCount G)) :
    4 ≤ ceilDeg G ∧ ceilDeg G ≤ 14 ∧ lowDegCount G ≤ 4 ∧ maxDegMult G ≤ 8 ∧ Fintype.card V ≤ 232 := by
  by_cases h2 : lowDegCount G = 2
  · obtain ⟨h1, h2', h3, h4⟩ := order_cap G hc hn h2 hf
    exact ⟨h1, h2', by omega, h3, h4⟩
  by_cases h3 : lowDegCount G = 3
  · obtain ⟨h1, h2', h3', h4⟩ := order_cap_a3 G hc hn h3 hf
    exact ⟨h1, by omega, by omega, by omega, by omega⟩
  · obtain ⟨h1, h2', h3', h4, h5⟩ := order_cap_a_ge4 G hc hn (by omega) hf
    exact ⟨h1, by omega, by omega, by omega, by omega⟩

theorem exact_end_ranges (hc : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (h : EndRange (quartileDeg G) (maxDegMult G) (lowDegCount G)) :
    gamma2 G < maxDegMult G * (quartileDeg G + lowDegCount G) := by
  rw [← exactRank G h4] at h ⊢
  exact end_ranges G hc hn h

theorem exact_middle (hc : G.Connected) (hn : 2 < Fintype.card V)
    (h4 : 4 ∣ Fintype.card V) (h : Middle (quartileDeg G) (maxDegMult G) (lowDegCount G)) :
    gamma2 G < maxDegMult G * (quartileDeg G + lowDegCount G) := by
  rw [← exactRank G h4] at h ⊢
  exact middle G hc hn h

end WrittenOnTheWall.QuartileTwoDomination.Revision
