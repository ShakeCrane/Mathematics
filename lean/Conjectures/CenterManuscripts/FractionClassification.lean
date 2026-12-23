import Mathlib

namespace Israel

section Base
def len (x : ℕ) := (Nat.digits 10 x).length

def F (x : ℕ) : ℕ → ℤ := fun i => if i = 0 then 0 else ((Nat.digits 10 x).count i : ℤ)

def Solution (n m : ℕ) : Prop := 0 < m ∧ ¬10 ∣ m ∧ ∃ X k : ℕ, 10^k ≤ X ∧ ¬10 ∣ X ∧ n*X = m*10^k ∧ (Nat.digits 10 X).Perm (Nat.digits 10 m ++ Nat.digits 10 n)

def Good (n : ℕ) : Prop := n % 3 ≠ 1 ∧ ∃ p:ℕ, (p=2 ∨ p=5) ∧ p^(2*len n-1) ∣ n

private theorem F_zero : F 0 = 0 := by
  funext i
  simp [F]

private theorem nonzero_length (l : List ℕ) :
    (l.filter (fun a => a != 0)).length + l.count 0 = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = 0
    · subst a; simp [List.count_cons]; omega
    · simp [List.count_cons, h, Ne.symm h]; omega

private theorem perm_of_F (X m n : ℕ) (hl : len X = len m + len n) (hf : F X = F m + F n) :
    (Nat.digits 10 X).Perm (Nat.digits 10 m ++ Nat.digits 10 n) := by
  let l := Nat.digits 10 X
  let r := Nat.digits 10 m ++ Nat.digits 10 n
  have h : ∀ i, i ≠ 0 → l.count i = r.count i := by
    intro i hi
    have ht := congrFun hf i
    simp [F, hi] at ht
    simp [l,r]
    omega
  have hp : (l.filter (fun a => a != 0)).Perm (r.filter (fun a => a != 0)) := by
    apply List.perm_iff_count.mpr
    intro i
    by_cases hi : i = 0
    · subst i; rw [List.count_eq_zero_of_not_mem (by simp : 0 ∉ l.filter (fun a => a != 0)), List.count_eq_zero_of_not_mem (by simp : 0 ∉ r.filter (fun a => a != 0))]
    · simp [List.count_filter, hi, h i hi]
  change l.Perm r
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i = 0
  · subst i
    have he : l.length = r.length := by simpa [l,r,len] using hl
    have := hp.length_eq
    have := nonzero_length l
    have := nonzero_length r
    omega
  · exact h i hi

private theorem F_cons (a y : ℕ) (ha : a < 10) :
    F (a + 10*y) = F y + fun i => if i = 0 then 0 else if a = i then 1 else 0 := by
  by_cases h : a ≠ 0 ∨ y ≠ 0
  · funext i
    simp only [F, Nat.digits_add 10 (by decide) a y ha h, Pi.add_apply, List.count_cons]
    by_cases hi : i = 0
    · simp [hi]
    · by_cases hai : a = i
      · simp [hi, hai]
      · simp [hi, hai]
  · push Not at h
    rcases h with ⟨rfl,rfl⟩
    funext i
    by_cases hi : i = 0 <;> simp [hi, F_zero, eq_comm]

private theorem F_append (x y k : ℕ) (hy : y < 10^k) : F (x*10^k+y) = F x+F y := by
  induction k generalizing y with
  | zero => simp at hy; simp [hy, F_zero]
  | succ k ih =>
    rw [pow_succ] at hy
    have h := ih (y/10) ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hy)
    have hm : y % 10 < 10 := Nat.mod_lt _ (by decide)
    have ht := F_cons (y % 10) (y/10) hm
    rw [Nat.mod_add_div] at ht
    rw [show x * 10^(k+1) + y = y % 10 + 10 * (x * 10^k + y/10) by rw [pow_succ, ← mul_assoc]; omega,
      F_cons _ _ hm, h, add_assoc]
    rw [← ht]

private theorem len_append (x y k : ℕ) (hx : 0 < x) (hy : y < 10^k) :
    len (x*10^k+y) = len x+k := by
  induction k generalizing y with
  | zero => simp at hy; simp [hy]
  | succ k ih =>
    rw [pow_succ] at hy
    have h := ih (y/10) ((Nat.div_lt_iff_lt_mul (by decide : 0<10)).mpr hy)
    rw [show x * 10^(k+1) + y = y % 10 + 10 * (x * 10^k + y/10) by rw [pow_succ, ← mul_assoc]; omega]
    unfold len at *
    rw [Nat.digits_add 10 (by decide) _ _ (Nat.mod_lt _ (by decide)) (Or.inr (by positivity)), List.length_cons, h, add_assoc]
end Base

section Arith
private theorem good_pow (j : ℕ) : Good (2^(2*j+1)) := by
  refine ⟨?_, 2, Or.inl rfl, ?_⟩
  · have h : (2:ℕ)^2 ≡ 1 [MOD 3] := by decide
    have he := (h.pow j).mul_right 2
    rw [← pow_mul, ← pow_succ, one_pow, one_mul] at he
    change 2^(2*j+1) % 3 = 2 % 3 at he
    omega
  · have h : len (2^(2*j+1)) ≤ j+1 := by
      apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr
      rw [pow_succ 2 (2*j), pow_mul, pow_succ 10 j]
      have h1 : ((2:ℕ)^2)^j ≤ 10^j := Nat.pow_le_pow_left (by decide) _
      have h2 : 0 < (10:ℕ)^j := by positivity
      omega
    exact pow_dvd_pow _ (by omega)

private theorem five_lower (k : ℕ) : 10^(k+2) ≤ (5:ℕ)^(2*k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*k.succ+3 = 2*k+3+2 by omega, pow_add 5 (2*k+3) 2,
      show k.succ+2 = k+2+1 by omega, pow_succ 10 (k+2)]

    omega

private theorem good_cases (n : ℕ) (hn : 0<n) (ht : ¬10 ∣ n) (hg : Good n) :
    1<n ∧ ((2 ∣ n ∧ ¬5 ∣ n) ∨ n=5) := by
  obtain ⟨hm,p,hp,hdiv⟩ := hg
  have hb : n < 10^len n := Nat.lt_base_pow_length_digits (by decide)
  have hd : 0 < len n := by
    by_contra! h
    rw [show len n = 0 by omega, pow_zero] at hb
    omega
  have hpd : p ∣ n := dvd_trans (dvd_pow_self p (by omega : 2*len n-1 ≠ 0)) hdiv
  refine ⟨by omega, ?_⟩
  rcases hp with rfl | rfl
  · left
    exact ⟨hpd, by omega⟩
  · right
    by_cases h : len n ≤ 1
    · rw [show len n = 1 by omega, pow_one] at hb
      omega
    have h1 := five_lower (len n-2)
    rw [show len n-2+2 = len n by omega,
      show 2*(len n-2)+3 = 2*len n-1 by omega] at h1
    exact False.elim ((not_le.mpr hb) (h1.trans (Nat.le_of_dvd hn hdiv)))
end Arith

section Balance
-- Both sums use a single reindexing by quotient and remainder.
private theorem balance_aux {G : Type} [AddCommGroup G] (n : ℕ)
    (F : ℕ → ℕ → G) :
    (∑ e : Fin (10*n), F (e.val % 10) (e.val / 10)) =
    (∑ e : Fin (10*n), F (e.val / n) (e.val % n)) := by
  let perm : Fin (10*n) → Fin (10*n) := fun e =>
    ⟨e.val / 10 + n * (e.val % 10), by
      have he := e.isLt
      have h : e.val / 10 < n := by omega
      calc
        _ < n + n * (e.val % 10) := Nat.add_lt_add_right h _
        _ = n * (e.val % 10 + 1) := by ring
        _ ≤ n * 10 := Nat.mul_le_mul_left n (by omega)
        _ = _ := Nat.mul_comm _ _⟩
  have hp (e : Fin (10*n)) : (perm e).val / n = e.val % 10 ∧
      (perm e).val % n = e.val / 10 := by
    have he := e.isLt
    have h : e.val / 10 < n := by omega
    change (e.val / 10 + n * (e.val % 10)) / n = _ ∧
      (e.val / 10 + n * (e.val % 10)) % n = _
    rw [Nat.add_mul_div_left _ _ (by omega : 0 < n), Nat.div_eq_of_lt h,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, zero_add]
    exact ⟨rfl,rfl⟩
  have inj : Function.Injective perm := by
    intro a b hab
    have ha := hp a
    have hb := hp b
    rw [hab] at ha
    apply Fin.ext
    omega
  let p := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj)
  apply Fintype.sum_equiv p
  intro e
  change _ = F ((perm e).val / n) ((perm e).val % n)
  rw [(hp e).1, (hp e).2]

private theorem labels_sum {G : Type} [AddCommGroup G] (n : ℕ) (F : ℕ → G) :
    (∑ e : Fin (10*n), (F (e.val % 10) - F (e.val / n))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact balance_aux n (fun x _ => F x)

private theorem flow_sum {G : Type} [AddCommGroup G] (n : ℕ) (F : ℕ → G) :
    (∑ e : Fin (10*n), (F (e.val / 10) - F (e.val % n))) = 0 := by
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact balance_aux n (fun _ y => F y)
end Balance

section Bridge
variable {G : Type} [AddCommGroup G]
def reach407 (n : ℕ) (F : ℕ → G) (r s : Fin n) (g : G) : Prop :=
  ∀ b : ℕ, ∃ c : ℕ, F (n*c+s.val) - F c = F (n*b+r.val) - F b + g

def src407 (n : ℕ) (e : Fin (10*n)) : Fin n := ⟨e.val / 10, by omega⟩
def dst407 (n : ℕ) (hn : 1 < n) (e : Fin (10*n)) : Fin n :=
  ⟨e.val % n, Nat.mod_lt _ (by omega)⟩

private theorem conn407 (n : ℕ) (hn : 1 < n)
    (U : Set (Fin n)) (hU : (⟨0, by omega⟩ : Fin n) ∈ U)
    (h : ∀ e, src407 n e ∈ U → dst407 n hn e ∈ U) (v : Fin n) : v ∈ U := by
  suffices ∀ i : ℕ, ∀ hi : i < n, (⟨i, hi⟩ : Fin n) ∈ U from this v.val v.isLt
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases hz : i = 0
    · subst i; exact hU
    let e : Fin (10*n) := ⟨i, by omega⟩
    have he : dst407 n hn e = ⟨i, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
    rw [← he]
    exact h e (ih (i/10) (by omega) (by omega))

private theorem forward407 (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (e : Fin (10*n)) :
    reach407 n F (src407 n e) (dst407 n hn e) (F (e.val % 10)-F (e.val/n)) := by
  intro b
  refine ⟨10*b+e.val/n, ?_⟩
  change F (n*(10*b+e.val/n)+e.val % n) - _ = F (n*b+e.val/10) - _ + _
  have hh : n*(10*b+e.val/n)+e.val % n = 10*(n*b+e.val/10)+e.val % 10 := by
    rw [mul_add, add_assoc, Nat.div_add_mod, mul_add, add_assoc, Nat.div_add_mod]
    <;> ring
  have he := e.isLt
  rw [hh,hd _ _ (by omega),hd b _ ((Nat.div_lt_iff_lt_mul (by omega : 0<n)).mpr he)]
  abel

private theorem reverse407 (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (inv : ∀ e : Fin (10*n), reach407 n F (dst407 n hn e) (src407 n e)
       (-(F (e.val % 10)-F (e.val/n)))) (x : ℕ) (b r : ℕ) (hr : r<n) (hx : x=n*b+r) :
    reach407 n F ⟨r,hr⟩ ⟨0,by omega⟩ (-(F x-F b)) := by
  induction x using Nat.strong_induction_on generalizing b r with
  | ind x ih =>
    by_cases hz : x=0
    · subst x
      have hb := Nat.mul_le_mul_right b (show 1≤n by omega)
      have hb0 : b=0 := by omega
      have hr0 : r=0 := by omega
      subst b; subst r
      intro c; exact ⟨c,by simp⟩
    let q := b/10
    let a := b % 10
    let u := x/10
    let d := x % 10
    have eqb : b=10*q+a := by unfold q a; omega
    have eqx : x=10*u+d := by unfold u d; omega
    have eq : 10*u+d=10*(n*q)+(n*a+r) := by
      rw [← eqx,hx,eqb]; ring
    have ha : a<10 := by unfold a; omega
    have hd' : d<10 := by unfold d; omega
    have small := Nat.mul_le_mul_left n (show a≤9 by omega)
    have sm : n*a+r<10*n := by omega
    let e : Fin (10*n) := ⟨n*a+r,sm⟩
    have hrem : e.val % n=r := by
      change (n*a+r) % n=r
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hquo : e.val/n=a := by
      change (n*a+r)/n=a
      rw [Nat.mul_add_div (by omega : 0<n), Nat.div_eq_of_lt hr, add_zero]
    have he : e.val % 10=d := by dsimp [e]; omega
    have hu : u = n*q+(src407 n e).val := by dsimp [src407,e]; omega
    have hinv := inv e
    have heq : dst407 n hn e = ⟨r,hr⟩ := Fin.ext hrem
    rw [heq,he,hquo] at hinv
    have recu := ih u (by omega) q _ (src407 n e).isLt hu
    intro c
    obtain ⟨z,hz'⟩ := hinv c
    obtain ⟨w,hw⟩ := recu z
    refine ⟨w,?_⟩
    have fx : F x = F u + F d := (congrArg F eqx).trans (hd u d hd')
    have fb : F b = F q + F a := (congrArg F eqb).trans (hd q a ha)
    rw [hw,hz',fx,fb]
    abel
end Bridge

section Defects
private theorem shiftBound (x : ℕ) : x < 10^x := by
  induction x with
  | zero => norm_num
  | succ x ih => rw [pow_succ]; omega

private theorem F_step (x a : ℕ) (ha : a < 10) : F (10*x+a)=F x+F a := by
  rw [mul_comm 10]
  exact F_append x a 1 (by simpa using ha)

def defects (n : ℕ)
    (inv : ∀ y, ∃ z, F (n*z) - F z = -(F (n*y) - F y)) : AddSubgroup (ℕ → ℤ) :=
  ⟨⟨⟨{v | ∃ z, F (n*z) - F z = v}, by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    let k := n*y+y
    have h := shiftBound k
    refine ⟨x * 10^k + y, ?_⟩
    rw [mul_add n, ← mul_assoc, F_append _ _ k (by omega), F_append x y k (by omega)]
    abel⟩, ⟨0, by simp⟩⟩, by
    rintro _ ⟨x,rfl⟩
    exact inv x⟩

private theorem quotient_step (n : ℕ) (hn : 1 < n)
    (inv : ∀ y, ∃ z, F (n*z) - F z = -(F (n*y) - F y))
    (y j : ℕ) (hj : j < n) :
    (QuotientAddGroup.mk' (defects n inv)) (F (n*y+j)) =
    (QuotientAddGroup.mk' (defects n inv)) (F y) +
    (QuotientAddGroup.mk' (defects n inv)) (F j) := by
  let π := QuotientAddGroup.mk' (defects n inv)
  have vanish (x : ℕ) : π (F (n*x)) = π (F x) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  let r := n - j * 10^n % n
  let u := j * 10^n / n + 1
  have hu : n*u = j * 10^n + r := by
    have h := Nat.mod_add_div (j * 10^n) n
    have hm := Nat.mod_lt (j * 10^n) (by omega : 0<n)
    unfold u r
    rw [mul_add, mul_one]
    omega
  have hr : r < 10^n := lt_of_le_of_lt (Nat.sub_le _ _) (shiftBound n)
  have hl : u < 10^n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=n)
    have ht := Nat.mul_le_mul_right (10^n) (show j+1 ≤ n from hj)
    rw [Nat.succ_mul] at ht
    omega
  have eq := vanish (y * 10^n + u)
  rw [show n * (y * 10^n + u) = (n*y+j)*10^n+r by rw [mul_add,hu];ring,
    F_append _ r n hr,F_append y u n hl,map_add,map_add] at eq
  have eq' := vanish u
  rw [hu,F_append j r n hr,map_add] at eq'
  rw [← eq',← add_assoc] at eq
  exact add_right_cancel eq
end Defects

section Diff
variable {G : Type*} [AddCommGroup G] (f : ℕ → G)
private def Block (b : ℕ) : Prop :=
  ∀ y j : ℕ, j < b → f (b*y+j) = f y + f j

private theorem square_block {b : ℕ} (h : Block f b) : Block f (b^2) := by
  intro y j hj
  have hp : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at hj)
  have hl : j/b < b := (Nat.div_lt_iff_lt_mul hp).mpr (by simpa [pow_two] using hj)
  have hm := Nat.mod_lt j hp
  have hd : b*(j/b)+j % b = j := Nat.div_add_mod j b
  calc
    _ = f (b*(b*y+j/b)+j % b) := by congr 1; rw [pow_two, mul_add, ← mul_assoc, add_assoc, hd]
    _ = _ := by rw [h _ _ hm, h _ _ hl, add_assoc, ← h _ _ hm, hd]

private theorem diff_zero (n : ℕ) (hn : (2 ∣ n ∧ ¬ 5 ∣ n) ∨ n = 5) (h3 : n % 3 ≠ 1)
    (h0 : f 0 = 0) (h10 : ∀ y j : ℕ, j < 10 → f (10*y+j) = f y + f j)
    (hb : ∀ y j : ℕ, j < n → f (n*y+j) = f y + f j) : ∀ x, f x = 0 := by
  have np : 0 < n := by omega
  obtain ⟨b, he, h5, h⟩ : ∃ b : ℕ, 2 ∣ b ∧ ¬ 5 ∣ b ∧ Block f b := by
    rcases hn with ⟨h1,h2⟩ | rfl
    · exact ⟨n,h1,h2,hb⟩
    refine ⟨2, by decide, by decide, ?_⟩
    intro y j hj
    calc
      f (2*y+j) = f (5*(2*y+j)) := by simpa [h0] using (hb (2*y+j) 0 (by decide)).symm
      _ = f (10*y+5*j) := by congr 1; ring
      _ = _ := by rw [h10 _ _ (by omega)]; congr 1; simpa [h0] using hb j 0 (by decide)
  let q := ((b^2)^2)^2
  have hq : Block f q := square_block f (square_block f (square_block f h))
  have hlarge : 20 < q := by
    have h2 : 2 ≤ b := by omega
    exact lt_of_lt_of_le (show 20 < (((2:ℕ)^2)^2)^2 by decide)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) 2) 2)
  have hmod : q*2 % 10 = 2 := by
    have hh : b % 10 = 2 ∨ b % 10 = 4 ∨ b % 10 = 6 ∨ b % 10 = 8 := by omega
    change (((b^2)^2)^2)*2 % 10 = 2
    rw [Nat.mul_mod, Nat.pow_mod, Nat.pow_mod (b^2), Nat.pow_mod b]
    rcases hh with hh|hh|hh|hh <;> rw [hh] <;> decide
  let a := q*2/10
  have ha : q*2 = 10*a+2 := by unfold a; omega
  have shift (j : ℕ) (hj : j ≤ 20) : f (10*a+2+j) = f 2 + f j := by
    rw [← ha, hq _ _ (by omega)]
  have fa : f a = 0 := by
    have hh := shift 0 (by decide)
    rw [Nat.add_zero, h10 _ _ (by decide), h0, add_zero] at hh
    exact add_right_cancel (hh.trans (zero_add _).symm)
  have jump (i : ℕ) (hi : i ≤ 7) : f (i+2) = f 2 + f i := by
    have hh := shift i (by omega)
    rw [Nat.add_assoc, Nat.add_comm 2 i, h10 _ _ (by omega), fa, zero_add] at hh
    exact hh
  have delta (k : ℕ) (hk : k ≤ 1) : f (10*(k+1)) - f (10*k+9) = f 2 - f 1 := by
    have h1 := shift (10*k+9) (by omega)
    have h2 := shift (10*(k+1)) (by omega)
    rw [show 10*a+2+(10*k+9) = 10*(a+k+1)+1 by omega, h10 _ _ (by decide)] at h1
    rw [show 10*a+2+10*(k+1) = 10*(a+k+1)+2 by omega, h10 _ _ (by decide)] at h2
    calc
      _ = (f 2 + f (10*(k+1))) - (f 2 + f (10*k+9)) := by abel
      _ = _ := by rw [← h1, ← h2]; abel
  have d (k : ℕ) (hk : k ≤ 1) : f (k+1) - (f k + f 9) = f 2 - f 1 := by
    have hd := delta k hk
    rw [h10 _ _ (by decide), ← Nat.add_zero (10*(k+1)), h10 _ _ (by decide), h0, add_zero] at hd
    exact hd
  have f9 : f 9 = 0 := by
    have hd : f 2 - (f 1 + f 9) = f 2 - f 1 := d 1 (by decide)
    exact add_left_cancel ((sub_right_inj.mp hd).trans (add_zero _).symm)
  have f2 : f 2 = f 1 + f 1 := by
    have hd := d 0 (by decide)
    simp only [h0, f9, zero_add, sub_zero, Nat.zero_add] at hd
    exact (sub_eq_iff_eq_add.mp hd.symm)
  have small (i : ℕ) (hi : i < 10) : f i = i • f 1 := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      match i with
      | 0 => simp [h0]
      | 1 => simp
      | i+2 =>
        rw [jump i (by omega), ih i (by omega) (by omega), add_smul, two_smul, f2, add_comm]
  have nine : (9 : ℕ) • f 1 = 0 := (small 9 (by decide)).symm.trans f9
  have ten : (10 : ℕ) • f 1 = f 1 := by
    rw [show (10:ℕ) = 9+1 by decide, add_smul, nine, one_smul, zero_add]
  have allx (x : ℕ) : f x = x • f 1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases hx : x < 10
      · exact small x hx
      have hm := Nat.mod_lt x (show 0 < 10 by decide)
      calc
        _ = f (10*(x/10)+x % 10) := by rw [Nat.div_add_mod]
        _ = _ := by
          rw [h10 _ _ hm, ih _ (by omega), small _ hm]
          conv => rhs; lhs; rw [← Nat.div_add_mod x 10]
          rw [add_smul, mul_comm 10, mul_smul, ten]
  have nn : (n-1) • f 1 = 0 := by
    have hh : f n = f 1 := by simpa [h0] using hb 1 0 np
    have hnn : (n-1+1) • f 1 = f 1 := by rw [Nat.sub_add_cancel np, ← allx, hh]
    rw [add_smul, one_smul] at hnn
    exact add_right_cancel (hnn.trans (zero_add _).symm)
  have hdiv : addOrderOf (f 1) ∣ 9 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr nine
  have hdiv' : addOrderOf (f 1) ∣ n-1 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr nn
  have hcop : Nat.Coprime (n-1) 9 := by
    have hp : Nat.Coprime 3 (n-1) := (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
    exact hp.symm.pow_right 2
  have hh : addOrderOf (f 1) ∣ 1 := by simpa only [hcop.gcd_eq_one] using Nat.dvd_gcd hdiv' hdiv
  have h1 : f 1 = 0 := by simpa using (addOrderOf_dvd_iff_nsmul_eq_zero.mp hh)
  intro x
  rw [allx, h1, smul_zero]
end Diff

section Euler
private theorem euler_inverse {V E G : Type} [Fintype E] [Fintype V] [AddCommGroup G]
    (s t : E → V) (w : E → G) (o : V) (P : V → V → G → Prop)
    (nil : ∀ v, P v v 0) (one : ∀ e, P (s e) (t e) (w e))
    (trans : ∀ {x y z a b}, P x y a → P y z b → P x z (a+b))
    (conn : ∀ U : Set V, o ∈ U → (∀ e, s e ∈ U → t e ∈ U) → ∀ v, v ∈ U)
    (bal : ∀ f : V → ℤ, ∑ e, f (s e) = ∑ e, f (t e))
    (zero : ∑ e, w e = 0) : ∀ e, P (t e) (s e) (-w e) := by
  classical
  let dry := fun (R : Finset E) (v : V) => ∀ a ∈ R, s a ≠ v
  have solve : ∀ (S : Finset E) (x y : V),
      (∀ f : V → ℤ, (∑ e ∈ S, f (s e)) - (∑ e ∈ S, f (t e)) = f x - f y) →
      ∃ R ⊆ S, P x y (S.sum w - R.sum w) ∧
        (∀ f : V → ℤ, (∑ e ∈ R, f (s e)) - (∑ e ∈ R, f (t e)) = 0) ∧
        dry R x ∧ dry R y ∧ ∀ a ∈ S, a ∉ R → dry R (t a) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro x y h
      by_cases hd : dry S x
      · have eq : x = y := by
          by_contra hn
          specialize h (fun v => if v = x then 1 else 0)
          rw [Finset.sum_eq_zero (fun i hi => if_neg (hd i hi)), if_pos rfl,
            if_neg (Ne.symm hn)] at h
          have hh : 0 ≤ ∑ i ∈ S, (if t i = x then (1 : ℤ) else 0) :=
            Finset.sum_nonneg fun i _ => by split <;> norm_num
          omega
        subst y
        exact ⟨S, le_rfl, by simpa using nil x, fun f => by simpa using h f,
          hd, hd, fun a ha hn => (hn ha).elim⟩
      unfold dry at hd
      push Not at hd
      obtain ⟨e, he, rfl⟩ := hd
      have lt := Finset.erase_ssubset he
      obtain ⟨R, hr, p, b, d, dy, allR⟩ := ih _ lt (t e) y (by
        intro f
        rw [Finset.sum_erase_eq_sub he, Finset.sum_erase_eq_sub he]
        linarith [h f])
      obtain ⟨T, ht, q, c, dx, _, allT⟩ := ih R (lt_of_le_of_lt hr lt) (s e) (s e)
        (fun f => by simpa using b f)
      have sub : T ⊆ S := fun _ ha => Finset.mem_of_mem_erase (hr (ht ha))
      have keep : ∀ v, dry R v → dry T v := fun _ hv a ha => hv a (ht ha)
      refine ⟨T, sub, ?_, c, dx, keep _ dy, ?_⟩
      · have pp := trans q (trans (one e) p)
        rw [Finset.sum_erase_eq_sub he] at pp
        convert pp using 1
        abel
      · intro a ha hnt
        by_cases ar : a ∈ R
        · exact allT a ar hnt
        by_cases ae : a = e
        · subst a; exact keep _ d
        exact keep _ (allR a (Finset.mem_erase.mpr ⟨ae, ha⟩) ar)
  intro e
  obtain ⟨R, hr, p, _, d, _, hall⟩ := solve (Finset.univ.erase e) (t e) (s e) (by
    intro f
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ e),
      Finset.sum_erase_eq_sub (Finset.mem_univ e), bal f]
    abel)
  let U : Set V := {v | dry R v}
  have cl : ∀ a, s a ∈ U → t a ∈ U := by
    intro a ha
    by_cases h : a = e
    · subst a; exact d
    exact hall a (Finset.mem_erase.mpr ⟨h, Finset.mem_univ a⟩)
      (fun aa => ha a aa rfl)
  have ho : o ∈ U := by
    by_contra no
    let f : V → ℤ := fun v => if v ∈ U then 1 else 0
    have rev : ∀ a, s a ∉ U → t a ∉ U := by
      intro a bad good
      have lt : (∑ i, f (s i)) < ∑ i, f (t i) := by
        apply Finset.sum_lt_sum
        · intro i _
          by_cases h : s i ∈ U
          · simp [f, h, cl i h]
          simp only [f, if_neg h]
          split <;> norm_num
        exact ⟨a, Finset.mem_univ a, by simp [f, bad, good]⟩
      exact (ne_of_lt lt) (bal f)
    exact conn Uᶜ no rev (t e) d
  have emp : R = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun i hi => conn U ho cl (s i) i hi rfl)
  rw [emp, Finset.sum_empty, sub_zero, Finset.sum_erase_eq_sub (Finset.mem_univ e),
    zero, zero_sub] at p
  exact p
end Euler

section Graph
private theorem graph_inv {G : Type} [AddCommGroup G] (n : ℕ) (hn : 1 < n) (F : ℕ → G)
    (h0 : F 0 = 0) (hd : ∀ x a : ℕ, a < 10 → F (10*x+a)=F x+F a)
    (y : ℕ) : ∃ z : ℕ, F (n*z) - F z = -(F (n*y) - F y) := by
  have bal : ∀ f : Fin n → ℤ, ∑ e, f (src407 n e) = ∑ e, f (dst407 n hn e) := by
    intro f
    have h := flow_sum n (fun i => f ⟨i % n,Nat.mod_lt _ (by omega)⟩)
    rw [Finset.sum_sub_distrib,sub_eq_zero] at h
    refine Eq.trans ?_ (h.trans ?_) <;> apply Finset.sum_congr rfl <;> intro e _ <;> apply congrArg f <;> apply Fin.ext
    · exact (Nat.mod_eq_of_lt (src407 n e).isLt).symm
    · exact Nat.mod_mod _ _
  have inv := euler_inverse (src407 n) (dst407 n hn) (fun e => F (e.val % 10)-F (e.val/n))
    ⟨0, by omega⟩ (reach407 n F)
    (fun v b => ⟨b, by simp⟩) (forward407 n hn F hd)
    (by
      intro x y z a b H K i
      obtain ⟨j,hj⟩ := H i
      obtain ⟨k,hk⟩ := K j
      exact ⟨k, by rw [hk,hj,add_assoc]⟩)
    (conn407 n hn) bal (labels_sum n F)
  obtain ⟨z,hz⟩ := reverse407 n hn F hd inv (n*y) y 0 (by omega) (by simp) 0
  exact ⟨z,by simpa [h0] using hz⟩
end Graph

section Necessity
private lemma digits_mod (x : ℕ) : x ≡ (Nat.digits 10 x).sum [MOD 3] := by
  have aux (l : List ℕ) : Nat.ofDigits 10 l ≡ l.sum [MOD 3] := by
    induction l with
    | nil => exact Nat.ModEq.refl 0
    | cons a l ih =>
      rw [Nat.ofDigits_cons, List.sum_cons]
      simpa using (Nat.ModEq.refl (n := 3) a).add ((show 10 ≡ 1 [MOD 3] by decide).mul ih)
  simpa only [Nat.ofDigits_digits] using aux (Nat.digits 10 x)

private theorem necessary (n : ℕ) (hn:0<n) (_ht:¬10 ∣ n) (hi:Set.Infinite {m | Solution n m}) : Good n := by
  obtain ⟨m, hm⟩ := hi.nonempty
  change Solution n m at hm
  obtain ⟨_, _, X, k, hX, hlast, he, hp⟩ := hm
  constructor
  · intro h
    have hn1 : n ≡ 1 [MOD 3] := h
    have h1 : X ≡ m [MOD 3] := by
      have a := hn1.mul (Nat.ModEq.refl X)
      rw [he, one_mul] at a
      exact a.symm.trans (by simpa using (Nat.ModEq.refl m).mul ((show 10 ≡ 1 [MOD 3] by decide).pow k))
    have hs := hp.sum_eq
    rw [List.sum_append] at hs
    have b := digits_mod X
    rw [hs] at b
    have c : m ≡ m+1 [MOD 3] := h1.symm.trans (b.trans ((digits_mod m).symm.add ((digits_mod n).symm.trans hn1)))
    unfold Nat.ModEq at c
    omega
  · have hl : len X = len m + len n := by simpa [len] using hp.length_eq
    have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
    have ha : 10^(len n+len X) < (10:ℕ)^(len m+k+2) := calc
      _ = 10^len n * 10^len X := pow_add _ _ _
      _ ≤ (10*n)*(10*X) := Nat.mul_le_mul (Nat.base_pow_length_digits_le 10 n (by decide) hn.ne') (Nat.base_pow_length_digits_le 10 X (by decide) hx.ne')
      _ = m*(10^k*100) := by rw [show 10*n*(10*X)=n*X*(100) by ring, he]; ring
      _ < 10^len m*(10^k*100) := Nat.mul_lt_mul_of_pos_right (Nat.lt_base_pow_length_digits (m:=m) (b:=10) (by decide)) (by positivity)
      _ = _ := by rw [pow_add, pow_add]; ring
    have hb := (Nat.pow_lt_pow_iff_right (by decide : 1 < (10:ℕ))).mp ha
    have hk : 2*len n-1 ≤ k := by omega
    have hh : ∃ p : ℕ, (p=2 ∨ p=5) ∧ ¬p ∣ X := by
      by_cases H : 2 ∣ X
      · refine ⟨5, Or.inr rfl, fun h => hlast ?_⟩
        exact (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd H h
      · exact ⟨2, Or.inl rfl, H⟩
    obtain ⟨p, hp', hpx⟩ := hh
    have pp : Nat.Prime p := by rcases hp' with rfl|rfl <;> decide
    have pd : p ∣ 10 := by rcases hp' with rfl|rfl <;> decide
    refine ⟨p, hp', (pow_dvd_pow p hk).trans ?_⟩
    apply ((pp.coprime_iff_not_dvd.mpr hpx).pow_left k).dvd_of_dvd_mul_right
    rw [he]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pd k) _
end Necessity

section Suffix
private lemma dec_hi (x : ℕ) : x < 10 ^ len x :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

private lemma dec_len_pos {x : ℕ} (hx : 0 < x) : 0 < len x := by
  by_contra! h
  have := dec_hi x
  rw [show len x = 0 by omega, pow_zero] at this
  omega

private lemma end_nonzero (a b w : ℕ) (hw : 0 < w) (hb : ¬10 ∣ b) :
    ¬10 ∣ a * 10^w + b := by
  have h : 10 ∣ a * 10^w := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  exact fun hh => hb ((Nat.dvd_add_right h).mp hh)

private theorem suff (n : ℕ) (hn : 0<n) (ht : ¬10 ∣ n) (hg : Good n)
    (loops : ∀ a b c : ℕ, ∃ z : ℕ, F (n*z)-F z = F a-F b-F c) :
    Set.Infinite {m | Solution n m} := by
  obtain ⟨_,p,hp,u,hu⟩ := hg
  let k := 2*len n-1
  have hk : 0 < k := by have := dec_len_pos hn; unfold k; omega
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hu; omega)
  have hut : ¬10 ∣ u := fun h => ht (by rw [hu]; exact dvd_mul_of_dvd_right h _)
  obtain ⟨v,hv,hvt,hve⟩ : ∃ v : ℕ, v < 10^k ∧ ¬10 ∣ v ∧ n*v = u*10^k := by
    rcases hp with h|h
    · subst p
      refine ⟨5^k, Nat.pow_lt_pow_left (by decide) (by omega), ?_, ?_⟩
      · intro hh
        have h := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) hh)
        exact (by decide : ¬2 ∣ 5) h
      · change n = 2^k*u at hu
        rw [hu, show 10 = (2:ℕ)*5 by decide, mul_pow]
        ring
    · subst p
      refine ⟨2^k, Nat.pow_lt_pow_left (by decide) (by omega), ?_, ?_⟩
      · intro hh
        have h := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) hh)
        exact (by decide : ¬5 ∣ 2) h
      · change n = 5^k*u at hu
        rw [hu, show 10 = (5:ℕ)*2 by decide, mul_pow]
        ring
  obtain ⟨z,hz⟩ := loops (1*10^k+v) n (n*10^(len u)+u)
  rw [F_append 1 v k hv, F_append n u _ (dec_hi u)] at hz
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  let L := max (len (n*z)) (len z) + B
  have hnz : n*z < 10^L := (dec_hi _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  have hzz : z < 10^L := (dec_hi _).trans_le (Nat.pow_le_pow_right (by decide) (by unfold L; omega))
  let w := len u
  let m := (n*10^L+n*z)*10^w+u
  let X := (1*10^L+z)*10^(w+k)+v
  have hvw : v < 10^(w+k) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hsol : Solution n m := by
    refine ⟨by unfold m; omega, end_nonzero _ _ _ (dec_len_pos hu0) hut, X, k, ?_,
      end_nonzero _ _ _ (by omega) hvt, ?_, perm_of_F _ _ _ ?_ ?_⟩
    · have h1 : 0 < 1*10^L+z := by positivity
      exact (Nat.pow_le_pow_right (by decide : 0<10) (by omega : k≤w+k)).trans
        ((Nat.le_mul_of_pos_left _ h1).trans (Nat.le_add_right _ _))
    · unfold X m
      rw [mul_add n _ v, hve, pow_add]
      ring
    · unfold X m
      rw [len_append _ _ _ (by positivity) hvw, len_append _ _ _ (by positivity) (dec_hi u),
          len_append 1 _ _ (by decide) hzz, len_append n _ _ hn hnz]
      have hl : len 1 = 1 := by decide
      have := dec_len_pos hn
      unfold k w
      omega
    · unfold X m
      rw [F_append _ _ _ hvw, F_append _ _ _ (dec_hi u), F_append _ _ _ hzz, F_append _ _ _ hnz]
      rw [sub_eq_iff_eq_add.mp hz]
      abel
  have hb : m ≤ B := hB (show m ∈ {m | Solution n m} from hsol)
  have hL : L < 10^L := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
  have h1 := Nat.le_mul_of_pos_left (10^L) hn
  have h2 := Nat.le_mul_of_pos_right (n*10^L+n*z) (by positivity : 0 < 10^w)
  have h3 : B ≤ L := by unfold L; omega
  unfold m at hb
  omega
end Suffix

section Main
private theorem classification (n : ℕ) (hn : 0 < n) (ht : ¬10 ∣ n) :
    Set.Infinite {m | Solution n m} ↔ Good n := by
  refine ⟨necessary n hn ht, ?_⟩
  intro hg
  obtain ⟨hbig, hcase⟩ := good_cases n hn ht hg
  have inv := graph_inv n hbig F F_zero F_step
  let π := QuotientAddGroup.mk' (defects n inv)
  have vanish : ∀ x, π (F x) = 0 := by
    apply diff_zero (fun i => π (F i)) n hcase hg.1
    · simp [F_zero]
    · intro y j hj
      rw [F_step y j hj, map_add]
    · exact quotient_step n hbig inv
  apply suff n hn ht hg
  intro a b c
  have h : π (F a - F b - F c) = 0 := by
    rw [map_sub,map_sub,vanish,vanish,vanish,sub_zero,sub_zero]
  exact (QuotientAddGroup.eq_zero_iff _).mp h

private theorem conjecture (t : ℕ) (ho : Odd t) :
    Set.Infinite {m | Solution (2^t) m} := by
  have ht : ¬10 ∣ 2^t := by
    intro h
    have h5 := dvd_trans (show 5 ∣ 10 by decide) h
    have hp : Nat.Prime 5 := by decide
    exact (by decide : ¬5 ∣ 2) (hp.dvd_of_dvd_pow h5)
  apply (classification _ (by positivity) ht).mpr
  obtain ⟨j,rfl⟩ := ho
  exact good_pow j
end Main

end Israel

theorem Conjectures.CenterManuscripts.FractionClassification : (by
  classical
  exact ∀ n : ℕ, 0 < n → (¬10 ∣ n) → (Set.Infinite {m | (fun n m : ℕ => 0 < m ∧ ¬10 ∣ m ∧ ∃ x k : ℕ, 10^k ≤ x ∧ ¬10 ∣ x ∧ n*x=m*10^k ∧ (Nat.digits 10 x).Perm (Nat.digits 10 m ++ Nat.digits 10 n)) n m} ↔ (n % 3 ≠ 1 ∧ ∃ p : ℕ, (p=2 ∨ p=5) ∧ p^(2*(Nat.digits 10 n).length-1) ∣ n))) := by
  intro n hn ht
  exact Israel.classification n hn ht
