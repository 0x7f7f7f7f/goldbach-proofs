import Mathlib

/-!
# Ordered solutions of the integral crystal equation

The motivating question is the uniqueness of components in the
biharmonic mean problem of Abrate, Barbero, Cerruti and Murru.
All auxiliary identities are on integers so that the inverse moves
are polynomial and do not require division.

For the original recurrence see arXiv:1601.03081v1, Theorem 5.
The coprime smaller-components case is also known from Left to Solve,
Arxiv.1601.03081.crystals_components_unique.R1.H1 (@Salofe and @MBimrose).
Here we give a self-contained proof and also exclude nested factors.
For the classical set bound compare Erdős, Ko and Rado (1961), Theorem 1,
and Katona, Strong qualitative independence, Theorem 1.1.
This does not decide uniqueness in the remaining configurations.
-/

namespace CrystalOrbit

def On (k a b : ℤ) : Prop := (a+b)^2 = k*(a+1)*(b+1)

def jump (k a b : ℤ) := k*(a+1)-2*a-b

def term (k : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 2*k-1
  | n+2 => jump k (term k (n+1)) (term k n)

variable {a b k : ℤ}

lemma flip (h : On k a b) : On k b a := by
  unfold On at *
  rw [add_comm b a]
  calc
    _ = _ := h
    _ = _ := by ring

lemma transfer (h : On k a b) : On k (jump k a b) a := by
  unfold On jump at *
  linear_combination h

lemma product (h : On k a b) : (jump k a b+1)*(b+1) = (a-1)^2 := by
  unfold On jump at *
  linear_combination -h

lemma undo (k a b : ℤ) : jump k a (jump k a b) = b := by
  unfold jump
  ring

lemma decrease (h : On k a b) (ha : 1 < a) (hab : a ≤ b) :
    0 ≤ jump k a b ∧ jump k a b < a := by
  have hb : 0 < b+1 := by omega
  have hp : 0 < jump k a b + 1 := pos_of_mul_pos_left
    ((product h).symm ▸ sq_pos_of_pos (by omega : 0 < a-1)) hb.le
  refine ⟨by omega, ?_⟩
  have hx : (a-1)^2 < (a+1)*(b+1) := by
    nlinarith [mul_nonneg (by omega : 0 ≤ a+1) (by omega : 0 ≤ b-a)]
  have hh : jump k a b + 1 < a+1 := lt_of_mul_lt_mul_right (by rwa [product h]) hb.le
  omega

lemma term_equation (k : ℤ) (n : ℕ) : On k (term k n) (term k (n+1)) := by
  induction n with
  | zero => simp only [term, On]; ring
  | succ n ih => exact flip (transfer (flip ih))

lemma grows (hk : 4 ≤ k) (n : ℕ) :
    1 ≤ term k n ∧ term k n < term k (n+1) := by
  induction n with
  | zero => simp only [term]; omega
  | succ n ih =>
    obtain ⟨hl, hg⟩ := ih
    refine ⟨by omega, ?_⟩
    change term k (n+1) < k*(term k (n+1)+1)-2*term k (n+1)-term k n
    nlinarith [mul_nonneg (by omega : 0 ≤ k-4) (by omega : 0 ≤ term k (n+1)+1)]

lemma odd_jump (k : ℤ) (ha : Odd a) (hb : Odd b) : Odd (jump k a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨k*(u+1)-2*u-v-2, ?_⟩
  unfold jump
  ring

lemma start (h : On k 1 a) (ha : 0 < a) : a = 2*k-1 := by
  have hp : 0 < a+1 := by omega
  have hn : (a+1-2*k)*(a+1) = 0 := by
    unfold On at h
    linear_combination h
  have := (mul_eq_zero.mp hn).resolve_right hp.ne'
  omega

theorem ordered_aux (s : ℕ) (hs : a ≤ s) (ha : 1 < a) (hab : a ≤ b)
    (ha' : Odd a) (hb' : Odd b) (h : On k a b) :
    (k = 3 ∧ a = 5 ∧ b = 7) ∨
    (4 ≤ k ∧ ∃ n : ℕ, a = term k (n+1) ∧ b = term k (n+2)) := by
  induction s generalizing a b with
  | zero => omega
  | succ s ih =>
    let c := jump k a b
    have hc : 0 ≤ c ∧ c < a := decrease h ha hab
    have hc' : Odd c := odd_jump k ha' hb'
    have hca : On k c a := transfer h
    have he : b = jump k a c := (undo k a b).symm
    by_cases hcl : 1 < c
    · rcases ih (by omega : c ≤ s) hcl hc.2.le hc' ha' hca with ⟨h3,h5,h7⟩ | ⟨hk,n,hn,hp⟩
      · rw [h3,h5,h7] at he
        norm_num [jump] at he
        omega
      · right
        refine ⟨hk, n+1, hp, ?_⟩
        exact he.trans (congrArg₂ (jump k) hp hn)
    · have hce : c = 1 := by obtain ⟨i,hi⟩ := hc'; omega
      rw [hce] at he hca
      have hv := start hca (by omega)
      have hk : 3 ≤ k := by
        by_contra! hf
        have hk : k = 2 := by omega
        rw [hk] at he hv
        norm_num [jump] at he
        omega
      rcases hk.eq_or_lt with h3|hk
      · rw [← h3] at hv he
        norm_num [jump] at hv he
        exact Or.inl ⟨h3.symm, by omega, by omega⟩
      · exact Or.inr ⟨by omega, 0, hv, he.trans (congrArg₂ (jump k) hv rfl)⟩

theorem ordered (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b) (h : On k a b) :
    (k = 3 ∧ a = 5 ∧ b = 7) ∨
    (4 ≤ k ∧ ∃ n : ℕ, a = term k (n+1) ∧ b = term k (n+2)) :=
  ordered_aux a.toNat (by omega) ha hab ha' hb' h

lemma data (k : ℤ) (n : ℕ) :
    Odd (term k n) ∧ Odd (term k (n+1)) ∧
    ∃ m : ℤ, Odd m ∧ term k n + term k (n+1) = k * (m+1) := by
  induction n with
  | zero =>
    simp only [term]
    exact ⟨⟨0, by decide⟩, ⟨k-1,by ring⟩, 1, ⟨0,by decide⟩, by ring⟩
  | succ n ih =>
    obtain ⟨ha,hb,m,hm,h⟩ := ih
    refine ⟨hb, odd_jump k hb ha, term k (n+1)-1-m, ?_, ?_⟩
    · obtain ⟨x,hx⟩ := hb
      obtain ⟨y,hy⟩ := hm
      exact ⟨x-y-1,by omega⟩
    · rw [show n.succ + 1 = n+2 by rfl, term, jump]
      linear_combination -h

theorem arithmetic (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b)
    (h : On k a b) :
    3 ≤ k ∧ ∃ m : ℤ, Odd m ∧ a+b = k*(m+1) ∧
      a*b+1 = (a+b)*m ∧ a*b+1 = k*m*(m+1) ∧ 1 < m ∧ m < a := by
  rcases ordered ha hab ha' hb' h with ⟨rfl,rfl,rfl⟩|⟨hk,n,rfl,rfl⟩
  · exact ⟨le_rfl,3,⟨1,rfl⟩,by decide⟩
  · obtain ⟨_,_,m,hm,hs⟩ := data k (n+1)
    generalize term k (n+1) = x, term k (n+2) = y at *
    have hp : k ≠ 0 := by omega
    have hx : x*y+1 = (x+y)*m := by
      apply mul_left_cancel₀ hp
      unfold On at h
      linear_combination -h + (x+y)*hs
    refine ⟨by omega, m, hm, hs, hx, ?_, ?_, ?_⟩
    · rw [hx,hs]
      ring
    · by_contra! hsmall
      nlinarith [mul_pos (by omega : 0 < x-1) (by omega : 0 < y-1),
        mul_nonneg (by omega : 0 ≤ x+y) (by omega : 0 ≤ 1-m)]
    · by_contra! hlarge
      nlinarith [mul_nonneg (by omega : 0 ≤ x+y) (by omega : 0 ≤ m-x)]

/-- A consequence of descent. Coprimality is forced, not an assumption
on the components. -/
lemma coprime (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b)
    (h : On k a b) : IsCoprime a b := by
  obtain ⟨_,m,_,_,hm,_⟩ := arithmetic ha hab ha' hb' h
  exact ⟨m-b,m, by linear_combination -hm⟩

def IntegralMean (x y : ℕ) : Prop :=
  2*(x+1)*(y+1) ∣ (x+y)^2 + (x*y+1)^2

theorem integral_iff {x y : ℕ} (hx : Odd x) :
    IntegralMean x y ↔ ∃ k : ℤ, On k x y := by
  have ht : (2:ℤ) ∣ ((x:ℤ)+1)*(y+1) := by
    obtain ⟨q,hq⟩ := hx
    rw [hq]
    push_cast
    exact ⟨((q:ℤ)+1)*(y+1), by ring⟩
  have hc : (2:ℤ)*((x:ℤ)+1)*(y+1) ∣
      (((x:ℤ)+y)^2 + ((x:ℤ)*y+1)^2 - 2*((x:ℤ)+y)^2) := by
    obtain ⟨c,hc⟩ := ht
    refine ⟨c-((x:ℤ)+y),?_⟩
    linear_combination (((x:ℤ)+1)*(y+1))*hc
  unfold IntegralMean
  rw [← Int.natCast_dvd_natCast]
  push_cast
  rw [dvd_iff_dvd_of_dvd_sub hc, mul_assoc, mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)]
  exact exists_congr fun k => by
    unfold On
    rw [mul_comm (((x:ℤ)+1)*(y+1)),mul_assoc]

lemma lower (hk : 4 ≤ k) (n : ℕ) : 2*k-1 ≤ term k (n+1) := by
  have hm : StrictMono (term k) := strictMono_nat_of_lt_succ fun m => (grows hk m).2
  exact hm.monotone (by omega : 1 ≤ n+1)

lemma strict (hk : 4 ≤ k) (n : ℕ) : term k n < term k (n+1) := (grows hk n).2

lemma scale_bound (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b)
    (h : On k a b) : 2*k-1 ≤ a ∧ 3 ≤ k := by
  rcases ordered ha hab ha' hb' h with ⟨rfl,rfl,rfl⟩ | ⟨hk,n,rfl,rfl⟩
  · decide
  · exact ⟨lower hk n, by omega⟩

theorem integral_odd {x y : ℕ} (h : IntegralMean x y) : Odd x ∧ Odd y := by
  obtain ⟨z,hz⟩ := h
  rcases Nat.even_or_odd x with ⟨i,rfl⟩|hx <;> rcases Nat.even_or_odd y with ⟨j,rfl⟩|hy
  · ring_nf at hz; omega
  · obtain ⟨j,rfl⟩ := hy
    ring_nf at hz
    omega
  · obtain ⟨i,rfl⟩ := hx
    ring_nf at hz
    omega
  · exact ⟨hx,hy⟩

/-! ## Nested factorizations -/

/-- An integral comparison valid for either orientation of the inner pair.
Here the two pairs are (a, y*z) and (a*z, y), with respective means m and n. -/
lemma nested_index {m n z y l : ℤ}
    (ha : 1 < a) (hz : 1 < z) (hy : 0 < y) (hm : 1 < m) (hn : 1 < n)
    (hp : 2 ≤ a-m) (hcop : IsCoprime a y)
    (hs : (a+y*z)*m = (a*z+y)*n) (hl : a*z+y = l*(n+1)) :
    ∃ r : ℤ, 0 < r ∧ m*z-n = a*r ∧ r*(a*z+y) = m*(z^2-1) ∧
      0 < l*r*(z-r)-(z^2-1) ∧
      (l*r*(z-r)-(z^2-1))*(n+1) = (z^2-1)*((a-m)*r-1) := by
  have hd : a ∣ m*z-n := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨n*z-m, by linear_combination hs⟩
  obtain ⟨r, hr⟩ := hd
  have he : r*(a*z+y) = m*(z^2-1) := by
    apply mul_left_cancel₀ (by omega : a ≠ 0)
    linear_combination hs - (a*z+y)*hr
  have hz2 : 0 < z^2-1 := by nlinarith
  have hrp : 0 < r := by
    have hpos : 0 < a*z+y := by
      have := mul_pos (by omega : 0 < a) (by omega : 0 < z)
      omega
    apply pos_of_mul_pos_left _ hpos.le
    rw [he]
    exact mul_pos (by omega) hz2
  have hu : (l*r*(z-r)-(z^2-1))*(n+1) = (z^2-1)*((a-m)*r-1) := by
    linear_combination (z-r)*he - (r*(z-r))*hl + (z^2-1)*hr
  refine ⟨r, hrp, hr, he, ?_, hu⟩
  apply pos_of_mul_pos_left _ (by omega : 0 ≤ n+1)
  rw [hu]
  have := mul_le_mul_of_nonneg_right hp hrp.le
  exact mul_pos hz2 (by omega)

/-- For equal products on two crystal orbits, the least component cannot
divide the lesser member of the inner pair. -/
theorem not_dvd_smaller {c d l : ℤ}
    (ha : 1 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (ha' : Odd a) (hb' : Odd b) (hc' : Odd c) (hd' : Odd d)
    (h : On k a b) (h' : On l c d) (hs : a*b = c*d) : ¬ a ∣ c := by
  intro hdv
  have hc : 1 < c := by omega
  obtain ⟨_, m, hmo, _, hma, _, hm, hma'⟩ :=
    arithmetic ha (by omega : a ≤ b) ha' hb' h
  obtain ⟨_, n, _, hl, hnc, _, hn, _⟩ :=
    arithmetic hc hcd.le hc' hd' h'
  have hcop := (coprime hc hcd.le hc' hd' h').of_isCoprime_of_dvd_left hdv
  have hp : 2 ≤ a-m := by
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hmo
    omega
  have hhalf : c < 2*n := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ c+d)
    nlinarith [mul_nonneg (by omega : 0 ≤ c) (by omega : 0 ≤ d-c)]
  obtain ⟨z, rfl⟩ := hdv
  have hz : 1 < z := lt_of_mul_lt_mul_left (by simpa using hac : a*1 < a*z)
    (by omega : 0 ≤ a)
  have hb : b = d*z := by
    apply mul_left_cancel₀ (by omega : a ≠ 0)
    linear_combination hs
  subst b
  have he : (a+d*z)*m = (a*z+d)*n := by linear_combination hs - hma + hnc
  obtain ⟨r, hrp, hr, _, hu, heq⟩ :=
    nested_index ha hz (by omega : 0 < d) hm hn hp hcop he hl
  have hpz : (a-m)*z^2 < a := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ a)
    calc
      a*((a-m)*z^2) = (a-m)*(a*z*z) := by ring
      _ ≤ (a-m)*(a+d*z) := by
        apply mul_le_mul_of_nonneg_left _ (by omega : 0 ≤ a-m)
        have := mul_le_mul_of_nonneg_right hcd.le (by omega : 0 ≤ z)
        omega
      _ = a*a-1 := by linear_combination hma
      _ < a*a := by omega
  have hsmall : (z^2-1)*((a-m)*r-1) < n+1 := by
    calc
      _ < (a-m)*z^2*r := by
        have := mul_le_mul_of_nonneg_right hp hrp.le
        nlinarith [sq_nonneg z]
      _ < a*r := mul_lt_mul_of_pos_right hpz hrp
      _ < n+1 := by
        have := mul_lt_mul_of_pos_right hma' (by omega : 0 < z)
        omega
  have hbig := mul_le_mul_of_nonneg_right
    (show 1 ≤ l*r*(z-r)-(z^2-1) by omega) (by omega : 0 ≤ n+1)
  rw [one_mul, heq] at hbig
  exact hsmall.not_ge hbig

/-! ## Crossed factorizations -/

/-- The first positive orbit index has mean 2k-3. Monotonicity lets the
second positive index bound all later means at once. -/
private lemma front_mean_gap {m : ℤ}
    (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b)
    (h : On k a b) (hk : 4 ≤ k) (hs : a+b = k*(m+1)) :
    (a = m+2 ∧ 2*k = m+3) ∨ 2*k*(k-3) < m := by
  rcases ordered ha hab ha' hb' h with ⟨_, _, _⟩ | ⟨_, i, hi, hj⟩
  · omega
  have hmono : StrictMono (term k) := strictMono_nat_of_lt_succ (strict hk)
  cases i with
  | zero =>
    left
    have hfirst : a = 2*k-1 := hi
    have he : 2*k = m+3 := by
      apply mul_left_cancel₀ (by omega : k ≠ 0)
      rw [hi, hj] at hs
      norm_num [term, jump] at hs
      linear_combination hs
    exact ⟨by omega, he⟩
  | succ i =>
    right
    have hbound : k*(2*k*(k-3)+4) ≤ k*(m+1) := by
      calc
        _ = term k 2 + term k 3 := by norm_num [term, jump]; ring
        _ ≤ term k (i.succ+1) + term k (i.succ+2) :=
          by
            have h₂ := hmono.monotone (show 2 ≤ i.succ+1 by omega)
            have h₃ := hmono.monotone (show 3 ≤ i.succ+2 by omega)
            omega
        _ = _ := by rw [← hi, ← hj, hs]
    have := le_of_mul_le_mul_left hbound (by omega : 0 < k)
    omega

private lemma front_ratio (ha : 1 < a) (hab : a ≤ b) (ha' : Odd a) (hb' : Odd b)
    (h : On k a b) : 2*b < (2*k-3)*a := by
  have hs := (scale_bound ha hab ha' hb' h).1
  have hj := (decrease h ha hab).1
  obtain ⟨i, hi⟩ := odd_jump k ha' hb'
  have hp : 1 ≤ jump k a b := by omega
  unfold jump at hp
  linarith

/-- Adding the two ratio bounds suffices. If w were at least k-2, the
two excess terms in the upper bounds would add up to a-c, which is negative. -/
private lemma front_width {c l w : ℤ} (ha : 1 < a) (hac : a < c) (hlk : l < k)
    (h₁ : 2*(c*w) < (2*k-3)*a) (h₂ : 2*(a*w) < (2*l-3)*c) :
    w ≤ k-3 := by
  by_contra! hw
  have hx := mul_le_mul_of_nonneg_right (show 2*k-3 ≤ 2*w+1 by omega) (by omega : 0 ≤ a)
  have hy := mul_le_mul_of_nonneg_right (show 2*l-3 ≤ 2*w-1 by omega) (by omega : 0 ≤ c)
  linarith

private lemma front_relation {m n c w r : ℤ}
    (hra : m*w-n = a*r) (hrc : n*w-m = c*r)
    (hm : a*(c*w)+1 = (a+c*w)*m) (hrw : r*(a+c*w) = n*(w^2-1)) :
    w^2*(m^2+n^2) = ((w-r)*w^2+w+r)*m*n+r^2 := by
  have he : (m*w-n)*(n*w-m)*w+r^2 = r*m*n*(w^2-1) := by
    rw [hra, hrc]
    linear_combination r^2*hm + (r*m)*hrw
  linear_combination -he

/-- The remaining contradiction depends only on the two means, their
parameters, the width w and its decomposition as r+u. -/
theorem not_dvd_larger_of
    (tail : ∀ k l m n w r u c : ℤ, 4 ≤ l → l < k → 1 < m → m < n → n < c →
      2 ≤ r → Odd u → 3 ≤ u → u = w-r → w ≤ k-3 → w < m → Even r →
      r*k*(m+1) = n*(w^2-1) → r*l*(n+1) = m*(w^2-1) →
      w^2*(m^2+n^2) = (u*w^2+w+r)*m*n+r^2 →
      ((n = m*u-2*r ∧ 2*k = m+3 ∧ 2*c*w = m^2+2*m-1) ∨ 2*k*(k-3) < m) → False)
    {c d l : ℤ}
    (ha : 1 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (ha' : Odd a) (hb' : Odd b) (hc' : Odd c) (hd' : Odd d)
    (h : On k a b) (h' : On l c d) (hs : a*b = c*d) : ¬ a ∣ d := by
  intro hdv
  have hc : 1 < c := by omega
  have hab : a ≤ b := by omega
  have hl : 4 ≤ l := by
    rcases ordered hc hcd.le hc' hd' h' with ⟨_, hc5, hd7⟩ | ⟨hl, _⟩
    · obtain ⟨i, hi⟩ := ha'
      obtain ⟨w, hw⟩ := hdv
      rw [show a = 3 by omega] at hw
      omega
    · exact hl
  obtain ⟨_, m, hmo, hK, hma, _, hm, hma'⟩ := arithmetic ha hab ha' hb' h
  obtain ⟨_, n, hno, hL, hnc, _, hn, hnc'⟩ := arithmetic hc hcd.le hc' hd' h'
  have hcop := (coprime hc hcd.le hc' hd' h').symm.of_isCoprime_of_dvd_left hdv
  have hp : 2 ≤ a-m := by
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hmo
    omega
  have hkm : k ≤ m := by
    have hs' := (scale_bound ha hab ha' hb' h).1
    have hhalf : a < 2*m := by
      apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ a+b)
      nlinarith [mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b-a)]
    omega
  obtain ⟨w, rfl⟩ := hdv
  have hw : 1 < w :=
    lt_of_mul_lt_mul_left (by simpa using hac.trans hcd : a*1 < a*w) (by omega : 0 ≤ a)
  have hb : b = c*w := by
    apply mul_left_cancel₀ (by omega : a ≠ 0)
    linear_combination hs
  subst b
  have he : (a+c*w)*m = (a*w+c)*n := by linear_combination hs - hma + hnc
  have hsum : a*w+c < a+c*w := by
    linarith [mul_pos (by omega : 0 < c-a) (by omega : 0 < w-1)]
  have hmn : m < n := by
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ a*w+c)
    rw [← he]
    exact mul_lt_mul_of_pos_right hsum (by omega)
  rw [add_comm c] at hL
  have hlk : l < k := by
    apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ m+1)
    rw [← hK]
    exact (mul_lt_mul_of_pos_left (by omega : m+1 < n+1) (by omega : 0 < l)).trans
      (hL.symm.trans_lt hsum)
  have hwidth := front_width ha hac hlk (front_ratio ha hab ha' hb' h)
    (front_ratio hc hcd.le hc' hd' h')
  obtain ⟨r, hr, hra, hrL, _, _⟩ := nested_index ha hw (by omega : 0 < c) hm hn hp hcop he hL
  have hrc : n*w-m = c*r := by
    apply mul_left_cancel₀ (by omega : a ≠ 0)
    linear_combination c*hra - he
  have hrK : r*(a+c*w) = n*(w^2-1) := by linear_combination -hra - w*hrc
  have how : Odd w := (Int.odd_mul.mp hd').2
  have her : Even r := by
    have har : Even (a*r) := hra ▸ (hmo.mul how).sub_odd hno
    exact (Int.even_mul.mp har).resolve_left (Int.not_even_iff_odd.mpr ha')
  have hr2 : 2 ≤ r := by obtain ⟨i, hi⟩ := her; omega
  have hou := how.sub_even her
  have hu : 3 ≤ w-r := by
    have hu' : 1 < w-r := by
      apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ a)
      linarith [mul_pos (by omega : 0 < a-m) (by omega : 0 < w-1)]
    obtain ⟨i, hi⟩ := hou
    omega
  refine tail k l m n w r (w-r) c hl hlk hm hmn hnc' hr2 hou hu rfl hwidth
    (by omega) her ?_ ?_ (front_relation hra hrc hma hrK) ?_
  · rw [mul_assoc, ← hK, hrK]
  · rw [mul_assoc, ← hL, hrL]
  · rcases front_mean_gap ha hab ha' hb' h (by omega) hK with ⟨ha2, hk2⟩ | hlarge
    · exact Or.inl ⟨by linear_combination -hra - r*ha2, hk2,
        by linear_combination hma - (c*w-m)*ha2⟩
    · exact Or.inr hlarge

end CrystalOrbit

namespace CrystalEnd

/-- The two bounds on the integer J force the odd coefficient in h4 to be one.
The resulting value of r makes the lower bound on J impossible. -/
theorem finish (k l m w r u J : ℤ) (hm : 1 < m) (hr : 2 ≤ r) (hu : 3 ≤ u)
    (he : u = w - r) (hp : 1 ≤ J)
    (h1 : 2 * m * u ^ 3 * J > r * (u ^ 3 + m))
    (h2 : 10 * w * u ^ 3 * J < 11 * u ^ 3 + 3 * w * u ^ 3 + 8 * w ^ 2)
    (h3 : m * r < 2 * u * (w ^ 2 - 1))
    (h4 : 2 * (u ^ 3 - J) = r * (2 * (k + l - u * w - u ^ 2 - 2) + 1)) : False := by
  have hw : 5 ≤ w := by omega
  have cube : 27 ≤ u ^ 3 := by
    simpa using pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 3) hu 3
  have nine : 9 * u ≤ u ^ 3 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (by positivity : 0 ≤ u * (u + 3))]
  -- First absorb the term 11 / (10w) in the upper bound on J.
  have hw' : 22 ≤ w := by
    by_contra! h
    have hpos : 0 ≤ 7 * w - 11 := by omega
    have hsmall : 0 ≤ (w - 2) * (21 - w) := mul_nonneg (by omega) (by omega)
    linarith only [h2, hw, hsmall, mul_le_mul_of_nonneg_left cube hpos,
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 10 * w * u ^ 3)]
  have upper : 20 * u ^ 3 * J < 7 * u ^ 3 + 16 * w := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ w by omega)
    linarith only [h2, mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ u ^ 3)]
  have large : 2 * u ^ 3 < 3 * r := by
    linarith only [upper, he, nine, cube,
      mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 20 * u ^ 3)]
  have small : 2 * J < r + 2 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 10 * u ^ 3)
    linarith only [upper, he, nine, cube, hr, mul_le_mul_of_nonneg_right cube
      (show 0 ≤ r by omega)]
  -- There is only one odd integer strictly between -1 and 3.
  have lo : -1 < 2 * (k + l - u * w - u ^ 2 - 2) + 1 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r by omega)
    rw [← h4]
    linarith only [small, cube]
  have hi : 2 * (k + l - u * w - u ^ 2 - 2) + 1 < 3 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r by omega)
    rw [← h4]
    linarith only [large, hp]
  have coeff : 2 * (k + l - u * w - u ^ 2 - 2) + 1 = 1 := by omega
  rw [coeff, mul_one] at h4
  have bound : 27 * w ≤ 55 * u ^ 3 := by
    linarith only [he, h4, hp, mul_nonneg (sq_nonneg (u - 3)) (by positivity : 0 ≤ u + 6)]
  have eq : J = 1 := by
    by_contra h
    have hj : 2 ≤ J := by omega
    linarith only [upper, bound, cube,
      mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 20 * u ^ 3)]
  subst J
  -- Now h1 and h3 bound 2mr on opposite sides of r²u³.
  have lower : r * u ^ 3 < 2 * m := by
    linarith only [h1, mul_le_mul_of_nonneg_left h4.le (show 0 ≤ m by omega)]
  have hw3 : 2 * w ≤ 3 * r := by linarith only [h4, he, nine, hu]
  have square : 4 * w ^ 2 ≤ 9 * r ^ 2 := by
    linarith only [mul_self_le_mul_self (show 0 ≤ 2 * w by omega) hw3]
  linarith only [h3, hu, mul_lt_mul_of_pos_right lower (show 0 < r by omega),
    mul_le_mul_of_nonneg_left square (show 0 ≤ u by omega),
    mul_le_mul_of_nonneg_right nine (sq_nonneg r)]

end CrystalEnd

namespace CrystalEstimates

/-- The gap between the two bases at the first orbit index. -/
private lemma separation {m n w r u c : ℤ}
    (hnc : n < c) (hr : 2 ≤ r) (hu : 3 ≤ u) (he : u = w-r) (hw : w < m)
    (hN : n = m*u-2*r) (hC : 2*c*w = m^2+2*m-1) :
    (2*u-1)*w < m := by
  have hid : (m-(2*u-1)*w)*(m-w+2) =
      2*w*(c-n)+(2*u-5)*w^2+2*w+1 := by
    linear_combination -hC + 2*w*hN - 4*w*he
  have hpos : 0 < (m-(2*u-1)*w)*(m-w+2) := by
    rw [hid]
    have hw' : 0 < w := by omega
    have hc' : 0 < c-n := by omega
    have hu' : 0 < 2*u-5 := by omega
    positivity
  exact sub_pos.mp (pos_of_mul_pos_left hpos (by omega))

/-- Cleared forms of both first-index bounds and the auxiliary bound on m r. -/
theorem sharp (l m n w r u c J : ℤ) (hl : 4 ≤ l) (hm : 1 < m) (hmn : m < n)
    (hnc : n < c) (hr : 2 ≤ r) (hu : 3 ≤ u) (he : u = w-r) (hw : w < m)
    (hL : r*l*(n+1) = m*(w^2-1)) (hN : n = m*u-2*r)
    (hC : 2*c*w = m^2+2*m-1) (hR : r*(m+1)*(m+3) = 2*n*(w^2-1))
    (hlow : r*n+2*m*r*l < 2*m*n*J)
    (hhigh : 2*w*m*n*J < 4*m*n+3*w*r*n+2*w*m*r*l) :
    2*m*u^3*J > r*(u^3+m) ∧ 10*w*u^3*J < 11*u^3+3*w*u^3+8*w^2 ∧
      m*r < 2*u*(w^2-1) := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  have hu0 : 0 < u := by omega
  have hr0 : 0 < r := by omega
  have hw0 : 0 < w := by omega
  have hl0 : 0 < l := by omega
  have hw2 : 0 < w^2-1 := by nlinarith [show 5 ≤ w by omega]
  have hmu : n+1 < m*u := by omega
  have hmr : m*r < 2*u*(w^2-1) := by
    apply lt_of_mul_lt_mul_left _ hm0.le
    calc
      m*(m*r) = r*m*m := by ring
      _ < r*(m+1)*(m+3) := by gcongr <;> omega
      _ = 2*n*(w^2-1) := hR
      _ < 2*(m*u)*(w^2-1) := by gcongr; omega
      _ = m*(2*u*(w^2-1)) := by ring
  refine ⟨?_, ?_, hmr⟩
  · -- Bound r*l/n from below using n+1 < m*u.
    have hlo : r*n < 2*u^3*(r*l) := by
      apply lt_of_mul_lt_mul_right _ (show 0 ≤ n+1 by omega)
      calc
        r*n*(n+1) < r*(m*u)*(m*u) := by gcongr; omega
        _ = m*u^2*(m*r) := by ring
        _ < m*u^2*(2*u*(w^2-1)) := mul_lt_mul_of_pos_left hmr (by positivity)
        _ = 2*u^3*(r*l)*(n+1) := by rw [mul_assoc (2*u^3), hL]; ring
    apply lt_of_mul_lt_mul_right _ hn0.le
    linarith only [mul_lt_mul_of_pos_left hlo hm0,
      mul_lt_mul_of_pos_left hlow (show 0 < u^3 by positivity)]
  · -- The separation gives both 5*w < m and 5*u*w < 3*m.
    have hgap := separation hnc hr hu he hw hN hC
    have hm5 : 5*w < m :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by omega) hw0.le) hgap
    have hm53 : 5*u*w < 3*m := by
      linarith only [hgap, mul_le_mul_of_nonneg_right
        (show 5*u ≤ 3*(2*u-1) by omega) hw0.le]
    have hn13 : 13*m*u < 15*n := by
      have h15 : 15*r < m*u := by
        calc
          15*r < 5*w*3 := by omega
          _ < m*3 := mul_lt_mul_of_pos_right hm5 (by decide)
          _ ≤ m*u := mul_le_mul_of_nonneg_left hu hm0.le
      linarith only [hN, h15]
    -- The integer comparison 3*15^2 < 4*13^2 suffices after squaring.
    have hs : 3*(m*u)^2 < 4*n^2 := by
      have hsq : (13*m*u)^2 < (15*n)^2 := by gcongr
      linarith only [hsq, sq_nonneg n]
    have hprod : 5*m*u^3*w < 4*n^2 := by
      linarith only [hs, mul_lt_mul_of_pos_right hm53 (show 0 < m*u^2 by positivity)]
    have hhi : 5*u^3*(r*l) < 4*w*n := by
      have hlt : r*l*n < m*w^2 := by
        calc
          r*l*n < r*l*(n+1) := by gcongr; omega
          _ = m*(w^2-1) := hL
          _ < m*w^2 := by gcongr; omega
      apply lt_of_mul_lt_mul_right _ hn0.le
      linarith only [mul_lt_mul_of_pos_left hlt (show 0 < 5*u^3 by positivity),
        mul_lt_mul_of_pos_right hprod hw0]
    have hcorr : 15*w*r < 3*m*w - 9*m := by
      linarith only [mul_lt_mul_of_pos_right hm5 hr0,
        mul_le_mul_of_nonneg_left (show r ≤ w-3 by omega) hm0.le]
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ m*n by positivity)
    linarith only [mul_lt_mul_of_pos_left hhigh (show 0 < 5*u^3 by positivity),
      mul_lt_mul_of_pos_right hcorr (show 0 < n*u^3 by positivity),
      mul_lt_mul_of_pos_left hhi (show 0 < 2*w*m by positivity)]

end CrystalEstimates

namespace CrystalCross

/-- The crossing identities confine an integer I to a short interval. -/
lemma interval {k l m n w r u I : ℤ}
    (hmn : m < n) (hr : 2 ≤ r) (hu : 3 ≤ u) (he : u = w-r) (hw : w < m)
    (hK : r*k*(m+1) = n*(w^2-1)) (hL : r*l*(n+1) = m*(w^2-1))
    (hO : w^2*(m^2+n^2) = (u*w^2+w+r)*m*n+r^2)
    (hI : I = u*w^2-r*(k+l-2)) :
    r*(k-1)*n + r*l*m < I*m*n ∧ I*m*n*w < 2*m*n + r*w*(k*n+l*m) := by
  have rw' : r < w := by omega
  have r0 : 0 < r := by omega
  have w0 : 0 < w := by omega
  have m0 : 0 < m := by omega
  have n0 : 0 < n := by omega
  have hi : I*m*n*w^2 = (w+r)*m*n + r*w^2*(k*n+l*m) - r^2*(w^2-1) := by
    rw [hI]
    linear_combination -(w^2-1)*hO - n*w^2*hK - m*w^2*hL + m*n*w^2*he
  constructor
  · have tr := mul_lt_mul_of_pos_right (show r < n by omega) (show 0 < r*w^2 by positivity)
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ w^2 by positivity)
    nlinarith only [hi, tr, sq_nonneg r, show 0 < (w+r)*m*n by positivity]
  · have tr := mul_lt_mul_of_pos_right rw' (show 0 < m*n by positivity)
    apply lt_of_mul_lt_mul_right _ w0.le
    nlinarith only [hi, tr, mul_nonneg (sq_nonneg r) (show 0 ≤ w^2-1 by nlinarith)]

theorem tail (k l m n w r u c : ℤ) (hl : 4 ≤ l) (hkl : l < k)
    (hm : 1 < m) (hmn : m < n) (hnc : n < c) (hr : 2 ≤ r) (_huo : Odd u)
    (hu : 3 ≤ u) (he : u = w-r) (hwk : w ≤ k-3) (hw : w < m) (hre : Even r)
    (hK : r*k*(m+1) = n*(w^2-1)) (hL : r*l*(n+1) = m*(w^2-1))
    (hO : w^2*(m^2+n^2) = (u*w^2+w+r)*m*n+r^2)
    (cases : (n = m*u-2*r ∧ 2*k=m+3 ∧ 2*c*w=m^2+2*m-1) ∨ 2*k*(k-3) < m) : False := by
  let I := u*w^2-r*(k+l-2)
  have r0 : 0 < r := by omega
  have w0 : 0 < w := by omega
  have m0 : 0 < m := by omega
  have n0 : 0 < n := by omega
  have l0 : 0 < l := by omega
  have k0 : 0 < k-1 := by omega
  obtain ⟨lo,hi⟩ := interval hmn hr hu he hw hK hL hO (rfl : I = _)
  rcases cases with ⟨hN,hk,hC⟩|hfar
  · obtain ⟨j,hj⟩ := hre
    let J := I-j
    have hj' : 2*J = 2*I-r := by unfold J; omega
    have hR : r*(m+1)*(m+3) = 2*n*(w^2-1) := by
      linear_combination 2*hK - r*(m+1)*hk
    have jlo : r*n+2*m*r*l < 2*m*n*J := by
      linear_combination 2*lo - r*n*hk - m*n*hj'
    have jhi : 2*w*m*n*J < 4*m*n+3*w*r*n+2*w*m*r*l := by
      linear_combination 2*hi + w*r*n*hk + w*m*n*hj'
    have jp : 1 ≤ J := by
      have jp' : 0 < 2*m*n*J := lt_trans (by positivity) jlo
      have : 0 < J := pos_of_mul_pos_right jp' (by positivity)
      omega
    have h4 : 2*(u^3-J) = r*(2*(k+l-u*w-u^2-2)+1) := by
      unfold I at hj'
      linear_combination -hj' + (2*u^2+2*u*w)*he
    obtain ⟨h1,h2,h3⟩ := CrystalEstimates.sharp l m n w r u c J hl hm hmn hnc hr hu he hw
      hL hN hC hR jlo jhi
    exact CrystalEnd.finish k l m w r u J hm hr hu he jp h1 h2 h3 h4
  · have kw : 2*k*w < m := (mul_le_mul_of_nonneg_left hwk (by omega : 0 ≤ 2*k)).trans_lt hfar
    have lw : 2*l*w < n := by nlinarith only [mul_lt_mul_of_pos_right hkl w0, kw, hmn]
    have ip : 0 < I := by
      have ip' : 0 < I*m*n := lt_trans (by positivity) lo
      exact pos_of_mul_pos_left (pos_of_mul_pos_left ip' n0.le) m0.le
    have upper : I*m*n*w < (2+r)*m*n := by
      nlinarith only [hi, mul_lt_mul_of_pos_right kw (show 0 < r*n by positivity),
        mul_lt_mul_of_pos_right lw (show 0 < r*m by positivity)]
    nlinarith only [upper, mul_le_mul_of_nonneg_right (show 1 ≤ I by omega)
      (show 0 ≤ m*n*w by positivity), mul_le_mul_of_nonneg_right (show 2+r ≤ w by omega)
      (show 0 ≤ m*n by positivity)]

end CrystalCross

namespace CrystalOrbit

variable {a b c d k l : ℤ}

/-- The smaller outside component cannot divide the upper inside component. -/
theorem not_dvd_larger
    (ha : 1 < a) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (ha' : Odd a) (hb' : Odd b) (hc' : Odd c) (hd' : Odd d)
    (h : On k a b) (h' : On l c d) (hs : a*b = c*d) : ¬ a ∣ d :=
  not_dvd_larger_of CrystalCross.tail ha hac hcd hdb ha' hb' hc' hd' h h' hs

end CrystalOrbit

namespace CrystalOrbit

/-- The two coprime splittings force all four cross gcds to be nontrivial. -/
theorem crossing {a b c d : ℕ}
    (ha : 1 < a) (hac : a < c) (hcd : c ≤ d) (hab : IntegralMean a b)
    (hcd' : IntegralMean c d) (hs : a*b = c*d) :
    a.Coprime b ∧ c.Coprime d ∧
      ¬a.Coprime c ∧ ¬a.Coprime d ∧ ¬b.Coprime c ∧ ¬b.Coprime d := by
  have hc : 1 < c := by omega
  have hdb : d < b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le a)
    rw [hs]
    exact Nat.mul_lt_mul_of_pos_right hac (by omega)
  obtain ⟨hao,hbo⟩ := integral_odd hab
  obtain ⟨hco,hdo⟩ := integral_odd hcd'
  obtain ⟨k,h⟩ := (integral_iff hao).mp hab
  obtain ⟨l,h'⟩ := (integral_iff hco).mp hcd'
  have hao' := (Int.odd_natCast a).mpr hao
  have hbo' := (Int.odd_natCast b).mpr hbo
  have hco' := (Int.odd_natCast c).mpr hco
  have hdo' := (Int.odd_natCast d).mpr hdo
  have cp : a.Coprime b := by
    simpa using Int.isCoprime_iff_nat_coprime.mp
      (coprime (by omega) (by omega) hao' hbo' h)
  have cq : c.Coprime d := by
    simpa using Int.isCoprime_iff_nat_coprime.mp
      (coprime (by omega) (by omega) hco' hdo' h')
  have hd : c < d := lt_of_le_of_ne hcd (by
    rintro rfl
    exact (by omega : c ≠ 1) (cq.eq_one_of_dvd dvd_rfl))
  have hi : (a:ℤ)*b = (c:ℤ)*d := by exact_mod_cast hs
  have h₁ : ¬ a ∣ c := by
    exact_mod_cast not_dvd_smaller (by omega) (by omega) (by omega) (by omega)
      hao' hbo' hco' hdo' h h' hi
  have h₂ : ¬ a ∣ d := by
    exact_mod_cast not_dvd_larger (by omega) (by omega) (by omega) (by omega)
      hao' hbo' hco' hdo' h h' hi
  have hadc : a ∣ c*d := hs ▸ dvd_mul_right a b
  have hca : ¬ c ∣ a := fun e => (Nat.le_of_dvd (by omega) e).not_gt hac
  have hda : ¬ d ∣ a := fun e => (Nat.le_of_dvd (by omega) e).not_gt (hac.trans hd)
  exact ⟨cp,cq,fun z => h₂ (z.dvd_of_dvd_mul_left hadc),
    fun z => h₁ (z.dvd_of_dvd_mul_right hadc),
    fun z => hca (z.symm.dvd_of_dvd_mul_right (hs.symm ▸ dvd_mul_right c d)),
    fun z => hda (z.symm.dvd_of_dvd_mul_right (hs.symm ▸ dvd_mul_left d c))⟩

/-- Noncoprimality is witnessed by a prime with the given two memberships. -/
lemma common {a b : ℕ} (h : ¬a.Coprime b) : ∃ p, Nat.Prime p ∧ p ∣ a ∧ p ∣ b := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt Nat.coprime_iff_gcd_eq_one.mpr h)
  exact ⟨p,hp,dvd_trans hd (Nat.gcd_dvd_left _ _),dvd_trans hd (Nat.gcd_dvd_right _ _)⟩

lemma separate {a b p q : ℕ} (co : a.Coprime b) (hp : Nat.Prime p)
    (hpa : p ∣ a) (hqb : q ∣ b) : p ≠ q := by
  rintro rfl
  exact hp.ne_one ((co.of_dvd_left hpa).eq_one_of_dvd hqb)

end CrystalOrbit

/-!
# A sharp bound for families with four nonempty Venn regions

Represent each bipartition by its larger side. These representatives form
an antichain, and any two of them miss a common point. Take their subsets
at the level of size n-r, then complement to use Erdős–Ko–Rado. Local
LYM ensures that taking subsets has preserved at least as many sets.
-/

namespace CrossingFamily

open Finset
open scoped FinsetFamily

variable {α : Type*} [DecidableEq α]

/-- Each of the four membership patterns occurs in the ground set S.
In applications X and Y are subsets of S. -/
def Crosses (S X Y : Finset α) : Prop :=
  (X ∩ Y).Nonempty ∧ (X \ Y).Nonempty ∧ (Y \ X).Nonempty ∧ (S \ (X ∪ Y)).Nonempty

section Shadows

variable {n : ℕ} {B : Finset (Finset (Fin n))}

/-- Above the middle, compressing an antichain down to level k cannot
decrease its size. The filter restricts to the part at or above that level. -/
private lemma upper_le_falling (ha : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))))
    {k : ℕ} (hkn : k ≤ n) (hk : n ≤ 2*k) :
    (B.filter (fun X => k ≤ X.card)).card ≤ (falling k B).card := by
  induction hkn using Nat.decreasingInduction with
  | self =>
    apply card_le_card
    intro X hX
    obtain ⟨hXB, hcard⟩ := mem_filter.mp hX
    have hu : X.card ≤ n := by simpa using X.card_le_univ
    exact mem_falling.mpr ⟨⟨X, hXB, Subset.rfl⟩, le_antisymm hu hcard⟩
  | of_succ k hkn ih =>
    have hs : (falling (k+1) B).card ≤ (shadow (falling (k+1) B)).card := by
      apply le_of_mul_le_mul_right _ (Nat.succ_pos k)
      have h := card_mul_le_card_shadow_mul (sized_falling (k+1) B)
      rw [Fintype.card_fin] at h
      exact h.trans (Nat.mul_le_mul_left _ (by omega))
    have hpart : B.filter (fun X => k ≤ X.card) ⊆
        B # k ∪ B.filter (fun X => k+1 ≤ X.card) := by
      intro X hX
      obtain ⟨hXB, hcard⟩ := mem_filter.mp hX
      rcases hcard.eq_or_lt with h | h
      · exact mem_union_left _ (mem_slice.mpr ⟨hXB, h.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hXB, h⟩)
    rw [← slice_union_shadow_falling_succ,
      card_union_of_disjoint (Finset.IsAntichain.disjoint_slice_shadow_falling ha)]
    exact (card_le_card hpart).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((ih (by omega)).trans hs) _))

/-- The complements of the level n-r subsets form an intersecting family
of r-sets, because shrinking sets preserves a common omitted point. -/
private lemma upper_bound (ha : IsAntichain (· ⊆ ·) (B : Set (Finset (Fin n))))
    {r : ℕ} (hr : r ≤ n/2) (hbig : ∀ X ∈ B, n-r ≤ X.card)
    (hmiss : ∀ X ∈ B, ∀ Y ∈ B, ∃ i, i ∉ X ∧ i ∉ Y) :
    B.card ≤ (n-1).choose (r-1) := by
  have hcard := upper_le_falling ha (show n-r ≤ n by omega) (by omega)
  rw [filter_true_of_mem hbig] at hcard
  let C := falling (n-r) B
  have hsize : (Cᶜˢ : Set (Finset (Fin n))).Sized r := by
    simpa only [C, Fintype.card_fin, Nat.sub_sub_self (by omega : r ≤ n)] using
      (sized_falling (n-r) B).compls
  have hinter : (Cᶜˢ : Set (Finset (Fin n))).Intersecting := by
    intro x hx y hy hd
    obtain ⟨⟨X, hX, hxX⟩, _⟩ := mem_falling.mp (mem_compls.mp (show x ∈ Cᶜˢ from hx))
    obtain ⟨⟨Y, hY, hyY⟩, _⟩ := mem_falling.mp (mem_compls.mp (show y ∈ Cᶜˢ from hy))
    obtain ⟨i, hiX, hiY⟩ := hmiss X hX Y hY
    have hix : i ∈ x := by
      by_contra h
      exact hiX (hxX (mem_compl.mpr h))
    have hiy : i ∈ y := by
      by_contra h
      exact hiY (hyY (mem_compl.mpr h))
    exact disjoint_left.mp hd hix hiy
  have hbound := erdos_ko_rado hinter hsize hr
  rw [card_compls] at hbound
  exact hcard.trans hbound

end Shadows

/-- Label S by the initial segment of the same cardinality so that the
ground type of the Boolean lattice used by Erdős–Ko–Rado is finite. -/
private noncomputable def row (S X : Finset α) : Finset (Fin S.card) :=
  univ.filter (fun i => (S.equivFin.symm i).val ∈ X)

private lemma card_row {S X : Finset α} (h : X ⊆ S) : (row S X).card = X.card := by
  refine card_bij (fun i _ => (S.equivFin.symm i).val) ?_ ?_ ?_
  · exact fun i hi => (mem_filter.mp hi).2
  · exact fun _ _ _ _ he => S.equivFin.symm.injective (Subtype.ext he)
  · intro x hx
    exact ⟨S.equivFin ⟨x, h hx⟩, by simp [row, hx], by simp⟩

private lemma crosses_row {S X Y : Finset α} (hx : X ⊆ S) (hy : Y ⊆ S)
    (h : Crosses S X Y) : Crosses univ (row S X) (row S Y) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩⟩ := h
  refine ⟨⟨S.equivFin ⟨i, hx (mem_inter.mp hi).1⟩, ?_⟩,
    ⟨S.equivFin ⟨j, hx (mem_sdiff.mp hj).1⟩, ?_⟩,
    ⟨S.equivFin ⟨k, hy (mem_sdiff.mp hk).1⟩, ?_⟩,
    ⟨S.equivFin ⟨l, (mem_sdiff.mp hl).1⟩, ?_⟩⟩
  · simpa [row] using hi
  · simpa [row] using hj
  · simpa [row] using hk
  · simpa [row] using (mem_sdiff.mp hl).2

private def orient {n : ℕ} (r : ℕ) (X : Finset (Fin n)) : Finset (Fin n) :=
  if X.card ≤ r then Xᶜ else X

private lemma orient_pair {n : ℕ} (r : ℕ) {X Y : Finset (Fin n)}
    (h : Crosses univ X Y) :
    ¬ orient r X ⊆ orient r Y ∧ ∃ i, i ∉ orient r X ∧ i ∉ orient r Y := by
  simp only [Crosses, Finset.Nonempty, mem_inter, mem_sdiff, mem_univ, mem_union,
    true_and, not_or] at h
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩, ⟨k, hk, hk'⟩, ⟨l, hl, hl'⟩⟩ := h
  unfold orient
  split_ifs <;> simp only [Finset.not_subset, mem_compl, not_not]
  · exact ⟨⟨k, hk', hk⟩, ⟨i, hi, hi'⟩⟩
  · exact ⟨⟨l, hl, hl'⟩, ⟨j, hj, hj'⟩⟩
  · exact ⟨⟨i, hi, hi'⟩, ⟨k, hk', hk⟩⟩
  · exact ⟨⟨j, hj, hj'⟩, ⟨l, hl, hl'⟩⟩

/-- A stronger bound when each bipartition has a side of size at most r. -/
theorem bound_of_sizes (S : Finset α) (A : Finset (Finset α)) (r : ℕ)
    (hr : 1 ≤ r) (hrn : r ≤ S.card/2)
    (hsub : ∀ X ∈ A, X ⊆ S)
    (hsize : ∀ X ∈ A, X.card ≤ r ∨ S.card-r ≤ X.card)
    (hcross : (A : Set (Finset α)).Pairwise (Crosses S)) :
    A.card ≤ (S.card-1).choose (r-1) := by
  by_cases hsmall : A.card ≤ 1
  · exact hsmall.trans (Nat.choose_pos (by omega))
  let F := fun X => orient r (row S X)
  have hpair : ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y →
      ¬ F X ⊆ F Y ∧ ∃ i, i ∉ F X ∧ i ∉ F Y :=
    fun X hX Y hY hne => orient_pair r
      (crosses_row (hsub X hX) (hsub Y hY) (hcross hX hY hne))
  have hinj : Set.InjOn F (A : Set (Finset α)) := by
    intro X hX Y hY he
    by_contra hne
    exact (hpair X hX Y hY hne).1 (by rw [he])
  rw [← card_image_of_injOn hinj]
  apply upper_bound _ hrn
  · intro X hX
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    unfold F orient
    have hs := hsize x hx
    rw [card_row (hsub x hx)]
    split
    · rw [card_compl, card_row (hsub x hx), Fintype.card_fin]
      omega
    · rw [card_row (hsub x hx)]
      omega
  · intro X hX Y hY
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    by_cases he : x = y
    · subst y
      obtain ⟨z, hz, hne⟩ := exists_mem_ne (lt_of_not_ge hsmall) x
      obtain ⟨i, hi, _⟩ := (hpair x hx z hz hne.symm).2
      exact ⟨i, hi, hi⟩
    · exact (hpair x hx y hy he).2
  · intro X hX Y hY hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hX
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hY
    exact (hpair x hx y hy (fun he => hne (congrArg F he))).1

end CrossingFamily

namespace CrystalOrbit

open Finset
variable {N a b c d : ℕ}

def Admissible (N a : ℕ) : Prop :=
  1 < a ∧ ∃ b, a ≤ b ∧ IntegralMean a b ∧ a*b = N

lemma prime_supports (ha : Admissible N a) (hc : Admissible N c) (hac : a < c) :
    CrossingFamily.Crosses N.primeFactors a.primeFactors c.primeFactors := by
  obtain ⟨ha,b,hab,h,hs⟩ := ha
  obtain ⟨_,d,hcd,h',ht⟩ := hc
  have hn : N ≠ 0 := hs ▸ (mul_ne_zero (by omega : a ≠ 0) (by omega : b ≠ 0))
  obtain ⟨ab,cd,ac,ad,bc,bd⟩ := crossing ha hac hcd h h' (hs.trans ht.symm)
  obtain ⟨p,hp,pa,pc⟩ := common ac
  obtain ⟨q,hq,qa,qd⟩ := common ad
  obtain ⟨r,hr,rb,rc⟩ := common bc
  obtain ⟨s,hs',sb,sd⟩ := common bd
  refine ⟨⟨p,mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pa,by omega⟩,
    Nat.mem_primeFactors.mpr ⟨hp,pc,by omega⟩⟩⟩,
    ⟨q,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,qa,by omega⟩,?_⟩⟩,
    ⟨r,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,rc,by omega⟩,?_⟩⟩,
    ⟨s,mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hs',sb.trans (hs ▸ dvd_mul_left b a),hn⟩,?_⟩⟩⟩
  · exact fun hx => separate cd hq (Nat.mem_primeFactors.mp hx).2.1 qd rfl
  · exact fun hx => separate ab hr (Nat.mem_primeFactors.mp hx).2.1 rb rfl
  · intro hx
    rcases mem_union.mp hx with hsa|hsc
    · exact separate ab hs' (Nat.mem_primeFactors.mp hsa).2.1 sb rfl
    · exact separate cd hs' (Nat.mem_primeFactors.mp hsc).2.1 sd rfl

lemma support_pair (ha : Admissible N a) (hc : Admissible N c) (hne : a ≠ c) :
    CrossingFamily.Crosses N.primeFactors a.primeFactors c.primeFactors := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact prime_supports ha hc h
  · obtain ⟨t,x,y,z⟩ := prime_supports hc ha h
    exact ⟨by rwa [inter_comm],y,x,by rwa [union_comm]⟩

lemma support_subset (ha : Admissible N a) : a.primeFactors ⊆ N.primeFactors := by
  obtain ⟨ha,b,hab,_,rfl⟩ := ha
  rw [Nat.primeFactors_mul (by omega : a ≠ 0) (by omega : b ≠ 0)]
  exact subset_union_left

theorem packing (N : ℕ) (A : Finset ℕ) (r : ℕ) (hr : 1 ≤ r)
    (hrn : r ≤ N.primeFactors.card / 2)
    (hA : ∀ a ∈ A, Admissible N a)
    (hsize : ∀ a ∈ A, a.primeFactors.card ≤ r ∨ N.primeFactors.card-r ≤ a.primeFactors.card) :
    A.card ≤ (N.primeFactors.card-1).choose (r-1) := by
  have inj : Set.InjOn Nat.primeFactors (A : Set ℕ) := by
    intro a ha b hb e
    by_contra ne
    obtain ⟨p,hp⟩ := (support_pair (hA a ha) (hA b hb) ne).2.1
    rw [e,sdiff_self] at hp
    exact notMem_empty _ hp
  rw [← card_image_of_injOn inj]
  apply CrossingFamily.bound_of_sizes N.primeFactors (A.image Nat.primeFactors) r hr hrn
  · intro X hx
    obtain ⟨x,haX,rfl⟩ := mem_image.mp hx
    exact support_subset (hA _ haX)
  · intro X hx
    obtain ⟨x,haX,rfl⟩ := mem_image.mp hx
    exact hsize _ haX
  · intro X hx Y hy hne
    obtain ⟨x,haX,rfl⟩ := mem_image.mp hx
    obtain ⟨y,haY,rfl⟩ := mem_image.mp hy
    exact support_pair (hA _ haX) (hA _ haY) (fun e => hne (congrArg Nat.primeFactors e))

end CrystalOrbit

theorem Conjectures.ArxivProblems.CrystalSupportBound : (by
  classical
  exact
    ∀ (N : ℕ) (A : Finset ℕ),
      let w := N.primeFactors.card
      let valid := fun a b : ℕ => 1 < a ∧ a ≤ b ∧ a*b = N ∧
        2*(a+1)*(b+1) ∣ (a+b)^2 + (a*b+1)^2
      (∀ a ∈ A, ∃ b, valid a b) →
      (∀ a ∈ A, ∀ b, valid a b → a.Coprime b) ∧
      (∀ a ∈ A, ∀ c ∈ A, a < c → ∀ b d, valid a b → valid c d →
        ¬ a.Coprime c ∧ ¬ a.Coprime d ∧ ¬ b.Coprime c ∧ ¬ b.Coprime d) ∧
      ∀ r : ℕ, 1 ≤ r → 2*r ≤ w →
        (∀ a ∈ A, a.primeFactors.card ≤ r ∨ w ≤ a.primeFactors.card+r) →
        A.card ≤ (w-1).choose (r-1)) := by
  intro N A w valid h
  constructor
  · intro a _ b hab
    obtain ⟨hao,hbo⟩ := CrystalOrbit.integral_odd hab.2.2.2
    obtain ⟨k,hk⟩ := (CrystalOrbit.integral_iff hao).mp hab.2.2.2
    simpa using Int.isCoprime_iff_nat_coprime.mp
      (CrystalOrbit.coprime (Int.ofNat_lt.mpr hab.1) (Int.ofNat_le.mpr hab.2.1)
        ((Int.odd_natCast a).mpr hao) ((Int.odd_natCast b).mpr hbo) hk)
  constructor
  · intro a ha c hc hac b d hab hcd
    exact (CrystalOrbit.crossing hab.1 hac hcd.2.1 hab.2.2.2 hcd.2.2.2
      (hab.2.2.1.trans hcd.2.2.1.symm)).2.2
  · intro r hr hwr hw
    refine CrystalOrbit.packing N A r hr (by unfold w at hwr; omega) ?_ ?_
    · intro a ha
      obtain ⟨b,hb⟩ := h a ha
      exact ⟨hb.1,b,hb.2.1,hb.2.2.2,hb.2.2.1⟩
    · intro a ha
      specialize hw a ha
      unfold w at hw
      omega
