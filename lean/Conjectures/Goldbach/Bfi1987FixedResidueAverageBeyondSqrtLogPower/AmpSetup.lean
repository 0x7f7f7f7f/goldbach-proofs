import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFour
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 03d13468acce76381a1b53d26b7c9a3f2d86f605
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.BalancedScale -/
section
/-! # The balanced ranges, dyadic intervals and uniform elementary losses -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def balanced (Y x M : ℝ) := Y/x^5 ≤ M ∧ M ≤ Y*x^5

def dyad (M : ℝ) := Ioc ⌊M⌋ ⌊2*M⌋

variable {x Y M : ℝ} {a m : ℤ}

theorem mem_dyad : m ∈ dyad M ↔ M < (m:ℝ) ∧ (m:ℝ) ≤ 2*M := by
  rw [dyad,mem_Ioc,Int.floor_lt,Int.le_floor]

structure Setting where
  a : ℤ
  Y : ℝ
  x : ℝ
  M : ℝ
  N : ℝ
  Q : ℝ
  ne : a ≠ 0
  small : |(a:ℝ)| ≤ x
  base : 2^30 ≤ x
  room : x^1000000 ≤ Y
  scale : FreeNumerator.Scale Y x
  mRange : balanced Y x M
  nRange : balanced Y x N
  qRange : balanced Y x Q

namespace Setting
variable (w : Setting)

def L := (w.x^32)^32
theorem L_spec : w.L = w.x^1024 := by rw [L,← pow_mul]
def H := w.x^90
def upper := w.Y*w.x^6
def lower := w.Y/w.x^5

theorem xp : 0 < w.x := w.scale.pos
theorem yp : 0 < w.Y := w.scale.xpos

theorem xone : 1 ≤ w.x := w.scale.one
theorem yone : 1 ≤ w.Y := w.scale.xone
theorem two : 2 ≤ w.x := by linarith [w.base]
theorem big : 1000000 ≤ w.x := by linarith [w.base]
theorem mono {n k : ℕ} (h : n ≤ k) : w.x^n ≤ w.x^k := pow_le_pow_right₀ w.xone h
theorem fits {n : ℕ} (h : n ≤ 1000000) : w.x^n ≤ w.Y := (w.mono h).trans w.room
theorem xy : w.x ≤ w.Y := by simpa using w.fits (n := 1) (by decide)
theorem xpow {n : ℕ} (h : 0 < n) : w.x ≤ w.x^n := le_self_pow₀ w.xone h.ne'
set_option maxRecDepth 6500 in
theorem Hpos : 0 < w.H := pow_pos w.xp 90
set_option maxRecDepth 6500 in
theorem Lpos : 0 < w.L := pow_pos (pow_pos w.xp 32) 32
theorem Hle : w.H ≤ w.L := by rw [L_spec]; exact w.mono (by decide)
theorem HL : 1 ≤ w.H := one_le_pow₀ w.xone
theorem Lle : w.L ≤ w.Y := by rw [L_spec]; exact w.fits (by decide)
theorem xL : w.x ≤ w.L := by rw [L_spec]; exact w.xpow (by decide)

theorem lower_pos : 0 < w.lower := div_pos w.yp (pow_pos w.xp _)
theorem upper_pos : 0 < w.upper := mul_pos w.yp (pow_pos w.xp _)
theorem lower_le {n : ℕ} (hn : n+5 ≤ 1000000) : w.x^n ≤ w.lower := by
  rw [lower,le_div_iff₀ (pow_pos w.xp _),← pow_add];exact w.fits hn

theorem down (hm : balanced w.Y w.x M) : w.lower ≤ M := hm.1
theorem up (hm : balanced w.Y w.x M) : 2*M ≤ w.upper := calc
  _ ≤ w.x*(w.Y*w.x^5) := mul_le_mul w.two hm.2 (w.lower_pos.le.trans hm.1) w.xp.le
  _ = _ := by unfold upper; ring

theorem bounds (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) :
    w.lower < (m:ℝ) ∧ (m:ℝ) ≤ w.upper :=
  ⟨hb.1.trans_lt (mem_dyad.mp hm).1,(mem_dyad.mp hm).2.trans (w.up hb)⟩

theorem positive (hb : balanced w.Y w.x M) (hm : m ∈ dyad M) : 0 < m := by
  exact_mod_cast w.lower_pos.trans (w.bounds hb hm).1

theorem box_card (hb : balanced w.Y w.x M) :
    ((dyad M).card:ℝ) ≤ w.upper := by
  have hp := w.lower_pos.trans_le hb.1
  have hl := Int.floor_nonneg.mpr hp.le
  have hu := Int.floor_mono (by linarith : M ≤ 2*M)
  rw [dyad,Int.card_Ioc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  exact (sub_le_self _ (by exact_mod_cast hl : (0:ℝ) ≤ ⌊M⌋)).trans ((Int.floor_le _).trans (w.up hb))

theorem tau {z : ℤ} (hz : |(z:ℝ)| ≤ w.Y^256) :
    ((FreeNumerator.signs z).card:ℝ) ≤ w.x^2 := by
  have h : (z.natAbs:ℝ) ≤ w.Y^256 := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs];exact hz
  exact (FreeNumerator.card_signs (w.scale.tau h)).trans (by rw [sq];exact mul_le_mul_of_nonneg_right w.two w.xp.le)

end Setting

end Amplification

end
end
end Complements
end

/- KloostermanComplements.AuxiliaryPrimes -/
section
/-! # A common interval of amplifying primes for all inputs -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

namespace Setting
variable (w : Setting) {p : ℤ}

def pool : Finset ℤ := (FreeNumerator.Amp.pool w.L).image (fun n : ℕ => (n:ℤ))

set_option maxRecDepth 6500 in
theorem pool_prime (hp : p ∈ w.pool) : Prime p ∧ w.L < (p:ℝ) ∧ (p:ℝ) ≤ 64*w.L := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  have ha := FreeNumerator.Amp.pool_amp (w.xone.trans w.xL) (le_refl w.L)
  rw [Int.cast_natCast,Nat.prime_iff_prime_int.symm]
  exact ⟨ha.prime i hi,ha.large i hi,ha.small i hi⟩

set_option maxRecDepth 6500 in
theorem pool_pos (hp : p ∈ w.pool) : 0 < p := by
  exact_mod_cast w.Lpos.trans (w.pool_prime hp).2.1

set_option maxRecDepth 6500 in
theorem pool_large (hp : p ∈ w.pool) : w.x < (p:ℝ) :=
  w.xL.trans_lt (w.pool_prime hp).2.1

set_option maxRecDepth 6500 in
theorem pool_short (hp : p ∈ w.pool) : (p:ℝ) ≤ w.x*w.L :=
  (w.pool_prime hp).2.2.trans
    (mul_le_mul_of_nonneg_right (by linarith [w.big]) w.Lpos.le)

set_option maxRecDepth 6500 in
theorem pool_size : (w.pool.card:ℝ) ≤ w.x*w.L := by
  have hc : w.pool ⊆ Ioc (0:ℤ) ⌊w.x*w.L⌋ :=
    fun p hp => mem_Ioc.mpr ⟨w.pool_pos hp,Int.le_floor.mpr (w.pool_short hp)⟩
  refine (Nat.cast_le.mpr (card_le_card hc)).trans ?_
  have h := Int.floor_nonneg.mpr (mul_nonneg w.xp.le w.Lpos.le)
  rw [Int.card_Ioc,sub_zero,← Int.cast_natCast,Int.toNat_of_nonneg h]
  exact Int.floor_le _

set_option maxRecDepth 6500 in
theorem pool_enough : w.L ≤ (w.pool.card:ℝ)*w.x := by
  have he : w.pool.card = (FreeNumerator.Amp.pool w.L).card :=
    card_image_of_injective _ Int.ofNat_injective
  rw [he]
  have hp : 64 ≤ w.L := le_trans (by linarith [w.big]) w.xL
  have hh := FreeNumerator.Amp.pool_card hp
  exact le_trans (by linarith : w.L ≤ 4*w.L) <| hh.trans
    (mul_le_mul_of_nonneg_left ((Real.log_le_log w.Lpos w.Lle).trans w.scale.log)
      (by positivity))

theorem pool_not_a (hp : p ∈ w.pool) : ¬ p ∣ w.a := by
  intro hd
  have hb : (p:ℝ) ≤ |(w.a:ℝ)| := by
    exact_mod_cast Int.le_of_dvd (abs_pos.mpr w.ne) (by
      rcases le_total 0 w.a with h|h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; exact dvd_neg.mpr hd)
  exact (w.pool_large hp).not_ge (hb.trans w.small)

end Setting

end Amplification

end
end
end Complements
end

/- KloostermanComplements.DirectLifts -/
section
/-! # Direct lifts with both original moduli retained -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {a q Q p p' l r r' n n' m m' t t' b b' k k' D : ℤ}

theorem coprime_on_support (h : IsCoprime q a) (he : q ∣ m*n-a) :
    IsCoprime q m ∧ IsCoprime q n := by
  obtain ⟨z,hz⟩ := he
  have H := h.add_mul_right_right z
  rw [mul_comm z,← hz,add_sub_cancel] at H
  exact IsCoprime.mul_right_iff.mp H

/-- The extra factor r in the definition of k clears the common part
of the two moduli. Neither modulus has to be divided by their gcd. -/
def second (a q p r n m : ℤ) := p*m - r*((m*n-a)/q)

def slope (Q p r b t : ℤ) := r*(p*t-b)/Q

theorem second_eq (he : r*n = q*p - Q*l) (hm : q ∣ m*n-a) :
    q * second a q p r n m = Q*l*m + a*r := by
  have ht := Int.mul_ediv_cancel' hm
  unfold second
  linear_combination -r * ht - m * he

theorem quotient_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r) :
    r*(m*n-a) = q*(p*m-b) := by
  linear_combination m * he + hb

theorem cleared (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (ht : Q ∣ t*n-a) (hQ : IsCoprime Q a) : Q ∣ r*(p*t-b) := by
  have hn := (coprime_on_support hQ ht).2
  obtain ⟨u,hu⟩ := ht
  have hd : q*(p*t-b) = Q*(r*u + l*(t-m)) := by linear_combination r*hu - t*he - hb
  apply hn.dvd_of_dvd_mul_left
  exact ⟨p*(r*u + l*(t-m)) - l*(p*t-b),by linear_combination (p*t-b)*he + p*hd⟩

theorem slope_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (ht : Q ∣ t*n-a) (hQ : IsCoprime Q a) :
    r*(p*t-b) = Q * slope Q p r b t :=
  (Int.mul_ediv_cancel' (cleared he hb ht hQ)).symm

theorem cleared_eq (he : r*n = q*p - Q*l) (hb : q*b = Q*l*m + a*r)
    (hk : r*(p*t-b) = Q*k) :
    r^2*(t*n-a) = Q*(q*k + r*l*(m-t)) := by
  linear_combination r*t*he + r*hb + q*hk

theorem left_test (hq : q ≠ 0) (hr : r ≠ 0) (he : r*n = q*p - Q*l)
    (hb : q*b = Q*l*m + a*r) :
    q ∣ m*n-a ↔ r ∣ p*m-b := by
  rw [← mul_dvd_mul_iff_left hr,quotient_eq he hb,mul_comm r q,mul_dvd_mul_iff_left hq]

theorem right_test (hQ : Q ≠ 0) (hr : r ≠ 0) (he : r*n = q*p - Q*l)
    (hb : q*b = Q*l*m + a*r) (hk : r*(p*t-b) = Q*k) :
    Q ∣ t*n-a ↔ r^2 ∣ q*k + r*l*(m-t) := by
  rw [← mul_dvd_mul_iff_left (pow_ne_zero 2 hr),cleared_eq he hb hk,
    mul_comm (r^2) Q,mul_dvd_mul_iff_left hQ]

theorem unique_second (hq : q ≠ 0) (he : r*n = q*p - Q*l) (hm : q ∣ m*n-a)
    (hb : q*b = Q*l*m + a*r) : second a q p r n m = b :=
  mul_left_cancel₀ hq ((second_eq he hm).trans hb.symm)

theorem unique_slope (hQ : Q ≠ 0) (hk : r*(p*t-b) = Q*k) : slope Q p r b t = k := by
  rw [slope,hk,Int.mul_ediv_cancel_left _ hQ]

end Amplification

end
end
end Complements
end

/- KloostermanComplements.DirectMinor -/
section
/-! # The determinant of the actual columns recovers both moduli -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {a q Q p p' l r r' n n' m m' t t' b b' k k' D : ℤ}

def delta (m m' b b' : ℤ) := m*b' - m'*b

theorem recover (hb : q*b = Q*l*m + a*r) (hb' : q*b' = Q*l*m' + a*r') :
    delta m m' b b'*q = a*(r'*m-r*m') ∧
    delta m m' b b'*l*Q = a*(r'*b-r*b') := by
  unfold delta
  constructor
  · linear_combination m*hb' - m'*hb
  · linear_combination b*hb' - b'*hb

theorem recover_iff (hd : delta m m' b b' ≠ 0) :
    (q*b = Q*l*m + a*r ∧ q*b' = Q*l*m' + a*r') ↔
    delta m m' b b'*q = a*(r'*m-r*m') ∧
    delta m m' b b'*l*Q = a*(r'*b-r*b') := by
  refine ⟨fun h => recover h.1 h.2,?_⟩
  rintro ⟨hq,hQ⟩
  constructor
  · apply mul_left_cancel₀ hd
    unfold delta at *
    linear_combination b*hq - m*hQ
  · apply mul_left_cancel₀ hd
    unfold delta at *
    linear_combination b'*hq - m'*hQ

def firstRow (a D l r r' k : ℤ) : Point := (r*l*D + k*a*r',-k*a*r)

def lastRow (a D l r r' k' : ℤ) : Point := (k'*a*r',r'*l*D-k'*a*r)

theorem rows_eval (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    dot (firstRow a D l r r' k) (b,b') = r*p*l*D*t ∧
    dot (lastRow a D l r r' k') (b,b') = r'*p'*l*D*t' := by
  simp only [firstRow,lastRow,dot]
  constructor
  · linear_combination -k*hQ - l*D*hk
  · linear_combination -k'*hQ - l*D*hk'

theorem rows_det (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    Q*det (firstRow a D l r r' k) (lastRow a D l r r' k') =
      -a*l*D*r*r'*(r*p'*t' - r'*p*t) := by
  simp only [firstRow,lastRow,det]
  linear_combination l*D*r*r'*hQ + a*l*D*r^2*hk' - a*l*D*r'^2*hk

theorem rows_independent (ha : a ≠ 0) (hl : l ≠ 0) (hd : D ≠ 0)
    (hr : r ≠ 0) (hr' : r' ≠ 0) (hq : Q ≠ 0) (hQ : D*l*Q = a*(r'*b-r*b'))
    (hk : r*(p*t-b) = Q*k) (hk' : r'*(p'*t'-b') = Q*k') :
    det (firstRow a D l r r' k) (lastRow a D l r r' k') ≠ 0 ↔
    r*p'*t' ≠ r'*p*t := by
  have he := rows_det hQ hk hk'
  have hn := congrArg (· ≠ (0:ℤ)) he
  simpa [hq,ha,hl,hd,hr,hr',sub_eq_zero] using hn

theorem factor_small (hp : Prime p) (hpa : ¬ p ∣ a) (hpr : ¬ p ∣ r)
    (hk : r*(p*t-b) = Q*k) {A : Point} (he : dot (firstRow a D l r r' k) (b,b') = r*p*l*D*t)
    (hA : det A (firstRow a D l r r' k) = 0) :
    p ∣ b * dot A (b,b') := by
  by_cases hx : p ∣ dot A (b,b')
  · exact dvd_mul_of_dvd_right hx _
  have hid : (firstRow a D l r r' k).2 * dot A (b,b') =
      A.2 * (r*p*l*D*t) := by
    rw [← he]
    simp only [dot,det] at hA ⊢
    linear_combination b*hA
  have hd : p ∣ (firstRow a D l r r' k).2 * dot A (b,b') := by
    rw [hid]
    exact ⟨A.2*r*l*D*t,by ring⟩
  have h₀ : p ∣ -k*a*r := (hp.dvd_or_dvd hd).resolve_right hx
  have h₁ := (hp.dvd_or_dvd ((hp.dvd_or_dvd h₀).resolve_right hpr)).resolve_right hpa
  have h₂ : p ∣ r*(p*t-b) := hk.symm ▸ dvd_mul_of_dvd_right (dvd_neg.mp h₁) Q
  have h₃ := (hp.dvd_or_dvd h₂).resolve_left hpr
  exact dvd_mul_of_dvd_left ((dvd_sub_right (dvd_mul_right p t)).mp h₃) _

end Amplification

end
end
end Complements
end
