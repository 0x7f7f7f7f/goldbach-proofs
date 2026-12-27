import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFinite
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneFrame
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneShift
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.AvoidPrime -/
section
/-! # An auxiliary prime avoiding an integer of polynomial size -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

theorem bertrand (X : ℝ) (hx : 1 ≤ X) :
    ∃ p : ℕ, p.Prime ∧ X < (p:ℝ) ∧ (p:ℝ) ≤ 2*X := by
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊X⌋₊
    (Nat.floor_pos.mpr hx).ne'
  have hn : 0 ≤ X := by linarith
  have he : (p:ℝ) ≤ 2*⌊X⌋₊ := by exact_mod_cast h₂
  exact ⟨p,hp,(Nat.floor_lt hn).mp h₁,by linarith [Nat.floor_le hn]⟩

/-- At each obstructed step the remaining integer loses a factor larger than X. -/
theorem avoiding (m : ℕ) {X : ℝ} (hx : 1 ≤ X) {z : ℤ} (hz : z ≠ 0)
    (h : |(z:ℝ)| < X^m) :
    ∃ p : ℕ, p.Prime ∧ X < (p:ℝ) ∧ (p:ℝ) ≤ 2^m*X ∧ ¬ (p:ℤ) ∣ z := by
  induction m generalizing X z with
  | zero =>
    rw [pow_zero] at h
    exact (h.not_ge (by exact_mod_cast Int.one_le_abs hz)).elim
  | succ m ih =>
    obtain ⟨p,hp,h₁,h₂⟩ := bertrand X hx
    by_cases hd : (p:ℤ) ∣ z
    · obtain ⟨y,rfl⟩ := hd
      have hy : y ≠ 0 := right_ne_zero_of_mul hz
      have hp₁ := hx.trans h₁.le
      have hp₀ : (0:ℝ) < p := by linarith
      rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hp₀] at h
      have hh : |(y:ℝ)| < (p:ℝ)^m := by
        apply lt_of_mul_lt_mul_left _ hp₀.le
        rw [← pow_succ']
        exact h.trans_le (pow_le_pow_left₀ (by linarith) h₁.le _)
      obtain ⟨q,hq,hl,hu,hn⟩ := ih hp₁ hy hh
      refine ⟨q,hq,h₁.trans hl,?_,?_⟩
      · rw [pow_succ,mul_assoc]
        exact hu.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
      · intro H
        have hqp := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd H).resolve_right hn
        have hyp := Nat.le_of_dvd hp.pos (Int.natCast_dvd_natCast.mp hqp)
        exact hl.not_ge (Nat.cast_le.mpr hyp)
    refine ⟨p,hp,h₁,h₂.trans ?_,hd⟩
    rw [pow_succ,mul_assoc]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))

end Plane

end
end
end Complements
end

/- KloostermanComplements.Scales -/
section
/-! # Conditions on the exponents and the selection of the auxiliary prime -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

/-- The box has radius at most twice Y^(1+h) and separation at least
Y^(1-h). The auxiliary prime is of order Y^a. -/
structure Scales (r : ℕ) where
  a : ℝ
  b : ℝ
  h : ℝ
  w : ℝ
  n : ℕ
  σ : ℝ
  κ : ℝ
  alo : 1/3 ≤ a
  ahi : a ≤ 1/2
  period : b ≤ a
  width : 0 ≤ h
  step : 0 ≤ w
  saving : 0 < σ
  phase : σ+2*w+4*h ≤ κ
  shift : b+1/12+2*a+a*invOrder r ≤ 1+h
  separated : 2*w+2*h+σ ≤ a*invOrder r/2
  aligned : w+5*(w*n)+2*h+σ ≤ a/2
  short : 2*h+σ ≤ 2*(w*n)

variable {r p d : ℕ} {Y : ℝ}

theorem invOrder_le (hr : 0 < r) : invOrder r ≤ 1/4 := by
  have H := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hr
  rw [invOrder,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by simpa using H)

namespace Scales
variable (E : Scales r)

def outer (Y : ℝ) := 2*Y^(1+E.h)
def separation (Y : ℝ) := Y^(1-E.h)
def ratio (Y : ℝ) := Y^E.w

theorem k_pos : 0 < E.κ := by linarith [E.phase,E.saving,E.width,E.step]

theorem blocked : 2*E.h+E.σ ≤ E.a := by
  have he := mul_nonneg E.step (Nat.cast_nonneg E.n)
  linarith [E.aligned,E.step,E.alo]

theorem outer_large (hy : 1 ≤ Y) : Y ≤ E.outer Y := by
  have he : Y ≤ Y^(1+E.h) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hy (show 1 ≤ 1+E.h by linarith [E.width])
  unfold outer
  linarith

theorem ratio_large (hy : 1 ≤ Y) : 1 ≤ E.ratio Y :=
  Real.one_le_rpow hy E.step

theorem choose {z : ℤ} (hy : 1 < Y) (hz : z ≠ 0) (hk : |(z:ℝ)| ≤ Y^(2-E.κ)) :
    ∃ p : ℕ, p.Prime ∧ Y^E.a < (p:ℝ) ∧ (p:ℝ) ≤ 64*Y^E.a ∧ ((z:ZMod p) ≠ 0) := by
  have h : |(z:ℝ)| < (Y^E.a)^6 := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    refine hk.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hy ?_)
    push_cast
    linarith [E.alo,E.k_pos]
  obtain ⟨p,hp,h₁,h₂,hn⟩ := avoiding 6
    (Real.one_le_rpow hy.le (by linarith [E.alo] : 0 ≤ E.a)) hz h
  exact ⟨p,hp,h₁,by norm_num at h₂; exact h₂,mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn⟩

theorem large_mod [NeZero d] (hy : 1 ≤ Y) (hp : Y^E.a < (p:ℝ))
    (hd : (d:ℝ) ≤ Y^E.b) : (d:ZMod p) ≠ 0 := by
  have he := (hd.trans (Real.rpow_le_rpow_of_exponent_le hy E.period)).trans_lt hp
  exact fun g => he.not_ge (Nat.cast_le.mpr
    (Nat.le_of_dvd (NeZero.pos d) ((ZMod.natCast_eq_zero_iff _ _).mp g)))

theorem large_box (hy : 4096 ≤ Y) (hp : (p:ℝ) ≤ 64*Y^E.a) :
    (p:ℝ) ≤ E.outer Y := by
  have hy' : 1 ≤ Y := by linarith
  have hs : 64 ≤ √Y := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have he : Y^E.a ≤ √Y := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hy' E.ahi
  exact (hp.trans (mul_le_mul hs he (by positivity) (Real.sqrt_nonneg _))).trans
    ((Real.mul_self_sqrt (by linarith : 0 ≤ Y)).le.trans (E.outer_large hy'))

end Scales

end Plane

end
end
end Complements
end

/- KloostermanComplements.ScaleCross -/
section
/-! # The field and boundary terms at a power sized prime -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

def factorCost (r : ℕ) := (6*2^r:ℝ) ^ invOrder r

def baseCost (r : ℕ) := √(9*factorCost r + 49152*r)

def savingFactor (Y : ℝ) := baseCost r * Y^(-(E.a*invOrder r/2))

theorem base_nonneg (r : ℕ) : 0 ≤ baseCost r := Real.sqrt_nonneg _

theorem saving_nonneg (hy : 0 ≤ Y) : 0 ≤ E.savingFactor Y :=
  mul_nonneg (base_nonneg r) (Real.rpow_nonneg hy _)

theorem field_bound (hy : 1 ≤ Y) (hp : Y^E.a ≤ (p:ℝ)) :
    cubeBound p r ≤ factorCost r * Y^(-(E.a*invOrder r)) := by
  have hy' : 0 < Y := by linarith
  rw [cubeBound_eq, factorCost,← mul_neg,Real.rpow_mul hy'.le]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hp (neg_nonpos.mpr (invOrder_pos r).le))
    (by positivity)

theorem edge_bound (hy : 1 ≤ Y) (hp : (p:ℝ) ≤ 64*Y^E.a) (hd : (d:ℝ) ≤ Y^E.b) :
    24*r*d*Y^(1/12:ℝ)*(p:ℝ)^2/E.outer Y ≤ 49152*r*Y^(-(E.a*invOrder r)) := by
  have hy' : 0 < Y := by linarith
  unfold outer
  calc
    _ ≤ 24*r*Y^E.b*Y^(1/12:ℝ)*(64*Y^E.a)^2/(2*Y^(1+E.h)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
          (by positivity)) (by positivity)) (pow_le_pow_left₀ (by positivity) hp _)
            (by positivity) (by positivity)) (by positivity)
    _ = 49152*r * Y^(E.b+1/12+E.a*2-(1+E.h)) := by
      rw [Real.rpow_sub hy',Real.rpow_add hy' (E.b+1/12),Real.rpow_add hy' E.b,
        Real.rpow_mul hy'.le,Real.rpow_two]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.shift])) (by positivity)

theorem saving_ok (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) (hu : (p:ℝ) ≤ 64*Y^E.a)
    (hd : (d:ℝ) ≤ Y^E.b) :
    9*cubeBound p r + 24*r*d*Y^(1/12:ℝ)*(p:ℝ)^2/E.outer Y ≤ E.savingFactor Y ^ 2 := by
  have hy' : 0 < Y := by linarith
  have hc : 0 ≤ factorCost r := by unfold factorCost; positivity
  refine (add_le_add (mul_le_mul_of_nonneg_left (E.field_bound hy hl) (by norm_num : (0:ℝ) ≤ 9))
    (E.edge_bound hy hu hd)).trans_eq ?_
  rw [savingFactor,mul_pow,baseCost,Real.sq_sqrt (by positivity),← Real.rpow_mul_natCast hy'.le]
  push_cast
  rw [show -(E.a*invOrder r/2)*2 = -(E.a*invOrder r) by ring]
  ring

end Scales

end Plane

end
end
end Complements
end

/- KloostermanComplements.ScaleTerms -/
section
/-! # The powers of Y in the four contributions -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

theorem power₂ (hy : 0 ≤ Y) (a : ℝ) :
    Y^(a*2) = (Y^a)^2 := by rw [Real.rpow_mul hy,Real.rpow_two]

theorem power₅ (hy : 0 ≤ Y) (a : ℝ) :
    Y^(a*5) = (Y^a)^5 := by
  simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast hy a 5

theorem error_power (hy : 1 ≤ Y) {K : ℝ} (hk : K ≤ Y^(2-E.κ)) :
    20736*π*K*(E.ratio Y)^2*(E.outer Y)^2/(E.separation Y)^2 ≤
      82944*π*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  unfold outer ratio separation
  calc
    _ ≤ 20736*π*Y^(2-E.κ)*(Y^E.w)^2*(2*Y^(1+E.h))^2/(Y^(1-E.h))^2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk (by positivity)) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _)
    _ = 82944*π*Y^((2-E.κ)+E.w*2+(1+E.h)*2-(1-E.h)*2) := by
      rw [Real.rpow_sub h _ ((1-E.h)*2),Real.rpow_add h (_+E.w*2),Real.rpow_add h (2-E.κ),
        power₂ h.le,power₂ h.le,power₂ h.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.phase])) (by positivity)

theorem aligned_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) :
    parallelTerm p (E.ratio Y) ((E.ratio Y)^E.n) (E.outer Y) ≤ 995328*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  unfold parallelTerm ratio outer
  calc
    _ ≤ 248832*Y^E.w*((Y^E.w)^E.n)^5*(2*Y^(1+E.h))^2/√(Y^E.a) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_sqrt hl)
    _ = 995328*Y^(E.w+(E.w*E.n)*5+(1+E.h)*2-E.a*(1/2)) := by
      rw [Real.rpow_sub h,Real.rpow_add h (E.w+_), Real.rpow_add h E.w,
        power₅ h.le,Real.rpow_mul_natCast h.le,power₂ h.le,Real.sqrt_eq_rpow,
        Real.rpow_mul h.le E.a]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.aligned])) (by norm_num)

theorem independent_power (hy : 1 ≤ Y) :
    nonparallelTerm (E.ratio Y) (E.outer Y) (E.savingFactor Y) ≤
      1728 * baseCost r * Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hc := base_nonneg r
  calc
    _ = 1728 * baseCost r * Y^(E.w*2+(1+E.h)*2+(-(E.a*invOrder r/2))) := by
      unfold nonparallelTerm ratio outer savingFactor
      rw [Real.rpow_add h (E.w*2+_),Real.rpow_add h (E.w*2),power₂ h.le,power₂ h.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.separated])) (by positivity)

theorem omitting_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) :
    (r + 9*p/((E.ratio Y)^E.n)^2)*(36*(E.outer Y)^2/p) ≤ (144*r+1296)*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hp := (Real.rpow_pos_of_pos h E.a).trans_le hl
  have hu : 0 < E.ratio Y := by unfold ratio; positivity
  have h₁ : 144*r*(Y^(1+E.h))^2/p ≤ 144*r*Y^(2-E.σ) := by
    calc
      _ ≤ 144*r*(Y^(1+E.h))^2/Y^E.a :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = 144*r*Y^((1+E.h)*2-E.a) := by
        rw [Real.rpow_sub h,power₂ h.le,mul_div_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.blocked])) (by positivity)
  have h₂ : 1296*(Y^(1+E.h))^2/((E.ratio Y)^E.n)^2 ≤ 1296*Y^(2-E.σ) := by
    calc
      _ = 1296*Y^((1+E.h)*2-(E.w*E.n)*2) := by
        rw [Real.rpow_sub h,power₂ h.le,power₂ h.le,Real.rpow_mul_natCast h.le,
          mul_div_assoc,ratio]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.short])) (by norm_num)
  rw [add_mul (144*(r:ℝ))]
  refine le_trans (le_of_eq ?_) (add_le_add h₁ h₂)
  unfold outer
  field_simp
  ring

def constant (n r : ℕ) :=
  ((n:ℝ)+1) * (82944*π + (995328 + 1728 * baseCost r)) + (144*r+1296)

theorem constant_pos (n r : ℕ) : 0 < constant n r := by
  have h := base_nonneg r
  unfold constant
  positivity

theorem envelope_power (hy : 1 ≤ Y) (hl : Y^E.a ≤ (p:ℝ)) {K : ℝ} (hk : K ≤ Y^(2-E.κ)) :
    Data.envelope p r E.n (E.ratio Y) (E.outer Y) (E.separation Y)
      (E.savingFactor Y) K ≤ constant E.n r * Y^(2-E.σ) := by
  unfold Data.envelope
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (E.error_power hy hk) (add_le_add (E.aligned_power hy hl)
      (E.independent_power hy))) (by positivity : 0 ≤ (E.n:ℝ)+1))
      (E.omitting_power hy hl)).trans_eq ?_
  unfold constant
  ring

end Scales

end Plane

end
end
end Complements
end

/- KloostermanComplements.ScaledBound -/
section
/-! # Uniform power saving for every admissible family of scales -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {r p d : ℕ} {Y : ℝ}

namespace Scales
variable (E : Scales r)

variable [NeZero d] {s : Finset Point}

theorem large (F : Data d r) (hr : 0 < r)
    (hy : 4096 ≤ Y) (hd : (d:ℝ) ≤ Y^E.b)
    (hk : F.k*F.D ≠ 0) (hk' : |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-E.κ))
    (hu : ∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (hs : Filled s) (hS : s ⊆ square (E.outer Y))
    (ho : ∀ v ∈ visible s, Observed (E.separation Y) (F.o v) v) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ constant E.n r * Y^(2-E.σ) := by
  have hh : 1 < Y := by linarith
  obtain ⟨p,hp,hl,hb,hn⟩ := E.choose hh hk hk'
  let : Fact p.Prime := ⟨hp⟩
  have hu' := (Real.rpow_le_rpow_of_exponent_le hh.le
    (by linarith [E.alo] : 1/12 ≤ E.a)).trans_lt hl
  have ht : 0 < E.separation Y := by unfold separation; positivity
  exact (F.finite_complement hr (E.large_mod hh.le hl hd) hn hs (E.large_box hy hb)
    hu hu' h₀ ht ho hS (E.saving_nonneg (by linarith : 0 ≤ Y))
    (E.saving_ok hh.le hl.le hb hd) (E.ratio_large hh.le) E.n).trans
      (E.envelope_power hh.le hl.le hk')

omit [NeZero d] in
theorem small_box (F : Data d r) (hy : 1 ≤ Y) (hy' : Y ≤ 4096)
    (hS : s ⊆ square (E.outer Y)) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ 147456*Y^(2-E.σ) := by
  have h : 0 < Y := by linarith
  have hc : (visible s).card ≤ (square (E.outer Y)).card :=
    card_le_card (Subset.trans (filter_subset _ _) hS)
  refine (bounded_sum _ _ 1 fun v _ => F.term_bound _).trans ?_
  rw [mul_one]
  refine ((Nat.cast_le.mpr hc).trans (square_size (hy.trans (E.outer_large hy)))).trans ?_
  calc
    _ = 36*Y^((1+E.h)*2) := by
      rw [power₂ h.le,outer]
      ring
    _ ≤ 36*Y^(1+(2-E.σ)) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hy (by linarith [E.blocked,E.ahi])) (by norm_num)
    _ ≤ _ := by
      rw [Real.rpow_add h,Real.rpow_one,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

def cost (n r : ℕ) := constant n r + 147456

theorem cost_pos (n r : ℕ) : 0 < cost n r := add_pos (constant_pos _ _) (by norm_num)

theorem weighted (F : Data d r) (hr : 0 < r)
    (hy : 1 ≤ Y) (hd : (d:ℝ) ≤ Y^E.b)
    (hk : F.k*F.D ≠ 0) (hk' : |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-E.κ))
    (hu : ∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) (h₀ : ∀ i, F.l i ≠ 0)
    (hs : Filled s) (hS : s ⊆ square (E.outer Y))
    (ho : ∀ v ∈ visible s, Observed (E.separation Y) (F.o v) v) :
    ‖∑ v ∈ visible s, F.term v‖ ≤ cost E.n r * Y^(2-E.σ) := by
  rw [cost,add_mul]
  have hc := constant_pos E.n r
  rcases le_total Y 4096 with h|h
  · exact (E.small_box F hy h hS).trans (le_add_of_nonneg_left (by positivity))
  exact (E.large F hr h hd hk hk' hu h₀ hs hS ho).trans (le_add_of_nonneg_right (by positivity))

end Scales

end Plane

end
end
end Complements
end

/- KloostermanComplements.Admissible -/
section
/-! # Admissible ranges for the column and the modular inverse -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

/-- The published exponent. -/
def rho (r : ℕ) := 1/(7*4^r:ℝ)

theorem rho_eq (r : ℕ) : rho r = invOrder r/7 := by
  rw [rho,invOrder]
  ring

theorem rho_pos (r : ℕ) : 0 < rho r := by unfold rho; positivity

variable {r n : ℕ} {σ κ h b a w : ℝ}

namespace Scales

theorem make (hr : 0 < r) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hb : b ≤ a) (hh : 0 ≤ h) (hs : 0 < σ)
    (hw : 0 ≤ w) (hn : w*n = h + σ/2)
    (he : σ+2*w+4*h ≤ κ) (hedge : b+1/12+2*a+a*invOrder r ≤ 1+h)
    (hgap : 2*w+2*h+σ ≤ a*invOrder r/2) :
    ∃ E : Scales r, E.n = n ∧ E.b = b ∧ E.h = h ∧ E.σ = σ ∧ E.κ = κ := by
  have H := mul_le_mul_of_nonneg_left (invOrder_le hr) (by linarith : 0 ≤ a)
  have hal : w+5*(w*n)+2*h+σ ≤ a/2 := by linarith
  exact ⟨⟨a,b,h,w,n,σ,κ,ha,ha',hb,hh,hw,hs,he,hedge,hgap,hal,by linarith⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem steps (hh : 0 ≤ h) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*h+σ < a*invOrder r/2) :
    ∃ (n : ℕ) (w : ℝ), 0 ≤ w ∧ w*n = h+σ/2 ∧
      σ+2*w+4*h ≤ κ ∧ 2*w+2*h+σ ≤ a*invOrder r/2 := by
  let m := min σ (min (κ - (σ+4*h)) (a*invOrder r/2 - (2*h+σ)))
  have hm : 0 < m := lt_min hs (lt_min (sub_pos.mpr hk) (sub_pos.mpr hg))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(h+σ/2)/m)
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let w := (h+σ/2)/n
  have hw : w*n = h + σ/2 := div_mul_cancel₀ _ hn'.ne'
  have he : 2*w < m := by
    apply lt_of_mul_lt_mul_right _ hn'.le
    rw [mul_assoc,hw,mul_comm m]
    exact (div_lt_iff₀ hm).mp hn
  have h₁ := lt_min_iff.mp he
  have h₂ := lt_min_iff.mp h₁.2
  exact ⟨n,w,by unfold w; positivity,hw,by linarith [h₂.1],by linarith [h₂.2]⟩

theorem attainable (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 1/12) (hh : 0 ≤ h)
    (hh' : h ≤ 1/12) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*(2+invOrder r)*(2*h+σ) < invOrder r*(11/12+h-b)) :
    ∃ E : Scales r, E.b = b ∧ E.h = h ∧ E.σ = σ ∧ E.κ = κ := by
  let a := (11/12+h-b)/(2+invOrder r)
  have hR := invOrder_pos r
  have hR' := invOrder_le hr
  have ha : 1/3 ≤ a := (le_div_iff₀ (by positivity : 0 < 2+invOrder r)).mpr (by linarith)
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2+invOrder r)).mpr (by linarith)
  have H : a*(2+invOrder r) = 11/12+h-b := div_mul_cancel₀ _ (by positivity)
  have hgap : 2*h+σ < a*invOrder r/2 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2+invOrder r)
    linarith [congrArg (fun x : ℝ => x*invOrder r) H]
  obtain ⟨n,w,hw,hn,he,hgap'⟩ := steps hh hs hk hgap
  obtain ⟨E,_,he⟩ := make hr ha ha' (by linarith : b ≤ a) hh hs hw hn he
    (by linarith) hgap'
  exact ⟨E,he⟩

end Scales

end Plane

end
end
end Complements
end

/- KloostermanComplements.PowerRange -/
section
/-! # A joint range for the saving, the window, the period and the frequency -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {r : ℕ} {σ κ h b : ℝ}

/-- The implied constant is uniform in the period, determinant, frequency,
domain, residue rule, observing functional, forms and weights. -/
def PowerBound (r : ℕ) (h b σ κ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} [NeZero d] (F : Data d r) {Y : ℝ} {s : Finset Point},
    1 ≤ Y → (d:ℝ) ≤ Y^b → F.k*F.D ≠ 0 → |((F.k*F.D:ℤ):ℝ)| ≤ Y^(2-κ) →
    (∀ i, size (F.l i) ≤ Y^(1/12:ℝ)) → (∀ i, F.l i ≠ 0) →
    Filled s → s ⊆ square (2*Y^(1+h)) →
    (∀ v ∈ visible s, Observed (Y^(1-h)) (F.o v) v) →
    ‖∑ v ∈ visible s, F.term v‖ ≤ C * Y^(2-σ)

theorem power_range (hr : 0 < r) (hb : 0 ≤ b) (hb' : b ≤ 1/12) (hh : 0 ≤ h)
    (hh' : h ≤ 1/12) (hs : 0 < σ) (hk : σ+4*h < κ)
    (hg : 2*(2+invOrder r)*(2*h+σ) < invOrder r*(11/12+h-b)) :
    PowerBound r h b σ κ := by
  obtain ⟨E,rfl,rfl,rfl,rfl⟩ := Scales.attainable hr hb hb' hh hh' hs hk hg
  refine ⟨Scales.cost E.n r,Scales.cost_pos _ _,?_⟩
  intro d _ F Y s
  exact E.weighted F hr

/-- At the period and relative width of Proposition 2.1, the admissible
saving approaches 40/(216·4^r+105) from below. -/
theorem column_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*(216+105*invOrder r) < 40*invOrder r) (hk : 5*σ/4 < κ) :
    PowerBound r (σ/16) (1/12) σ κ := by
  have H := invOrder_le hr
  have H' := mul_pos hs (invOrder_pos r)
  apply power_range hr (by norm_num) (by norm_num) (by positivity)
    (by linarith) hs (by linarith)
  linarith

/-- With d=1 and a fixed box, the saving approaches 11/(24·(2·4^r+1)). -/
theorem inverse_range (hr : 0 < r) (hs : 0 < σ)
    (hσ : σ*24*(2+invOrder r) < 11*invOrder r) (hk : σ < κ) :
    PowerBound r 0 0 σ κ := by
  apply power_range hr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hs (by linarith)
  linarith

def columnGain (r : ℕ) := 4*invOrder r/25
def inverseGain (r : ℕ) := invOrder r/5

theorem column_gain (hr : 0 < r) :
    PowerBound r (columnGain r/16) (1/12) (columnGain r) (41*invOrder r/200) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  unfold columnGain
  exact column_range hr (by positivity) (by linarith) (by linarith)

theorem inverse_gain (hr : 0 < r) :
    PowerBound r 0 0 (inverseGain r) (13*invOrder r/64) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  unfold inverseGain
  exact inverse_range hr (by positivity) (by linarith) (by linarith)

theorem column_original (hr : 0 < r) :
    PowerBound r (rho r/16) (1/12) (rho r) (5*rho r/2) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  rw [rho_eq]
  exact column_range hr (by positivity) (by linarith) (by linarith)

theorem inverse_original (hr : 0 < r) :
    PowerBound r 0 0 (rho r) (5*rho r/2) := by
  have h := invOrder_pos r
  have g := mul_le_mul_of_nonneg_left (invOrder_le hr) h.le
  rw [rho_eq]
  exact inverse_range hr (by positivity) (by linarith) (by linarith)

end Plane

end
end
end Complements
end

/- KloostermanComplements.LocalRule -/
section
/-! # Extending a prescription given only where the weight is supported -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

variable {d : ℕ} {D : ℤ} {s : Finset Point} {w : Point → Point} {β : Residue d → Residue d}

def represent (a : Residue d) : Point := (a.1.val,a.2.val)

theorem red_represent [NeZero d] (a : Residue d) : red d (represent a) = a := by
  ext <;> simp [represent,red]

theorem residue_lift [NeZero d] {x : Point} {a : Residue d} (hx : primitive x)
    (h : det (red d x) a = (D:ZMod d)) :
    ∃ y, det x y = D ∧ red d y = a := by
  have he : det x (represent a) ≡ D [ZMOD (d:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,← red_det,red_represent,h]
  obtain ⟨y,hy,h₁,h₂⟩ := lift_exists hx he
  refine ⟨y,hy,?_⟩
  exact (Prod.ext ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h₁.symm)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr h₂.symm) : red d y = red d (represent a)).trans
      (red_represent a)

def completeRule (D : ℤ) (β : Residue d → Residue d) (a : Residue d) : Residue d :=
  if det a (β a) = (D:ZMod d) then β a
  else if h : ∃ b, det a b = (D:ZMod d) then h.choose else 0

theorem rule_det (D : ℤ) (β : Residue d → Residue d) {x : Point} (hx : primitive x) :
    det (red d x) (completeRule D β (red d x)) = D := by
  obtain ⟨y,he⟩ := hx.complete D
  have hb : ∃ b, det (red d x) b = (D:ZMod d) := ⟨red d y,by rw [red_det,he]⟩
  unfold completeRule
  split
  · assumption
  exact hb.choose_spec

theorem extend_rule [NeZero d] (h : ∀ x ∈ visible s,
    det x (w x) = D ∧ red d (w x) = β (red d x)) :
    ∃ g : Point → Point, Coherent d D g ∧ ∀ x ∈ visible s, g x = w x := by
  have ex (x : Point) : ∃ y, (primitive x →
      det x y = D ∧ red d y = completeRule D β (red d x)) ∧ (x ∈ visible s → y = w x) := by
    by_cases hm : x ∈ visible s
    · obtain ⟨hd,hb⟩ := h x hm
      have ha : det (red d x) (β (red d x)) = (D:ZMod d) := by rw [← hb,red_det,hd]
      exact ⟨w x,fun _ => ⟨hd,by rw [completeRule,ite_eq_left ha,hb]⟩,fun _ => rfl⟩
    by_cases hx : primitive x
    · obtain ⟨y,hy⟩ := residue_lift hx (rule_det D β hx)
      exact ⟨y,fun _ => hy,fun h => (hm h).elim⟩
    exact ⟨0,fun h => (hx h).elim,fun h => (hm h).elim⟩
  refine ⟨fun x => (ex x).choose,⟨fun x hx => ((ex x).choose_spec.1 hx).1,?_⟩,
    fun x => (ex x).choose_spec.2⟩
  intro x y hx hy he
  rw [((ex x).choose_spec.1 hx).2,((ex y).choose_spec.1 hy).2,he]

/-- Every compatible prescription admits a choice on all primitive columns. -/
theorem full_rule [NeZero d] (h : ∀ x, primitive x →
    det (red d x) (β (red d x)) = (D:ZMod d)) :
    ∃ w : Point → Point, ∀ x, primitive x →
      det x (w x) = D ∧ red d (w x) = β (red d x) := by
  have ex (x : Point) : ∃ y, primitive x →
      det x y = D ∧ red d y = β (red d x) := by
    by_cases hx : primitive x
    · obtain ⟨y,hy⟩ := residue_lift hx (h x hx)
      exact ⟨y,fun _ => hy⟩
    exact ⟨0,fun h => (hx h).elim⟩
  exact ⟨fun x => (ex x).choose,fun x => (ex x).choose_spec⟩

end Plane

end
end
end Complements
end

