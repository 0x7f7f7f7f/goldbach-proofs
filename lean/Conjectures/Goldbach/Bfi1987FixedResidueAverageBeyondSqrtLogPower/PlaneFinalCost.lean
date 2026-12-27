import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.PlaneParameters
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 03d13468acce76381a1b53d26b7c9a3f2d86f605
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.GridCosts -/
section
/-! # Power estimates for the boundary and the nonzero frequencies -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def rate (Y U : ℝ) := Y^2/U^7

theorem rate_nonneg (hu : 0 < U) (Y : ℝ) : 0 ≤ rate Y U := by unfold rate;positivity

theorem rate_ratio {X : ℝ} (Y : ℝ) {m : ℕ} (hu : 0 < U) (hx : X ≤ U^m) :
    X * Y^2 / U^(m+7) ≤ rate Y U := by
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (sq_nonneg _))
    (by positivity)).trans_eq ?_
  rw [rate,pow_add,mul_div_mul_left _ _ (by positivity)]

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem paid (m n : ℕ) (h₁ : 2*m+2 ≤ n) : H^m * d ≤ U^n := calc
  _ ≤ (U^2)^m * U^2 :=
    mul_le_mul (pow_le_pow_left₀ b.hpos.le b.cap _) (b.dsmall.trans b.cap)
      b.dpositive.le (by positivity)
  _ = U^(2*m+2) := by rw [pow_add,pow_mul]
  _ ≤ _ := pow_le_pow_right₀ b.one h₁

theorem band_sum (ht : 0 < (T:ℝ)) :
    (d:ℝ)^2 * (bandCost (H*Y/h) (Y/U^32) (span H h d) (labels H U T d) T / T)
      ≤ 648 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht₁ := rate_ratio Y b.upos (b.paid 3 25 (by decide))
  have ht₂ := rate_ratio Y b.upos (b.paid 5 25 (by decide))
  calc
    _ = 216 * (H^3*d*Y^2/U^32) + 432 * (H^5*d*Y^2/U^32) / (h:ℝ)^2 := by
      unfold bandCost span labels
      field_simp
      ring
    _ ≤ 216 * rate Y U + 432 * rate Y U := by
      have hh' : 1 ≤ (h:ℝ)^2 := one_le_pow₀ b.first
      exact add_le_add (mul_le_mul_of_nonneg_left ht₁ (by norm_num))
        ((div_le_self (by positivity) hh').trans (mul_le_mul_of_nonneg_left ht₂ (by norm_num)))
    _ = _ := by ring

theorem distant_sum (ht : U^192 ≤ (T:ℝ)) :
    (d:ℝ)^2 * (3*span H h d*T*remote (H*Y/h) (1/U^64) T) ≤ 216 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht' : 0 < (T:ℝ) := (by positivity : 0 < U^192).trans_le ht
  have hh' : U^192 ≤ (T:ℝ)*h := ht.trans (le_mul_of_one_le_right ht'.le b.first)
  calc
    _ = 216*(H^4*d*Y^2*U^128/(T*h:ℝ)) := by
      unfold span remote
      field_simp
      ring
    _ ≤ 216*(H^4*d*Y^2*U^128/U^192) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hh') (by norm_num)
    _ = 216*(H^4*d*Y^2/U^(57+7)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos (b.paid 4 57 (by decide))) (by norm_num)

theorem modes_sum (hc : 0 < C) (ht : (T:ℝ) ≤ 2*U^192) :
    (d:ℝ)^2 * (3*span H h d*T*(C*Y^(2-rho 4))) ≤
      48*C * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have he : Y^(2-rho 4) ≤ Y^2/U^512 := by
    rw [Real.rpow_sub hY,Real.rpow_two]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) b.room
  have hx : H^2*d*h*U^192 ≤ U^505 := calc
    _ ≤ U^6*U^2*U^192 :=
      mul_le_mul_of_nonneg_right (mul_le_mul (b.paid 2 6 (by decide)) (b.hsmall.trans b.cap)
        hh.le (by positivity)) (by positivity)
    _ = U^200 := by ring
    _ ≤ _ := pow_le_pow_right₀ b.one (by decide)
  calc
    _ = 24 * C * (H^2*d*h*T*Y^(2-rho 4)) := by unfold span;field_simp;ring
    _ ≤ 24 * C * (H^2*d*h*(2*U^192)*(Y^2/U^512)) := by gcongr
    _ = 48*C * (H^2*d*h*U^192*Y^2/U^(505+7)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos hx) (by positivity)

end Tier

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.MeanCosts -/
section
/-! # Balancing the two terms from the sum over common divisors -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

variable [Fact p.Prime] {Q : Quad p}

def reserve (V : ℝ) (J : ℕ) := V^(J+14)

theorem reserve_one (hv : 1 ≤ V) (J : ℕ) : 1 ≤ reserve V J := one_le_pow₀ hv

namespace Tier
variable (b : Tier Y H U h d)
include b

theorem base_le (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y) (hf : Sampling.Arc.fee p ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    (Q.multiple h).base (H*Y/h) ≤ (7*H*Y*V)^2*(1/U^32) := by
  have hh := b.hpos
  have hy := b.ypos
  have hU := b.upos
  have hV := zero_lt_one.trans_le hv
  have hl : 0 ≤ Sampling.Arc.fee p := by
    have hu : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    unfold Sampling.Arc.fee; linarith [Real.log_nonneg hu]
  have he : 3*(H*Y/h)+4*Sampling.Arc.fee p*p ≤ 7*H*Y*V := calc
    _ ≤ 3*(H*Y*V)+4*V*(H*Y) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (b.square_upper.trans
        (le_mul_of_one_le_right (by positivity) hv)) (by norm_num))
        (mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) hp (by positivity) (by positivity))
    _ = _ := by ring
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) he _) hg (gowersNorm_nonneg 2 _) (sq_nonneg _)

theorem mean_cost (J : ℕ) (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y)
    (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    3*span H h d*d *
    (U^15/h * (d * (overhead M ^ (4+J+8) * (Q.multiple h).base (H*Y/h)))) ≤
      1176 * reserve V J * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have hV := zero_lt_one.trans_le hv
  have hk := zero_lt_one.trans_le b.span_size
  have hm' := zero_lt_one.trans_le (one_le_overhead M)
  have he := b.base_le hv hp hf hg
  have ht := rate_ratio Y b.upos (b.paid 4 10 (by decide))
  calc
    _ ≤ 3*span H h d*d *
        (U^15/h * (d * (V ^ (4+J+8) * ((7*H*Y*V)^2*(1/U^32))))) := by
      gcongr
      exact mul_nonneg (sq_nonneg _) (gowersNorm_nonneg 2 _)
    _ = 1176 * reserve V J * (H^4*d*Y^2/U^(10+7)) := by
      unfold span reserve
      rw [show 4+J+8=J+12 by omega,pow_add V J 12,pow_add V J 14]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by unfold reserve;positivity)

theorem tail_cost :
    3*span H h d*d * (18*(H*Y/h)^2/(U^15/h)) ≤ 432 * rate Y U := by
  have hH := b.hpos
  have hY := b.ypos
  have hU := b.upos
  have hh := b.hpositive
  have hd := b.dpositive
  have ht : H^4 ≤ U^8 := (pow_le_pow_left₀ hH.le b.cap 4).trans_eq (by ring)
  calc
    _ = 432 * (H^4*Y^2/U^(8+7)) := by unfold span;field_simp;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_ratio Y b.upos ht) (by norm_num)

theorem main_cost (J : ℕ) (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y)
    (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) :
    3*span H h d*d * budget (Q.multiple h) (H*Y/h) (U^15/h) M (4+J) d ≤
      (1176*reserve V J + 432) * rate Y U := by
  rw [budget,mul_add,add_mul]
  exact add_le_add (b.mean_cost J hv hp hf hm hg) b.tail_cost

end Tier

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.CombinedCosts -/
section
/-! # Combining the explicit estimates with saving seven powers of U -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def coefficient (C : ℝ) (J : ℕ) :=
  4*(1176+432+216+((J:ℝ)+1)*(48*C)+J*648)

theorem coefficient_pos (hc : 0 < C) (J : ℕ) : 0 < coefficient C J := by
  unfold coefficient
  positivity

theorem coefficient_mono (hc : 0 < C) {j : ℕ} (hj : j ≤ J) :
    coefficient C j ≤ coefficient C J := by unfold coefficient;gcongr

theorem reserve_mono (hv : 1 ≤ V) {j : ℕ} (hj : j ≤ J) :
    reserve V j ≤ reserve V J := pow_le_pow_right₀ hv (by omega)

theorem allowance {X : ℝ} (hc : 0 < C) (hv : 1 ≤ V) (J : ℕ) (hx : 0 ≤ X) :
    4*((1176*reserve V J+432)*X +
      (216*X + ((J:ℝ)+1)*(48*C*X) + J*(648*X))) ≤ coefficient C J*reserve V J*X := by
  have hh : 0 ≤ 432+216+((J:ℝ)+1)*(48*C)+J*648 := by positivity
  have ht := le_mul_of_one_le_right (mul_nonneg hh hx) (reserve_one hv J)
  unfold coefficient
  linarith

variable [Fact p.Prime] {Q : Quad p}

theorem Tier.total (b : Tier Y H U h d) (hc : 0 < C) (J : ℕ)
    (hv : 1 ≤ V) (hp : (p:ℝ) ≤ H*Y) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead M ≤ V)
    (hg : gowersNorm 3 (Q.f 0) ≤ 1/U^32) (ht : U^192 ≤ (T:ℝ)) (ht' : (T:ℝ) ≤ 2*U^192) :
    perContent (Q.multiple h) (H*Y/h) (1/U^64) (span H h d)
      (Y/U^32) (labels H U T d) (C * Y^(2-rho 4)) (U^15/h) M T d J ≤
      coefficient C J*reserve V J*rate Y U := by
  have hT : (0:ℝ) < T := (by have := b.upos;positivity : 0 < U^192).trans_le ht
  have main := b.main_cost J hv hp hf hm hg
  have near := mul_le_mul_of_nonneg_left (b.band_sum hT) (Nat.cast_nonneg (α := ℝ) J)
  have far := b.distant_sum ht
  have modes := mul_le_mul_of_nonneg_left (b.modes_sum hc ht')
    (by positivity : 0 ≤ (J:ℝ)+1)
  have hh := add_le_add main (add_le_add (add_le_add far modes) near)
  refine le_trans ?_ (allowance hc hv J (rate_nonneg b.upos Y))
  rw [perContent,stepCost]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 4)
  exact (le_of_eq (by ring)).trans hh

end Columns

end Plane

end
end
end Complements
end

/- KloostermanComplements.FiniteColumn -/
section
/-! # The finite column estimate for a transformed quadruple and arbitrary faces -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Plane

open Rectangles Sampling.Cubes
open scoped BigOperators

namespace Columns

variable {Y H U C V c ε : ℝ} {M T h d p J : ℕ} {D : ℤ}

def uniformModes (C : ℝ) : Prop :=
    ∀ {Y S L R : ℝ} {d T : ℕ} [NeZero d] {D : ℤ},
    1 ≤ Y → S ≤ 2*(Y^(rho 4/16)*Y) → Y/Y^(rho 4/16) ≤ L →
    R ≤ Y^(1/12:ℝ) → (d:ℝ) ≤ Y^(1/12:ℝ) → D ≠ 0 →
    (T:ℝ)*|(D:ℝ)| ≤ Y^(2-5*rho 4/2) →
    controls S L R (C * Y^(2-rho 4)) T d D

theorem exists_uniform : ∃ C : ℝ, 0 < C ∧ uniformModes C := nonzero_uniform

structure Input [Fact p.Prime] (Y H U : ℝ) (F : Finset Face) (Q : Quad p) (D : ℤ)
    (g : Residue d → Residue d → ℂ) : Prop where
  scales : Scales Y H U
  modulus : (d:ℝ) ≤ H
  det_ne : D ≠ 0
  det_le : |(D:ℝ)| ≤ H
  prime_lower : Y/H ≤ p
  prime_upper : (p:ℝ) ≤ H*Y
  polyhedron : ∀ f ∈ F, Face.low H f
  coeff : unit g
  support : confined (Y/(2*H)) (H*Y) F Q D g
  heights : Heights Q H
  uniformity : gowersNorm 3 (Q.f 0) ≤ 1/U^32

variable {F : Finset Face} {g : Residue d → Residue d → ℂ} {Q : Quad p}

namespace Input
variable [Fact p.Prime] (a : Input Y H U F Q D g)
include a

theorem divisor_le : (D.natAbs:ℝ) ≤ H := by
  have he : (D.natAbs:ℝ) = |(D:ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [he]; exact a.det_le

variable [NeZero d]

theorem tier (hh : h ∈ D.natAbs.divisors) : Tier Y H U h d :=
  ⟨a.scales,(Nat.cast_le.mpr (Nat.le_of_dvd (by have := a.det_ne;omega)
    (Nat.mem_divisors.mp hh).1)).trans a.divisor_le,a.modulus,
    by exact_mod_cast Nat.pos_of_mem_divisors hh,by exact_mod_cast NeZero.pos d⟩

theorem part_bound (hc : 0 < C) (hc' : uniformModes C)
    (hv : 1 ≤ V) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead (limit Y) ≤ V)
    (hh : h ∈ D.natAbs.divisors) :
    ‖∑ v ∈ visible (square (H*Y/h)), partValue (H*Y) F Q D g h v‖ ≤
      coefficient C F.card*reserve V F.card*rate Y U := by
  have b := a.tier hh
  have hU := b.upos
  have hY := b.ypos
  have hH := b.hpositive
  let _ : NeZero ⌈U^192⌉₊ := ⟨b.sample_min.ne'⟩
  have hT := Nat.le_ceil (U^192)
  obtain ⟨hne,hD⟩ := det_quotient hh
  have hD' := hD.trans a.det_le
  have hd : (d:ℝ) ≤ Y^(1/12:ℝ) :=
    a.modulus.trans ((le_self_pow₀ b.hone (by decide : 3 ≠ (0:ℕ))).trans b.observation)
  have he := hc' b.base b.square_fits b.separated_enough b.observation hd hne (b.frequency hD')
  refine le_trans ?_ (b.total hc F.card hv a.prime_upper hf hm a.uniformity hT b.sample_max)
  exact split_bound hh a.support a.coeff a.polyhedron rfl rfl he (by positivity)
    (a.heights.proper b a.prime_lower) b.square_lower b.separation_pos b.span_size
    b.face_height (by positivity) b.support_height (b.band_width hD') (by positivity)
    b.split_point (b.enough_labels hT) (b.labels_fit _).le b.covers

theorem finite (hc : 0 < C) (hc' : uniformModes C)
    (hv : 1 ≤ V) (hf : Sampling.Arc.fee p ≤ V) (hm : overhead (limit Y) ≤ V)
    (ht : (D.natAbs.divisors.card:ℝ) ≤ V) (hj : F.card ≤ J) :
    ‖columnSum (H*Y) F Q D g‖ ≤ coefficient C J * V^(J+15) * rate Y U := by
  have hframe := column_sum_bound a.det_ne (fun i hi => a.part_bound hc hc' hv hf hm hi)
  have hrate := rate_nonneg a.scales.upos Y
  have hV := zero_lt_one.trans_le hv
  have hp := coefficient_pos hc F.card
  have hr := zero_lt_one.trans_le (reserve_one hv F.card)
  refine hframe.trans ?_
  calc
    _ ≤ V*(coefficient C J * reserve V J * rate Y U) := by
      exact mul_le_mul ht (mul_le_mul_of_nonneg_right
        (mul_le_mul (coefficient_mono hc hj) (reserve_mono hv hj) hr.le
          (coefficient_pos hc _).le) hrate) (by positivity) hV.le
    _ = _ := by unfold reserve;rw [show J+15=J+14+1 by omega,pow_succ];ring

end Input

end Columns

end Plane

end
end
end Complements
end
