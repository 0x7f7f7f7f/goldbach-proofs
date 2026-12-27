import Conjectures.Cuts.Refute00d052e310529964f4462881.Repair.Interface

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

/- X is the grid centre and x the positive square root at displacement t. -/
structure Step (T X x t : ℝ) : Prop where
  large : 2 ≤ T
  centre : 11*T/10 ≤ X
  nonneg : 0 ≤ x
  square : x^2 = X^2 + t
  small : |t| ≤ 1/16

namespace Step

variable {T X x t : ℝ} (h : Step T X x t)
include h

lemma unit : 1 ≤ T := by linarith [h.large]

lemma big : 2 ≤ X := by linarith [h.large, h.centre]

lemma pos : 0 < X := by linarith [h.big]

lemma small_step : |x-X| ≤ 1/16 / X := by
  rw [le_div_iff₀ h.pos]
  calc
    _ ≤ |x-X| * (x+X) := mul_le_mul_of_nonneg_left (by linarith [h.nonneg]) (abs_nonneg _)
    _ = |t| := by
      rw [← abs_of_nonneg (add_nonneg h.nonneg h.pos.le), ← abs_mul,
        show (x-X)*(x+X) = t by linarith [h.square]]
    _ ≤ _ := h.small

lemma movement : |x-X| ≤ 1/X :=
  h.small_step.trans (div_le_div_of_nonneg_right (by norm_num) h.pos.le)

lemma narrow : |x-X| ≤ 1/20 :=
  h.small_step.trans ((div_le_iff₀ h.pos).mpr (by linarith [h.big]))

lemma late : 21*T/20 ≤ x := by
  linarith [h.large, h.centre, abs_le.mp h.narrow]

lemma close : |x-X| ≤ rad T X / 20 := by
  linarith [h.narrow, rad_one h.unit X]

lemma reciprocal : 1/X ≤ 2*(1/base T) := by
  have hp := base_pos h.unit
  rw [← mul_div_assoc, div_le_div_iff₀ h.pos hp]
  linarith [rad_le_t h.unit, h.centre, h.large]

lemma curvature : |x-X - t/(2*X)| ≤ (1/X)^2 := by
  have hx := h.pos
  have he : x-X-t/(2*X) = -((x-X)^2/(2*X)) := by
    field_simp
    linarith [h.square]
  rw [he, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x-X)^2/(2*X))]
  refine (div_le_self (sq_nonneg _) (by linarith [h.big] : 1 ≤ 2*X)).trans ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h.movement 2

lemma arm : |t/(2*X)| ≤ 1/X := by
  rw [abs_div, abs_of_pos (by linarith [h.pos] : 0 < 2*X),
    div_le_div_iff₀ (by linarith [h.pos]) h.pos]
  linarith [mul_le_mul_of_nonneg_right h.small h.pos.le, h.pos]

end Step

end Ends
end Mesh.Repair

end

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

namespace Step

variable {T X x t : ℝ} (h : Step T X x t)
include h

lemma weight_bound : size T x ≤ 2 * (1/base T) * (1/X) := by
  have hr := rad_pos h.unit x
  have hb := base_pos h.unit
  have hx := h.pos
  have he : X ≤ 2*rad T x^8 := by
    have h₁ := (le_abs_self x).trans (abs_le_rad h.unit x)
    linarith [abs_le.mp h.narrow, h.big]
  have hprod := mul_le_mul (base_le h.unit x) he hx.le hr.le
  have hpow := pow_le_pow_right₀ (rad_one h.unit x) (by decide : 9 ≤ (10:ℕ))
  refine (size_le h.unit x).trans ?_
  field_simp
  linarith

lemma fit_bound : size T x/base T ≤ 2 * (1/base T) * (1/X) :=
  (div_le_self (size_pos h.unit x).le (base_one h.unit)).trans h.weight_bound

lemma adjustment (z : ℝ) : |adjust T z| ≤ 10 * (1/base T) := by
  rw [← mul_div_assoc, mul_one]
  have hz : base T ≤ rad T z^6 := (base_le h.unit z).trans
    (le_self_pow₀ (rad_one h.unit z) (by norm_num))
  exact (adjust_abs h.unit z).trans (div_le_div_of_nonneg_left (by norm_num)
    (base_pos h.unit) hz)

lemma adjust_sq : |adjust T x|^2 ≤ 200 * (1/base T) * (1/X) := by
  refine (adjust_square h.unit x).trans ?_
  linarith only [h.fit_bound]

lemma adjust_delta :
    |adjust T x - adjust T X| ≤ 2^75 * (1/base T) * (1/X) := by
  have hp := base_pos h.unit
  have hx := h.pos
  refine (close_adjust h.unit hx.le h.close).trans ?_
  calc
    _ ≤ 2^75 * (1/X) * (1/base T) := by
      have hs := size_pos h.unit X
      gcongr
      · exact h.movement
      · exact size_unit h.unit X
    _ = _ := by ring

lemma step_sq : (1/X)^2 ≤ 2 * (1/base T) * (1/X) := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right h.reciprocal (one_div_pos.mpr h.pos).le

end Step

end Ends
end Mesh.Repair

end

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

/- The change in the adjusted frequency is measured at the centre.
   The displacement itself comes from x^2 - X^2 = t. -/
def affine (κ : ℝ) (M : ℝ → ℝ) (T X t : ℝ) :=
  carrier κ X + highShift M T X + slopeH κ X*t/(2*X)

variable {T X x t κ : ℝ} {M : ℝ → ℝ}

private lemma drift {D : ℝ} (hd : 0 < D) (hm : ∀ z, |M z| ≤ D)
    (hl : ∀ z w, |M z - M w| ≤ D*|z-w|) (h : Step T X x t) :
    |highShift M T x - highShift M T X| ≤
      (2^75*D + 10*D) * (1/base T) * (1/X) := by
  have hb := base_pos h.unit
  have hx := h.pos
  rw [highShift, highShift, show adjust T x * M x - adjust T X * M X =
      (adjust T x - adjust T X) * M x + adjust T X * (M x - M X) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have he := (hl x X).trans (mul_le_mul_of_nonneg_left h.movement hd.le)
  refine (add_le_add (mul_le_mul h.adjust_delta (hm x) (abs_nonneg _) (by positivity))
    (mul_le_mul (h.adjustment X) he (abs_nonneg _) (by positivity))).trans ?_
  exact le_of_eq (by ring)

private lemma linearize {B D : ℝ} (hb : 0 < B) (hd : 0 < D)
    (hj : |slopeH κ X| ≤ B)
    (hp : |carrier κ x - (carrier κ X + slopeH κ X*(x-X))| ≤ D * |x-X|^2)
    (h : Step T X x t) :
    |carrier κ x - (carrier κ X + slopeH κ X*t/(2*X))| ≤
      (D+B)*2 * (1/base T) * (1/X) := by
  have hx := h.pos
  have hr : |x-X|^2 ≤ (1/X)^2 := pow_le_pow_left₀ (abs_nonneg _) h.movement 2
  refine (abs_sub_le _ (carrier κ X + slopeH κ X*(x-X)) _).trans ?_
  rw [add_sub_add_left_eq_sub, mul_div_assoc, ← mul_sub, abs_mul]
  refine (add_le_add (hp.trans (mul_le_mul_of_nonneg_left hr hd.le))
    (mul_le_mul hj h.curvature (abs_nonneg _) hb.le)).trans ?_
  rw [← add_mul]
  refine (mul_le_mul_of_nonneg_left h.step_sq (by positivity : 0 ≤ D+B)).trans ?_
  exact le_of_eq (by ring)

theorem sine_error (κ : ℝ) (hm : Mix.Tame M) :
    ∃ K : ℝ, 0 < K ∧ ∀ T X x t : ℝ, Step T X x t →
      |carrier κ x + highShift M T x - affine κ M T X t| ≤ K*(1/base T)*(1/X) := by
  obtain ⟨D,hd,hu,hl⟩ := hm
  obtain ⟨B,hb,hj,_⟩ := tame_J κ
  obtain ⟨A,ha,hp⟩ := taylor_H κ
  refine ⟨(A+B)*2 + (2^75*D + 10*D), by positivity, fun T X x t h => ?_⟩
  rw [affine, add_right_comm (carrier κ X), add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (linearize hb ha (hj X) (hp X x) h)
    (drift hd hu hl h)).trans ?_
  exact le_of_eq (by ring)

end Ends
end Mesh.Repair

end

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

/- At almost cancelling values of the carrier the product of the
   adjustment and the carrier must retain the small square term. -/
variable {T X x t κ : ℝ} {M : ℝ → ℝ}

def allowance (κ : ℝ) (M : ℝ → ℝ) (T X : ℝ) :=
  |carrier κ X + highShift M T X| + 1/X

lemma allowance_lower (κ : ℝ) (M : ℝ → ℝ) (T X : ℝ) :
    1/X ≤ allowance κ M T X :=
  le_add_of_nonneg_left (abs_nonneg _)

private lemma amplitude {K B : ℝ} (hk : 0 < K) (hb : 0 < B)
    (hj : |slopeH κ X| ≤ B) (h : Step T X x t)
    (hs : |carrier κ x + highShift M T x - affine κ M T X t| ≤ K*(1/base T)*(1/X)) :
    |carrier κ x + highShift M T x| ≤ (K+1+B)*allowance κ M T X := by
  have hx := h.pos
  have hu := allowance_lower κ M T X
  have hv : |carrier κ X + highShift M T X| ≤ allowance κ M T X :=
    le_add_of_nonneg_right (one_div_pos.mpr hx).le
  have hl : |affine κ M T X t| ≤ allowance κ M T X + B*allowance κ M T X := by
    unfold affine
    refine (abs_add_le _ _).trans (add_le_add hv ?_)
    rw [mul_div_assoc, abs_mul]
    exact mul_le_mul hj (h.arm.trans hu) (abs_nonneg _) hb.le
  have hK : K*(1/base T)*(1/X) ≤ K*allowance κ M T X :=
    mul_le_mul (mul_le_of_le_one_right hk.le (div_le_self zero_le_one (base_one h.unit)))
      hu (by positivity) hk.le
  have hsum := abs_sub_le (carrier κ x + highShift M T x) (affine κ M T X t) 0
  rw [sub_zero, sub_zero] at hsum
  refine hsum.trans ((add_le_add (hs.trans hK) hl).trans ?_)
  exact le_of_eq (by ring)

private lemma adjusted_product {D A : ℝ} (hd : 0 < D)
    (hm : |M x| ≤ D) (h : Step T X x t)
    (hs : |carrier κ x + highShift M T x| ≤ A*allowance κ M T X) :
    |carrier κ x * adjust T x| ≤ (10*A + 200*D)*(1/base T)*allowance κ M T X := by
  have hp := base_pos h.unit
  have hq := h.adjust_sq.trans (mul_le_mul_of_nonneg_left
    (allowance_lower κ M T X) (by positivity))
  rw [show carrier κ x * adjust T x =
    (carrier κ x + highShift M T x)*adjust T x - M x*(adjust T x)^2 by
      unfold highShift; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_pow]
  refine (add_le_add (mul_le_mul hs (h.adjustment x) (abs_nonneg _) ((abs_nonneg _).trans hs))
    (mul_le_mul hm hq (by positivity) hd.le)).trans ?_
  exact le_of_eq (by ring)

theorem cosine_error (κ : ℝ) (hm : Mix.Tame M) :
    ∃ K : ℝ, 0 < K ∧ ∀ T X x t : ℝ, Step T X x t →
      |carrier κ x * adjust T x * Mix.shift κ x - knob T x * slopeH κ x| ≤
        K*(1/base T)*allowance κ M T X := by
  obtain ⟨K,hk,hs⟩ := sine_error κ hm
  obtain ⟨B,hb,hj,_⟩ := tame_J κ
  obtain ⟨D,hd,hm',_⟩ := hm
  obtain ⟨V,hv,hv',_⟩ := tame_V κ
  refine ⟨(10*(K+1+B)+200*D)*V + 2*B, by positivity, fun T X x t h => ?_⟩
  have hp := base_pos h.unit
  have ha := amplitude hk hb (hj X) h (hs T X x t h)
  have hx := adjusted_product hd (hm' x) h ha
  have hn := ((knob_abs h.unit x).trans h.weight_bound).trans
    (mul_le_mul_of_nonneg_left (allowance_lower κ M T X) (by positivity))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul (knob T x)]
  refine (add_le_add (mul_le_mul hx (hv' x) (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hn (hj x) (abs_nonneg _) ((abs_nonneg _).trans hn))).trans ?_
  exact le_of_eq (by ring)

end Ends
end Mesh.Repair

end

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

variable {κ T X x t C : ℝ} {M : ℝ → ℝ}

private lemma cost {K : ℝ} (hk : 0 < K) (h : Step T X x t) :
    K*(1/base T)*(1/X) ≤ K*(1/base T)*allowance κ M T X := by
  have hb := base_pos h.unit
  exact mul_le_mul_of_nonneg_left (allowance_lower κ M T X) (by positivity)

lemma model_error (κ : ℝ) (hm : Mix.Tame M) :
    ∃ K : ℝ, 0 < K ∧ ∀ T X x t : ℝ, Step T X x t →
      |model κ M T x - affine κ M T X t * Real.sin (π*x^2)| ≤
        K * (1/base T) * allowance κ M T X := by
  obtain ⟨A,ha,hs⟩ := sine_error κ hm
  obtain ⟨B,hb,hc⟩ := cosine_error κ hm
  refine ⟨A+B, by positivity, fun T X x t h => ?_⟩
  rw [model, add_sub_right_comm, ← sub_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (carrier κ x * adjust T x * Mix.shift κ x - _)]
  have he := (hs T X x t h).trans (cost (κ := κ) (M := M) ha h)
  have hu := (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (π*x^2))).trans
    (hc T X x t h)
  refine (add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans he)
    hu).trans ?_
  exact le_of_eq (by ring)

lemma observed_error (κ : ℝ) (hm : Mix.Tame M) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ T X x t : ℝ, Step T X x t →
      ∀ (N : ℕ) (f : ℝ → ℝ), ExactTail κ M N T C f →
      |observe f x / amp T x - affine κ M T X t * Real.sin (π*x^2)| ≤
        K * (1/base T) * allowance κ M T X := by
  obtain ⟨K,hk,he⟩ := model_error κ hm
  refine ⟨2*C+K, by positivity, fun T X x t h N f hf => ?_⟩
  have hb := base_pos h.unit
  have hi : C * (size T x / base T) ≤ (2*C)*(1/base T)*(1/X) := by
    refine (mul_le_mul_of_nonneg_left h.fit_bound hC.le).trans ?_
    exact le_of_eq (by ring)
  have hfit := (hf.late x h.late).trans (hi.trans
    (cost (κ := κ) (M := M) (by positivity : 0 < 2*C) h))
  refine (abs_sub_le _ (model κ M T x) _).trans ?_
  refine (add_le_add hfit (he T X x t h)).trans ?_
  exact le_of_eq (by ring)

end Ends
end Mesh.Repair

end

noncomputable section
open scoped Real
namespace Mesh.Repair
open Slow Mix
namespace Ends

private lemma grid_step {T ε t : ℝ} {n : ℕ} (hT : 2 ≤ T)
    (hn : 11*T/10 ≤ Real.sqrt n) (he : ε ∈ Set.Ioo (0:ℝ) (1/16)) (ht : |t| = ε) :
    Step T (Real.sqrt n) (Real.sqrt (n+t)) t := by
  have hs : |t| ≤ 1/16 := ht.le.trans he.2.le
  refine ⟨hT, hn, Real.sqrt_nonneg _, ?_, hs⟩
  have hn' := Real.sq_sqrt (Nat.cast_nonneg n)
  have hp : 0 ≤ (n:ℝ)+t := by nlinarith [abs_le.mp hs, show 2 ≤ Real.sqrt n by linarith]
  rw [Real.sq_sqrt hp, hn']

/- The integer phase is a sign, so it can be removed from the whole error. -/
private lemma normalized (f : ℝ → ℝ) (T : ℝ) (n : ℕ) (t Z : ℝ) (hv : 0 ≤ (n:ℝ)+t) :
    |reading f (amp T) n t - Z * Real.sin (π*t)| =
      |observe f (Real.sqrt (n+t)) / amp T (Real.sqrt (n+t)) -
        Z * Real.sin (π*Real.sqrt (n+t)^2)| := by
  have hs : Real.sin (π*Real.sqrt (n+t)^2) = (-1:ℝ)^n * Real.sin (π*t) := by
    rw [Real.sq_sqrt hv, show π*((n:ℝ)+t) = π*t + n*π by ring, Real.sin_add_nat_mul_pi]
  have hr : reading f (amp T) n t =
      (-1:ℝ)^n * (observe f (Real.sqrt (n+t)) / amp T (Real.sqrt (n+t))) := by
    rw [reading, observe, Real.log_sqrt hv, div_div (f _) _ _, mul_div_assoc]
  have ha : |(-1:ℝ)^n| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have hb : ((-1:ℝ)^n)^2 = 1 := by rw [← sq_abs, ha, one_pow]
  have hu (u : ℝ) : |(-1:ℝ)^n * u| = |u| := by rw [abs_mul, ha, one_mul]
  rw [hr, hs]
  conv_rhs => rw [← hu]
  congr 1
  rw [mul_sub, show (-1:ℝ)^n * (Z * ((-1:ℝ)^n * Real.sin (π*t))) =
    ((-1:ℝ)^n)^2 * (Z * Real.sin (π*t)) by ring, hb, one_mul]

private lemma shrink {K δ T : ℝ} (hd : 0 < δ) (hT : 2 ≤ T) (hl : (K/δ)^8 ≤ T) :
    K * (1/base T) ≤ δ := by
  have hu : 1 ≤ T := by linarith
  have hb := base_pos hu
  have hp : K/δ ≤ base T := by
    by_contra! h
    have hp := pow_lt_pow_left₀ h hb.le (by decide : 8 ≠ (0:ℕ))
    rw [base_pow hu] at hp
    linarith
  rw [mul_one_div, div_le_iff₀ hb, mul_comm]
  exact (div_le_iff₀ hd).mp hp

end Ends

theorem endpoints {κ : ℝ} {M : ℝ → ℝ} (hm : Mix.Tame M) {C ε δ : ℝ}
    (hC : 0 < C) (he : 0 < ε) (he' : ε < 1/16) (hd : 0 < δ) :
    ∃ L : ℝ, ∀ (T : ℝ) (N : ℕ) (f : ℝ → ℝ), L ≤ T → 2 ≤ T → ExactTail κ M N T C f →
      ∀ n : ℕ, 11*T/10 ≤ Real.sqrt n → ∀ t : ℝ, |t| = ε →
        |reading f (Slow.amp T) n t -
          (carrier κ (Real.sqrt n) + highShift M T (Real.sqrt n) +
            slopeH κ (Real.sqrt n) * t / (2*Real.sqrt n)) * Real.sin (π*t)| ≤
          δ * (|carrier κ (Real.sqrt n) + highShift M T (Real.sqrt n)| + 1/Real.sqrt n) := by
  obtain ⟨K,_,hk⟩ := Ends.observed_error κ hm hC
  refine ⟨(K/δ)^8, fun T N f hL hT hf n hn t ht => ?_⟩
  have h := Ends.grid_step hT hn ⟨he,he'⟩ ht
  have hv : 0 ≤ (n:ℝ)+t := by
    have hr := h.square
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at hr
    exact hr ▸ sq_nonneg _
  rw [Ends.normalized f T n t _ hv]
  refine (hk T _ _ _ h N f hf).trans ?_
  exact mul_le_mul_of_nonneg_right (Ends.shrink hd hT hL)
    (show 0 ≤ |carrier κ (Real.sqrt n) + highShift M T (Real.sqrt n)| + 1/Real.sqrt n by
      positivity)

end Mesh.Repair

end
