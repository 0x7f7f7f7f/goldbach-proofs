import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MixedFrame

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from Separation in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


noncomputable section
open Finset Filter Qrt2.Rank
open scoped Classical BigOperators Topology
namespace Qrt2.Fejer

variable {t η : ℝ}

def arch (t : ℝ) (i : Axis) : Triple →+ ℂ :=
  ![Complex.ofRealHom.toAddMonoidHom.comp (ev t),
    Complex.ofRealHom.toAddMonoidHom.comp (ev (-t)), imPlace t] i

def aw (i : Axis) : ℕ := if i = 2 then 2 else 1

theorem aw_pos (i : Axis) : 0 < aw i := by unfold aw; split <;> decide
theorem aw_cast (i : Axis) : (aw i : ℝ) = wt i := by simp [aw, wt, apply_ite]

theorem arch_value (t : ℝ) (i : Axis) (x : Triple) :
    ‖arch t i x‖ ^ aw i = |values t x i| := by
  fin_cases i <;> norm_num [arch,aw,values,←Complex.sq_norm]

theorem arch_place (t : ℝ) (i : Axis) (u : Expo) :
    ‖arch t i (unitVec u)‖ ^ aw i = |place t u i| := arch_value _ _ _

theorem power_bound {A B : ℝ} {i : Axis} (hb : 0 ≤ B)
    (h : A ^ aw i ≤ B ^ aw i) : A ≤ B := by
  exact le_of_not_gt fun hx => (pow_lt_pow_left₀ hx hb (aw_pos i).ne').not_ge h

theorem mag_bound {a T : ℝ} (hT : 0 ≤ T) {u : Expo} {i : Axis}
    (hp : |place t u i| ≤ T ^ (wt i * a)) : ‖arch t i (unitVec u)‖ ≤ T ^ a := by
  apply power_bound (i := i) (by positivity)
  rwa [arch_place,←Real.rpow_mul_natCast hT,aw_cast,mul_comm a]

theorem Root.arch_mul (h : Root t) (i : Axis) (x y : Triple) :
    arch t i (prod x y) = arch t i x * arch t i y := by
  have ht : (-t)^4 = 2 := by simpa only [show (-t)^4 = t^4 by ring] using h.cubic
  fin_cases i
  · change ((ev t (prod x y) : ℝ) : ℂ) = (ev t x : ℂ) * (ev t y : ℂ)
    rw [ev_mul h.cubic,Complex.ofReal_mul]
  · change ((ev (-t) (prod x y) : ℝ) : ℂ) = (ev (-t) x : ℂ) * (ev (-t) y : ℂ)
    rw [ev_mul ht,Complex.ofReal_mul]
  · exact im_mul h.cubic x y

theorem Root.act_arch (h : Root t) (u : Expo) (x : Triple) (i : Axis) :
    arch t i (act u x) = arch t i (unitVec u) * arch t i x :=
  h.arch_mul i _ _

theorem norm_arch_zero (t : ℝ) (x : Triple) :
    ‖arch t 0 x‖ = |realPlaces t 0 x| := Complex.norm_real _ |>.trans (Real.norm_eq_abs _)

theorem norm_arch_zero_unit (t : ℝ) (u : Expo) :
    ‖arch t 0 (unitVec u)‖ = |place t u 0| := norm_arch_zero _ _

def distortion (_t : ℝ) := (1 : ℝ)

theorem distortion_pos (t : ℝ) : 0 < distortion t := zero_lt_one

theorem Root.physical_size (h : Root t) {x : Triple} {R : ℝ} (hR : 0 ≤ R)
    (hx : ∀ i : Axis, ‖arch t i x‖ ≤ R) : ‖x‖ ≤ distortion t * R := by
  have ha : |ev t x| ≤ R := (norm_arch_zero t x).symm.le.trans (hx 0)
  have hb : |ev (-t) x| ≤ R := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (show ‖(ev (-t) x : ℂ)‖ ≤ R from hx 1)
  have hc := (Complex.abs_re_le_norm (imPlace t x)).trans (hx 2)
  have hd := (Complex.abs_im_le_norm (imPlace t x)).trans (hx 2)
  have drop (a z : ℝ) (hz : 1 ≤ z) (haz : |a*z| ≤ R) : |a| ≤ R := by
    rw [abs_mul,abs_of_pos (lt_of_lt_of_le zero_lt_one hz)] at haz
    exact (le_mul_of_one_le_right (abs_nonneg _) hz).trans haz
  rcases x with ⟨a,b,c,d⟩
  simp only [ev_def,im_def,abs_le] at ha hb hc hd
  simp only [Prod.norm_def,max_le_iff,Int.norm_eq_abs,distortion,one_mul]
  refine ⟨?_, drop _ t h.lo.le ?_, drop _ (t^2) (one_le_pow₀ h.lo.le) ?_,
    drop _ (t^3) (one_le_pow₀ h.lo.le) ?_⟩ <;>
    rw [abs_le] <;> constructor <;> linarith

theorem Root.short_of_small (h : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u, (∀ i, |place t u i| ≤ (T:ℝ) ^ (wt i * (1-3*η))) →
      ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  let C := ∑ i : Axis, ‖arch t i z‖
  have hC : 0 ≤ C := by unfold C; positivity
  have he := ((tendsto_rpow_atTop hη.1).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (distortion t * C))
  filter_upwards [he, eventually_ge_atTop 2] with T hb hT u hu
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hi (i : Axis) : ‖arch t i (act u z)‖ ≤ C * (T:ℝ)^(1-3*η) := by
    rw [h.act_arch, norm_mul, mul_comm]
    exact mul_le_mul (single_le_sum (f := fun j => ‖arch t j z‖)
      (fun _ _ => by positivity) (mem_univ i)) (mag_bound hT'.le (hu i)) (norm_nonneg _) hC
  apply (h.physical_size (by positivity) hi).trans
  rw [←mul_assoc, show (1:ℝ)-2*η = η+(1-3*η) by ring, Real.rpow_add hT']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

theorem Root.pool_short (h : Root t) (hη : regular η) (z : Triple) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖act u z‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.short_of_small hη z, h.pool_small hη] with T hs hp u hu
  exact hs u (hp u hu)

theorem Root.pool_physical (h : Root t) (hη : regular η) :
    ∀ᶠ T : ℕ in atTop, ∀ u ∈ pool t η T, ‖unitVec u‖ ≤ (T:ℝ)^(1-2*η) := by
  filter_upwards [h.pool_short hη one] with T ht u hu
  simpa only [act_apply,prod_comm _ one,one_prod] using ht u hu


theorem logSize_small (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, C * logSize T ≤ (T:ℝ) ^ η := by
  have ht := (((isLittleO_log_rpow_atTop hη.1).const_mul_left (4*C)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (by norm_num : (0:ℝ)<1)
  filter_upwards [ht] with T hT
  change ‖4*C*Real.log T‖ ≤ 1*‖(T:ℝ)^η‖ at hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (T:ℝ)^η),
    one_mul] at hT
  unfold logSize
  linarith [le_abs_self (4*C*Real.log T)]

theorem Root.rows_small (h : Root t) (hη : regular η) (C : ℝ) :
    ∀ᶠ T : ℕ in atTop, ((rows t η T).card:ℝ) * C ≤ (T:ℝ)^η := by
  have he := (h.rows_ratio hη).eventually (gt_mem_nhds
    (show 1-5*η < 2 by linarith [hη.1]))
  filter_upwards [he, eventually_ge_atTop 2, logSize_small hη (2*|C| / step t)] with T hx hT hu
  refine le_trans ?_ hu
  have hf := (div_lt_iff₀ (logSize_pos hT)).mp hx
  apply (mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg _)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ h.step_pos]
  linarith [mul_le_mul_of_nonneg_right hf.le (abs_nonneg C)]

def width (t : ℝ) := 1 + ∑ i : Axis, ∑ j : Fin 4, ‖arch t i (axisVec j)‖

def scale (t : ℝ) := width t * factor t

theorem width_pos (t : ℝ) : 0 < width t := by
  unfold width
  positivity

theorem scale_pos (t : ℝ) : 0 < scale t := mul_pos (width_pos t) (factor_pos t)

theorem cube_width (t : ℝ) {m : ℕ} [NeZero m] (x : Node m) (i : Axis) :
    ‖arch t i (cube axisVec x)‖ ≤ (m:ℝ) * width t := by
  rw [cube, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have h₁ : ∑ j : Fin 4, ‖arch t i (axisVec j)‖ ≤ width t := by
    unfold width
    apply le_trans (b := ∑ k : Axis, ∑ j : Fin 4, ‖arch t k (axisVec j)‖)
    · exact single_le_sum (f := fun k => ∑ j : Fin 4, ‖arch t k (axisVec j)‖)
        (fun _ _ => by positivity) (mem_univ i)
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [map_nsmul, nsmul_eq_mul, norm_mul,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x j).val_lt.le) (norm_nonneg _)


end Qrt2.Fejer
end
