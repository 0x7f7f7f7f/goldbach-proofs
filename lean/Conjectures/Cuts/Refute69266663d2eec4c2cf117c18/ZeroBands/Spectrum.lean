import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- Link the unsmoothed form factor to the Poisson weighted cosine sum.
Using the two shifts x+t and x-t together eliminates the sine transform. -/

namespace ZeroWindows
open MeasureTheory AM110Seed
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Finset
noncomputable section

def signal (G : Finset ℝ) (u : ℝ) : ℂ :=
  ∑ y ∈ G, (ord y:ℂ) * Complex.exp (Complex.I * ((u*y:ℝ):ℂ))

def energy (G : Finset ℝ) (u : ℝ) := Complex.normSq (signal G u)

def poisson (G : Finset ℝ) (u : ℝ) :=
  ∑ y ∈ G, ∑ z ∈ G, ((ord y * ord z : ℕ):ℝ) *
    (4 / (4 + (y-z)^2)) * Real.cos ((y-z)*u)

lemma energy_nonneg (G : Finset ℝ) (u : ℝ) : 0 ≤ energy G u := Complex.normSq_nonneg _

lemma energy_continuous (G : Finset ℝ) : Continuous (energy G) := by
  unfold energy signal
  simp only [Complex.normSq_eq_norm_sq]
  fun_prop

lemma expand (G : Finset ℝ) (u : ℝ) :
    energy G u = ∑ y ∈ G, ∑ z ∈ G,
      ((ord y * ord z : ℕ):ℝ) * Real.cos ((y-z)*u) := by
  have he : energy G u = (signal G u * starRingEnd ℂ (signal G u)).re := by
    rw [energy,Complex.mul_conj,Complex.ofReal_re]
  rw [he, signal, map_sum, sum_mul,Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [map_mul,← Complex.exp_conj]
  simp only [map_natCast,map_mul,Complex.conj_I,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← Complex.exp_add,
    show Complex.I * ((u*y:ℝ):ℂ) + -Complex.I * ((u*z:ℝ):ℂ) =
      (((y-z)*u:ℝ):ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.natCast_re,Complex.natCast_im,Nat.cast_mul]
  ring

def symmetric (G : Finset ℝ) (u t : ℝ) :=
  Real.exp (-2 * |t|) * (energy G (u+t) + energy G (u-t))

def factor (y z u t : ℝ) :=
  (2 * ((ord y * ord z : ℕ):ℝ) * Real.cos ((y-z)*u)) *
    (Real.exp (-2 * |t|) * Real.cos ((y-z)*t))

lemma expand_symm (G : Finset ℝ) (u t : ℝ) :
    symmetric G u t = ∑ y ∈ G, ∑ z ∈ G, factor y z u t := by
  rw [symmetric,expand,expand,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [factor,mul_add (y-z),mul_sub (y-z),Real.cos_add,Real.cos_sub]
  ring

lemma kernel_integral (d : ℝ) :
    (∫ t : ℝ, Real.exp (-2 * |t|) * Real.cos (d*t)) = 4 / (4+d^2) := by
  rw [integral_exp_abs_cos (by norm_num : (0:ℝ)<2)]
  norm_num

lemma factor_integrable (y z u : ℝ) : Integrable (factor y z u) := by
  have hi : Integrable (fun t : ℝ => Real.exp (-2 * |t|) * Real.cos ((y-z)*t)) := by
    by_contra hn
    have h := kernel_integral (y-z)
    rw [integral_undef hn] at h
    exact (by positivity : (0:ℝ) < 4 / (4+(y-z)^2)).ne h
  exact hi.const_mul _

lemma symmetric_integrable (G : Finset ℝ) (u : ℝ) : Integrable (symmetric G u) := by
  rw [show symmetric G u = fun t => ∑ y ∈ G, ∑ z ∈ G, factor y z u t from
    funext (expand_symm G u)]
  exact integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ =>
    factor_integrable y z u

lemma symmetric_nonneg (G : Finset ℝ) (u t : ℝ) : 0 ≤ symmetric G u t :=
  mul_nonneg (Real.exp_pos _).le (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _))

theorem poisson_eq (G : Finset ℝ) (u : ℝ) :
    (∫ t : ℝ, symmetric G u t) = 2 * poisson G u := by
  simp_rw [expand_symm]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ fun z _ =>
    factor_integrable y z u),poisson, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ (fun z _ => factor_integrable y z u),mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [factor]
  rw [integral_const_mul,kernel_integral]
  ring

theorem unit_window (G : Finset ℝ) (u : ℝ) :
    (∫ v in (u-1)..(u+1), energy G v) ≤ Real.exp 2 * (2 * poisson G u) := by
  have hi := symmetric_integrable G u
  have hne := symmetric_nonneg G u
  rw [show u-1 = u+(-1) by ring, ← intervalIntegral.integral_comp_add_left (energy G),
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),← poisson_eq]
  calc
    _ ≤ ∫ v in Set.Ioc (-1:ℝ) 1, Real.exp 2 * symmetric G u v := by
      refine setIntegral_mono_on
        ((show Continuous (fun v => energy G (u+v)) from (energy_continuous G).comp
          (continuous_const.add continuous_id)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((hi.const_mul _).integrableOn) measurableSet_Ioc ?_
      intro t ht
      have hb : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le,ht.2⟩
      have hc : 1 ≤ Real.exp 2 * Real.exp (-2 * |t|) := by
        rw [← Real.exp_add,Real.one_le_exp_iff]
        linarith
      rw [symmetric, ← mul_assoc]
      exact (le_add_of_nonneg_right (energy_nonneg G (u-t))).trans
        (le_mul_of_one_le_left (add_nonneg (energy_nonneg _ _) (energy_nonneg _ _)) hc)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi (Filter.Eventually.of_forall hne)) (Real.exp_pos _).le

end
end ZeroWindows
