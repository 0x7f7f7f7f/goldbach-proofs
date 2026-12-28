import Conjectures.TriangleLogSaving.Rl05.GaussChar
import Conjectures.TriangleLogSaving.Rl05.GaussShape

noncomputable section
namespace Twist.RL
open Osc MeasureTheory Complex
open PrimeRows (X)
open scoped Classical

variable {K : ℕ} {S : Many.Spec K} {b : Base} {j : ℝ}

namespace Char

def kernel (S : Many.Spec K) (b : Base) (j : ℝ) (x : X K) (t : ℝ) : ℂ :=
  (coeff t : ℂ) * cis (sA * t * S.bias b j x)

def main (m t : ℝ) : ℂ :=
  (coeff t : ℂ) * (Real.exp (-((sA*t)^2 * m / 2)) : ℂ)

lemma main_int {m : ℝ} (hm : 0 ≤ m) : Integrable (main m) gau := by
  have hc : Continuous (main m) := by
    unfold main
    exact (continuous_ofReal.comp coeff_ct).mul (by fun_prop)
  refine coeff_int.norm.mono' hc.aestronglyMeasurable ?_
  filter_upwards with t
  rw [main,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))

lemma main_eq {m : ℝ} (hm : 0 ≤ m) : (shape m 1 : ℂ) = ∫ t, main m t ∂gau := by
  rw [← shape_formula hm, ← integral_complex_ofReal]
  simp only [main, ofReal_mul]

lemma kernel_prod (S : Many.Spec K) (b : Base) (j : ℝ) :
    Integrable (Function.uncurry (kernel S b j)) ((law K).prod gau) := by
  have hc : Continuous (Function.uncurry (kernel S b j)) := by
    unfold Function.uncurry kernel
    exact (continuous_ofReal.comp (coeff_ct.comp continuous_snd)).mul
      (cis_cont.comp ((continuous_const.mul continuous_snd).mul
        ((S.bias_ct b j).comp continuous_fst)))
  refine (coeff_int.norm.comp_snd (law K)).mono' hc.aestronglyMeasurable ?_
  filter_upwards with p
  simp [Function.uncurry,kernel,cis_norm]

lemma swap (S : Many.Spec K) (b : Base) (j : ℝ) :
    ((∫ x, W (S.bias b j x) ∂law K : ℝ) : ℂ) =
      ∫ t, ∫ x, kernel S b j x t ∂law K ∂gau := by
  rw [← integral_complex_ofReal, ← integral_integral_swap (kernel_prod S b j)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (transform _).symm)

lemma compare (hs : Pointwise S b j) (t : ℝ) :
    ‖(∫ x, kernel S b j x t ∂law K) - main (energy S b j) t‖ ≤
      (50000 * Real.exp (t^2/8)) * b.w (-1000000) := by
  unfold kernel main
  rw [integral_const_mul, ← mul_sub, norm_mul, norm_real, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (bound hs (sA*t)) (abs_nonneg _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (kernel_price t) (b.nn _))

end Char

/-- Average the upper displacement against the quadratic Gaussian test. -/
lemma gauss (hs : Pointwise S b j) :
    |(∫ x, W (S.bias b j x) ∂law K) - shape (energy S b j) 1| ≤ b.w (-80000) := by
  have hm : 0 ≤ energy S b j := integral_nonneg fun _ => sq_nonneg _
  have hi : Integrable (fun t => ∫ x, Char.kernel S b j x t ∂law K) gau :=
    (Char.kernel_prod S b j).integral_prod_right
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_sub, Char.swap, Char.main_eq hm,
    ← integral_sub hi (Char.main_int hm)]
  refine (norm_integral_le_of_norm_le
    ((Char.tilt_int.const_mul 50000).mul_const (b.w (-1000000)))
    (Filter.Eventually.of_forall (Char.compare hs))).trans ?_
  rw [integral_mul_const, integral_const_mul, Char.tilt_mass]
  have hu := hs.rich.num (show (50000:ℝ) ≤ 10^80 by norm_num)
  have hv := sA_inv.trans (hs.rich.num (by norm_num))
  exact b.mul_le (b.mul_le hu hv (inv_pos.mpr sA_pos).le (k := 2) le_rfl)
    le_rfl (b.nn _) (by decide)

end Twist.RL
end
