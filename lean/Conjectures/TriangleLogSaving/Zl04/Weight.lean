import Conjectures.TriangleLogSaving.Zl04.Uniform

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

open Real

def w (b x : ℝ) := cosh (x/2) - b
def jet (k : ℕ) := iteratedDeriv (2*k) phi
@[simp] lemma jet_zero : jet 0 = phi := by simp [jet]
theorem jet_cont (k : ℕ) : Continuous (jet k) :=
  (phi_smooth (2*k)).continuous_iteratedDeriv (2*k) le_rfl
theorem jet_sym (k : ℕ) (x : ℝ) : jet k (-x) = jet k x := by
  have he := iteratedDeriv_comp_neg (2*k) phi x
  rw [show (fun y => phi (-y)) = phi from funext phi_sym, smul_eq_mul, pow_mul] at he
  norm_num at he
  exact he.symm
theorem w_cont (b : ℝ) : Continuous (w b) := by unfold w; fun_prop
theorem w_neg (b x : ℝ) : w b (-x) = w b x := by simp [w, neg_div]
theorem ppos (x : ℝ) : 0 < phi x := (exp_pos _).trans_le (phi_lower x)

theorem halfIntegral : (∫ x : ℝ, exp (-(1/2)*|x|)) = 4 := by
  rw [integral_comp_abs (f:=fun x : ℝ => exp (-(1/2)*x)),
    integral_exp_mul_Ioi (by norm_num : -(1/2:ℝ) < 0)]
  norm_num

theorem halfInt : Integrable (fun x : ℝ => exp (-(1/2)*|x|)) :=
  Integrable.of_integral_ne_zero (by rw [halfIntegral];norm_num)

theorem w_bound (b x : ℝ) : |w b x| ≤ (1 + |b|) * exp (|x|/2) := by
  refine (abs_sub _ _).trans ?_
  have ha := exp_monotone (show x/2 ≤ |x|/2 by linarith [le_abs_self x])
  have hb := exp_monotone (show -(x/2) ≤ |x|/2 by linarith [neg_le_abs x])
  have hm := one_le_exp (show 0 ≤ |x|/2 by positivity)
  rw [abs_of_pos (cosh_pos _), cosh_eq]
  nlinarith [abs_nonneg b]

theorem weighted_le {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hf : ∀ x, |f x| ≤ D * exp (-|x|)) (b t x : ℝ) :
    |w b x * f (x+t)| ≤ ((1+|b|) * D * exp (|t|/2)) * exp (-(1/2)*|x+t|) := by
  rw [abs_mul]
  refine (mul_le_mul (w_bound b x) (hf _) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = ((1+|b|)*D) * exp (|x|/2 + -|x+t|) := by rw [exp_add];ring
    _ ≤ ((1+|b|)*D) * exp (|t|/2 + -(1/2)*|x+t|) := by
      apply mul_le_mul_of_nonneg_left (exp_monotone _) (by positivity)
      have h := abs_add_le (x+t) (-t)
      rw [add_neg_cancel_right,abs_neg] at h
      linarith
    _ = _ := by rw [exp_add];ring

theorem weighted {f : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D) (hc : Continuous f)
    (hf : ∀ x, |f x| ≤ D * exp (-|x|)) (b t : ℝ) :
    Integrable (fun x : ℝ => w b x * f (x+t)) ∧
      (∫ x : ℝ, |w b x * f (x+t)|) ≤ (1+|b|)*D*exp (|t|/2)*4 := by
  have hi := (halfInt.comp_add_right t).const_mul ((1+|b|)*D*exp (|t|/2))
  have hw : Integrable (fun x : ℝ => w b x * f (x+t)) :=
    hi.mono' ((w_cont b).mul (hc.comp (continuous_id'.add continuous_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact weighted_le hD hf b t x)
  refine ⟨hw,(integral_mono hw.abs hi (fun x => weighted_le hD hf b t x)).trans_eq ?_⟩
  rw [integral_const_mul, integral_add_right_eq_self (fun x : ℝ => exp (-(1/2)*|x|)), halfIntegral]

theorem weighted_all (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (k : ℕ),
      Integrable (fun x : ℝ => w b x * jet k (x+t)) ∧
      (∫ x : ℝ, |w b x * jet k (x+t)|) ≤ C * exp (|t|/2) * 24^(2*k) * (2*k).factorial := by
  obtain ⟨D,hD,h⟩ := uniform
  refine ⟨(1+|b|)*D*4, by positivity, fun t k => ?_⟩
  obtain ⟨hi,hle⟩ := weighted (D:=D*24^(2*k)*(2*k).factorial) (by positivity)
    (jet_cont k) (h (2*k)) b t
  exact ⟨hi,hle.trans_eq (by ring)⟩

end PhiCone
