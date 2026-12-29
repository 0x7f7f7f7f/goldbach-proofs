import Conjectures.TriangleLogSaving.Zn06.Division

/- Two-sided compact supports. The transform estimate is uniform in the real part,
   including on the unbounded half-plane used in the construction. -/
noncomputable section
open MeasureTheory Filter ZE
open scoped Topology ContDiff
namespace OneSide

structure Box (f : ℝ → ℝ) (R : ℝ) : Prop where
  cont : Continuous f
  supp : ∀ x, R < |x| → f x = 0

variable {R : ℝ} {f : ℝ → ℝ}

lemma compact {E : Type*} [Zero E] {u : ℝ → E} (h : ∀ x, R < |x| → u x = 0) :
    HasCompactSupport u := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt fun he => hx (h x he))

lemma Box.cp (h : Box f R) : HasCompactSupport f := compact h.supp

lemma Box.int (h : Box f R) : Integrable f := h.cont.integrable_of_hasCompactSupport h.cp

lemma Box.bdd (h : Box f R) : ∃ D : ℝ, 1 ≤ D ∧ ∀ x, |f x| ≤ D := by
  obtain ⟨D,hD⟩ := h.cp.exists_bound_of_continuous h.cont
  refine ⟨max 1 D, le_max_left _ _,fun x => ?_⟩
  by_cases hx : R < |x|
  · rw [h.supp x hx, abs_zero]
    exact le_max_of_le_left zero_le_one
  exact le_max_of_le_right (hD x)

lemma Box.fast (h : Box f R) (a : ℝ) : ZE.fast a f := by
  obtain ⟨D,hD,hd⟩ := h.bdd
  have hd' : 0 < D := by linarith
  refine ⟨h.cont,D * Real.exp (|a| *R), by positivity,fun x => ?_⟩
  by_cases hx : R < |x|
  · rw [h.supp x hx, abs_zero]
    positivity
  rw [mul_assoc, ← Real.exp_add]
  refine (hd x).trans (le_mul_of_one_le_right hd'.le (Real.one_le_exp_iff.mpr ?_))
  linarith [mul_le_mul_of_nonneg_right (le_abs_self a) (abs_nonneg x),
    mul_le_mul_of_nonneg_left (le_of_not_gt hx) (abs_nonneg a)]

lemma Box.analytic (h : Box f R) (z : ℂ) : AnalyticAt ℂ (lap f) z :=
  lap_analytic (h.fast (|z.re|+2)) (by linarith)

lemma Box.lap_int (h : Box f R) (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (z*x) * (f x : ℂ)) :=
  (show Continuous (fun x : ℝ => Complex.exp (z*x) * (f x : ℂ)) from
    (by have := h.cont; fun_prop)).integrable_of_hasCompactSupport
      (compact (R := R) (by intro x hx; rw [h.supp x hx]; simp))

lemma Box.bound (h : Box f R) (z : ℂ) :
    ‖lap f z‖ ≤ (∫ x, |f x|) * Real.exp (|z.re| *R) := by
  apply (norm_integral_le_of_norm_le (h.int.abs.mul_const (Real.exp (|z.re| *R)))
    (f := fun x : ℝ => Complex.exp (z*x) * (f x : ℂ)) (ae_of_all _ fun x => ?_)).trans
  · rw [integral_mul_const]
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  by_cases hx : R < |x|
  · simp [h.supp x hx]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact le_of_not_gt hx)

lemma Box.der (h : Box f R) (hd : Continuous (deriv f)) : Box (deriv f) R := by
  refine ⟨hd,fun x hx => ?_⟩
  have he : f =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)] with t ht
    exact h.supp t ht
  rw [he.deriv_eq]
  simp

lemma Box.ibp (h : Box f R) (hd : Differentiable ℝ f) (hc : Continuous (deriv f)) (z : ℂ) :
    lap (deriv f) z = -z * lap f z := by
  have hh (x : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp (z*t) * (f t : ℂ))
      (z * (Complex.exp (z*x) * (f x : ℂ)) + Complex.exp (z*x) * ((deriv f x : ℝ) : ℂ)) x := by
    refine ((((Complex.ofRealCLM.hasDerivAt).const_mul z).cexp).mul
      (hd x).hasDerivAt.ofReal_comp).congr_deriv ?_
    simp
    ring
  have hi := (h.lap_int z).const_mul z
  have hj := (h.der hc).lap_int z
  have he := integral_eq_zero_of_hasDerivAt_of_integrable hh (hi.add hj) (h.lap_int z)
  rw [integral_add hi hj, integral_const_mul] at he
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_right he

lemma Box.rapid (h : Box f R) (hd : ContDiff ℝ ∞ f) (k : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ z : ℂ, ‖lap f z‖ * ‖z‖^k ≤ D * Real.exp (|z.re| *R) := by
  induction k generalizing f with
  | zero =>
    refine ⟨max 1 (∫ x, |f x|), le_max_left _ _, fun z => ?_⟩
    rw [pow_zero,mul_one]
    exact (h.bound z).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  | succ k ih =>
    have hc : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hd).2
    obtain ⟨D,hD,he⟩ := ih (h.der hc.continuous) hc
    refine ⟨D,hD,fun z => ?_⟩
    specialize he z
    rw [h.ibp (hd.differentiable (by simp)) hc.continuous, norm_mul, norm_neg] at he
    rw [pow_succ, ← mul_assoc, mul_comm, ← mul_assoc]
    exact he

end OneSide
