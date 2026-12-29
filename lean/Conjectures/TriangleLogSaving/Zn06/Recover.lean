import Conjectures.TriangleLogSaving.Zn06.Box

/- Our frequency variable is angular frequency and our forward transform
   uses the positive sign. The real two-pi change of variable is as in ZK04. -/
noncomputable section
open MeasureTheory Filter ZE FourierTransform
open scoped Real Topology
namespace OneSide

def ang : ℝ := 2*π

lemma ang_ge : 1 ≤ ang := by unfold ang; linarith [Real.pi_gt_three]
lemma ang_pos : 0 < ang := zero_lt_one.trans_le ang_ge

lemma recover {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    {H : ℝ → ℂ} (hh : Integrable H)
    (he : ∀ t : ℝ, H t = ∫ y : ℝ, Complex.exp (t*Complex.I*(y : ℂ)) * g y) (x : ℝ) :
    (∫ t : ℝ, H t * Complex.exp (-(t*Complex.I)*(x : ℂ))) = ang * g x := by
  have hf (u : ℝ) : 𝓕 g u = H (-ang * u) := by
    rw [he,Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    unfold ang
    push_cast
    ring
  have hF : Integrable (𝓕 g) := by
    rw [funext hf]
    exact hh.comp_mul_left' (neg_ne_zero.mpr ang_pos.ne')
  have h := hi.fourier_fourierInv_eq hF hc.continuousAt (v := x)
  rw [Real.fourier_real_eq_integral_exp_smul] at h
  rw [← h, ← integral_const_mul]
  let K (t : ℝ) := H t * Complex.exp (-(t*Complex.I)*(x : ℂ))
  have hk : (∫ t, K t) = (ang : ℂ) * ∫ u : ℝ, K (ang * u) := by
    rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr ang_pos), Complex.real_smul,
      Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast ang_pos.ne'), one_mul]
  refine hk.trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [Real.fourierInv_eq_fourier_neg, hf, neg_mul_neg, smul_eq_mul]
  unfold K
  rw [mul_comm (H _)]
  congr 3
  unfold ang
  push_cast
  ring

lemma recover_pair {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ} (hu : Continuous U)
    (hi : Integrable (fun x : ℝ => Complex.exp ((a:ℂ)*x)*U x))
    (hc : Continuous (fun t => F (point a t))) (hf : Integrable (fun t => F (point a t)))
    (he : ∀ t : ℝ, F (point a t) * ang =
      ∫ y : ℝ, Complex.exp (point a t * y) * U y) : Pair a F U := by
  refine ⟨hc,hf,fun x => ?_⟩
  have h := recover (by fun_prop) hi (hf.mul_const (ang : ℂ)) (fun t => ?_) x
  · apply mul_left_cancel₀ (show (ang : ℂ) ≠ 0 from by exact_mod_cast ang_pos.ne')
    rw [← mul_one ((ang:ℂ)*U x), show (1 : ℂ) =
      Complex.exp ((a:ℂ)*x) * Complex.exp (-(a:ℂ)*x) by
        rw [← Complex.exp_add]; ring_nf; simp,
      show (ang:ℂ)*U x * _ = ang * (Complex.exp ((a:ℂ)*x)*U x) * Complex.exp (-(a:ℂ)*x)
        from by ring, ← h, ← integral_mul_const, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [ix, point, neg_add, add_mul, Complex.exp_add]
    ring
  · rw [he]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, point]
    ring_nf

lemma integrable_quad {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hc : Continuous g)
    (C : ℝ) (he : ∀ t, ‖g t‖ * (1+t^2) ≤ C) : Integrable g := by
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact he t

lemma quad_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E}
    {C : ℝ} (he : ∀ t, ‖g t‖ * (1+t^2) ≤ C) : ‖∫ t, g t‖ ≤ C*π := by
  apply (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul C)
    (f := g) (ae_of_all _ fun t => ?_)).trans
  · rw [integral_const_mul,integral_univ_inv_one_add_sq]
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact he t

end OneSide
