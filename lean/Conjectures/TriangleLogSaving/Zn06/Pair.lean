import Mathlib

/- We keep the vertical line and the normalization of the inverse integral
   as parameters. The Dirichlet step uses the Möbius series as in ZE02. -/
noncomputable section
open MeasureTheory
open scoped ArithmeticFunction.Moebius
namespace OneSide

def point (a t : ℝ) : ℂ := a + t * Complex.I

def ix (z : ℂ) (x : ℝ) := Complex.exp (-z*x)

def blend (g : ℝ → ℂ) (h : ℝ → ℝ) (s : ℂ) := ∫ x, Complex.exp (s * h x) * g x

structure Pair (a : ℝ) (F : ℂ → ℂ) (U : ℝ → ℂ) : Prop where
  cont : Continuous (fun t => F (point a t))
  line : Integrable (fun t => F (point a t))
  inv : ∀ y : ℝ, (∫ t : ℝ, F (point a t) * ix (point a t) y) = U y

lemma ix_norm (a t x : ℝ) : ‖ix (point a t) x‖ = Real.exp (-a*x) := by
  simp [ix, point, Complex.norm_exp]

lemma Pair.wgt {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ}
    (p : Pair a F U) (y : ℝ) :
    Integrable (fun t : ℝ => F (point a t) * ix (point a t) y) := by
  have hc := p.cont
  have hd : Continuous (fun t => ix (point a t) y) := by unfold point ix; fun_prop
  refine (p.line.norm.mul_const (Real.exp (-a*y))).mono' (hc.mul hd).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, ix_norm]

lemma Pair.difference {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ} (p : Pair a F U) (b : ℝ) :
    Pair a (fun z => F z * (1 - ix z b)) (fun y => U y - U (y+b)) := by
  have hd : Continuous (fun t => ix (point a t) b) := by unfold ix point; fun_prop
  refine ⟨p.cont.mul (continuous_const.sub hd), ?_, ?_⟩
  · simp_rw [mul_sub, mul_one]
    exact p.line.sub (p.wgt b)
  intro y
  have h (z : ℂ) : F z * (1 - ix z b) * ix z y =
      F z * ix z y - F z * ix z (y+b) := by
    rw [ix, ix, ix, Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  simp_rw [h, integral_sub (p.wgt y) (p.wgt (y+b)), p.inv]

set_option maxHeartbeats 500000 in
lemma Pair.mix {a : ℝ} {F : ℂ → ℂ} {U : ℝ → ℂ} (p : Pair a F U)
    (g : ℝ → ℂ) (h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h)
    (hi : Integrable (fun x => Real.exp (a*h x) * ‖g x‖))
    (hc : Continuous (fun t => blend g h (point a t))) :
    Pair a (fun z => F z * blend g h z) (fun y => ∫ x, g x * U (y - h x)) := by
  have he (t x : ℝ) : ‖Complex.exp (point a t * h x) * g x‖ =
      Real.exp (a*h x) * ‖g x‖ := by simp [Complex.norm_exp,point]
  refine ⟨p.cont.mul hc, ?_, ?_⟩
  · refine (p.line.norm.mul_const (∫ x, Real.exp (a*h x) * ‖g x‖)).mono'
      (p.cont.mul hc).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [blend, he] using norm_integral_le_integral_norm (fun x => Complex.exp (point a t * h x) * g x)
  intro y
  let f := fun t x => F (point a t) * ix (point a t) y * (Complex.exp (point a t * h x) * g x)
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hfc : Continuous (Function.uncurry f) := by
      have hF := p.cont.comp (continuous_fst (X := ℝ) (Y := ℝ))
      unfold f Function.uncurry
      apply Continuous.mul (Continuous.mul hF _) _
      · unfold ix point; fun_prop
      · unfold point; fun_prop
    refine ((p.wgt y).norm.mul_prod hi).mono' hfc.aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    dsimp only [f,Function.uncurry]
    rw [norm_mul, he]
  have h1 (t : ℝ) : F (point a t) * blend g h (point a t) * ix (point a t) y =
      ∫ x, f t x := by
    unfold blend f
    rw [integral_const_mul]
    ring
  have h2 (x : ℝ) : (∫ t, f t x) = g x * U (y-h x) := by
    rw [← p.inv, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [f, ix]
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, neg_mul (point a t) (h x : ℂ), Complex.exp_neg (point a t * (h x : ℂ))]
    field_simp
  simp_rw [h1, integral_integral_swap hf, h2]

end OneSide
