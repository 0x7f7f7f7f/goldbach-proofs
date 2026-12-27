import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Smooth
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Forms

open MeasureTheory Finset
open scoped ContDiff FourierTransform
noncomputable section
namespace Annulus.Random

variable {T h : ℝ} {f W : ℝ → ℝ}

lemma Smooth.int_ft (hf : Smooth f) (h : ℝ) : Integrable (ft f h) := by
  have hc : HasCompactSupport (tilt f h) := by
    have ht := hf.tilt_supp h 0
    rw [iteratedDeriv_zero] at ht
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ht
  exact (𝓕 (hc.toSchwartzMap (hf.tilt_diff h))).integrable

set_option maxHeartbeats 1000000 in
lemma Smooth.inv (hf : Smooth f) (h u : ℝ) :
    (∫ s : ℝ, ft f h s * e (freq s*u)) = tilt f h u := by
  have ht : Integrable (tilt f h) := by simpa using hf.int_tilt h 0
  have he := congrFun ((hf.tilt_diff h).continuous.fourierInv_fourier_eq ht (hf.int_ft h)) u
  rw [Real.fourierInv_eq'] at he
  refine (integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)).trans he
  rw [RCLike.inner_apply,starRingEnd_apply,star_trivial,smul_eq_mul,mul_comm (ft f h s)]
  have hz : e (freq s*u) = Complex.exp ((2*Real.pi*(u*s):ℝ) * Complex.I) := by
    unfold e freq; push_cast; congr 1; ring
  rw [hz]; rfl

lemma int_phase {g : ℝ → ℂ} (hg : Integrable g) {p : ℝ → ℝ} (hp : Continuous p) :
    Integrable (fun s => g s * e (p s)) :=
  hg.mul_bdd (e_cont.comp hp).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => (e_norm _).le)

def outer (W : ℝ → ℝ) (h a s : ℝ) : ℂ :=
  (Real.exp (-a) : ℂ) * (ft W h s * e (freq s / h * a))

lemma Smooth.int_outer (hw : Smooth W) (h a : ℝ) : Integrable (outer W h a) :=
  (int_phase (hw.int_ft h) (p := fun s => freq s / h * a)
    (by unfold freq; fun_prop)).const_mul _

lemma Smooth.outer_inv (hw : Smooth W) (h a r : ℝ) :
    (∫ s : ℝ, outer W h a s * e (freq s / h * r)) =
      (Real.exp (-a) : ℂ) * tilt W h ((r+a)/h) := by
  rw [← hw.inv _ ((r+a)/h),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only [outer]
  rw [mul_assoc,mul_assoc,← e_add,
    show freq s / h * a + freq s / h * r = freq s * ((r+a)/h) by ring]

def stage (T : ℝ) (f : ℝ → ℝ) (u : ℝ) : Toss T → ℂ :=
  mix (ft f 2) (fun s => bandPoly T u (freq s))

def stageCoeff (f : ℝ → ℝ) (draw : Toss T) (m n : ℕ) :=
  baseCoeff draw m n * tilt f 2 (x T m)

lemma Smooth.stage_exp (hf : Smooth f) (u : ℝ) (draw : Toss T) :
    Defined (ft f 2) (fun s => bandPoly T u (freq s)) ∧
    stage T f u draw =
      ∑ m ∈ ds T, ∑ n ∈ ds T, stageCoeff f draw m n * e (u*(x T n-x T m)) := by
  let p (draw : Toss T) (m n : ℕ) := baseCoeff draw m n * e (u * (x T n - x T m))
  have he (s : ℝ) (draw : Toss T) :
      ft f 2 s * bandPoly T u (freq s) draw =
      ∑ m ∈ ds T, ∑ n ∈ ds T, p draw m n * (ft f 2 s * e (freq s * x T m)) := by
    simp only [bandPoly,poly_expand,mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by unfold p; ring
  have hi (draw : Toss T) (m n : ℕ) :
      Integrable (fun s => p draw m n * (ft f 2 s * e (freq s * x T m))) :=
    (int_phase (hf.int_ft 2) (p := fun s => freq s * x T m) (by unfold freq; fun_prop)).const_mul _
  constructor
  · intro η
    simp_rw [he]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hi η m n
  · unfold stage mix
    simp_rw [he]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun n _ => hi draw m n)]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => hi draw m n)]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,hf.inv]
    unfold p stageCoeff
    ring

def blend (T : ℝ) (f W : ℝ → ℝ) (h a : ℝ) : Toss T → ℂ :=
  mix (outer W h a) (fun s => stage T f (freq s/h))

def weight (f W : ℝ → ℝ) (h T a : ℝ) (m n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius m : ℝ) * f (x T m) *
    W ((x T n - x T m + a) / h) / (Real.sqrt m * Real.sqrt n)

lemma untilt (f W : ℝ → ℝ) (hh : 0 < h) (a : ℝ) (draw : Toss T) (m n : ℕ) :
    stageCoeff f draw m n *
      ((Real.exp (-a) : ℂ) * tilt W h ((x T n - x T m + a)/h)) =
      (weight f W h T a m n : ℂ) * (star (chip draw m) * chip draw n) := by
  have he : Real.exp (-(x T m)) * Real.exp (-(x T n)) * Real.exp (2*x T m) *
      Real.exp (-a) * Real.exp (h*((x T n-x T m+a)/h)) = 1 := by
    rw [mul_div_cancel₀ _ hh.ne',← Real.exp_add,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,show -x T m + -x T n + 2*x T m + -a + (x T n-x T m+a) = 0 by ring,
      Real.exp_zero]
  unfold stageCoeff baseCoeff weight tilt radius
  push_cast
  rw [← one_mul ((ArithmeticFunction.moebius m : ℂ) * _ * _ / _),
    ← Complex.ofReal_one,← he]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma blend_exp (hf : Smooth f) (hw : Smooth W) (hh : 0 < h) (a : ℝ) (draw : Toss T) :
    Defined (outer W h a) (fun s => stage T f (freq s/h)) ∧
    blend T f W h a draw = ∑ m ∈ ds T, ∑ n ∈ ds T,
      (weight f W h T a m n : ℂ) * (star (chip draw m) * chip draw n) := by
  have he (s : ℝ) (draw : Toss T) :
      outer W h a s * stage T f (freq s/h) draw =
      ∑ m ∈ ds T, ∑ n ∈ ds T, stageCoeff f draw m n *
        (outer W h a s * e (freq s/h * (x T n-x T m))) := by
    rw [(hf.stage_exp _ draw).2]
    simp only [mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun n _ => by ring
  have hi (draw : Toss T) (m n : ℕ) :
      Integrable (fun s => stageCoeff f draw m n *
        (outer W h a s * e (freq s/h * (x T n-x T m)))) :=
    (int_phase (hw.int_outer h a) (p := fun s => freq s/h * (x T n-x T m))
      (by unfold freq; fun_prop)).const_mul _
  constructor
  · intro η
    simp_rw [he]
    exact integrable_finsetSum _ fun m _ => integrable_finsetSum _ fun n _ => hi η m n
  · unfold blend mix
    simp_rw [he]
    rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ fun n _ => hi draw m n)]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_finsetSum _ (fun n _ => hi draw m n)]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,hw.outer_inv,untilt f W hh]

end Annulus.Random
