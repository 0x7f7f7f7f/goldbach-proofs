import Conjectures.TriangleLogSaving.Ze02.Vertical.Shift

/- The transform of one Gaussian times a continuous function determines
   the function. This avoids a pointwise inversion hypothesis on a line. -/
noncomputable section
open MeasureTheory Complex Filter
open scoped FourierTransform Topology Real
namespace GridStability
namespace Gaussian

def matrix (L : ℝ → ℂ) (A h t x : ℝ) :=
  gaussian A h (vertical (5/4) t) * lap L (vertical (5/4) t) x

def factor (A : ℝ) : ℂ := ((π:ℂ) / A) ^ (1/2:ℂ)

def smooth (L : ℝ → ℂ) (A x : ℝ) : ℂ := exp (-(x:ℂ)^2 / (4*A)) * L x

lemma factor_ne {A : ℝ} (ha : 0 < A) : factor A ≠ 0 := by
  simp [factor, Real.pi_ne_zero, ha.ne']

lemma integrable_matrix {L : ℝ → ℂ} (hc : Continuous L)
    (hi : Integrable (lap L (vertical (5/4) 0))) {A : ℝ} (ha : 0 < A) (h : ℝ) :
    Integrable (Function.uncurry (matrix L A h)) (volume.prod volume) := by
  have ig : Integrable (fun t : ℝ => Real.exp (A*(3/4)^2) * Real.exp (-A*(t-h)^2)) :=
    ((integrable_exp_neg_mul_sq ha).comp_sub_right h).const_mul _
  refine (ig.mul_prod hi.norm).mono' (Continuous.aestronglyMeasurable ?_) ?_
  · unfold Function.uncurry matrix gaussian lap vertical
    fun_prop
  refine ae_of_all _ ?_
  rintro ⟨t,x⟩
  dsimp only [Function.uncurry, matrix, gaussian, lap, vertical]
  rw [norm_mul, norm_mul, norm_mul, norm_exp, norm_exp, norm_exp]
  apply le_of_eq
  congr 1
  · rw [← Real.exp_add]
    congr 1
    simp [sq, mul_re, mul_im]
    ring
  · congr 2
    simp [mul_re, mul_im]

lemma matrix_integral {A : ℝ} (ha : 0 < A) (L : ℝ → ℂ) (h x : ℝ) :
    (∫ t : ℝ, matrix L A h t x) =
      factor A * (exp (-(h:ℂ)*x*I) * smooth L A x) := by
  let v : ℂ := 3/4 - h*I
  let c := (2*A*v - x)*I
  let d := A*v^2 - (3/4:ℂ)*x
  have hex (t : ℝ) : matrix L A h t x =
      exp (-(A:ℂ)*t^2 + c*t + d) * L x := by
    unfold matrix lap gaussian vertical
    rw [← mul_assoc, ← exp_add]
    congr 2
    unfold c d v
    push_cast
    ring_nf
    simp only [I_sq]
    ring
  have hc : c^2 = -(2*A*v-x)^2 := by rw [show c = _ from rfl, mul_pow, I_sq, mul_neg_one]
  have hd : d - c^2/(4 * -(A:ℂ)) = -(h:ℂ)*x*I + (-(x:ℂ)^2/(4*A)) := by
    rw [hc]
    unfold d v
    have hn := ofReal_ne_zero.mpr ha.ne'
    field_simp
    ring
  simp_rw [hex]
  rw [integral_mul_const, integral_cexp_quadratic (by simpa using ha : (-(A:ℂ)).re < 0),
    hd, neg_neg, exp_add, factor, smooth]
  ring

lemma smooth_int {L : ℝ → ℂ} (hc : Continuous L)
    (hi : Integrable (lap L (vertical (5/4) 0))) {A : ℝ} (ha : 0 < A) :
    Integrable (smooth L A) := by
  have h := (integrable_matrix hc hi ha 0).integral_prod_right
  refine (h.const_mul (factor A)⁻¹).congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.uncurry]
  rw [matrix_integral ha, inv_mul_cancel_left₀ (factor_ne ha)]
  simp

lemma formula {L : ℝ → ℂ} (hc : Continuous L)
    (hi : Integrable (lap L (vertical (5/4) 0))) {A : ℝ} (ha : 0 < A) (h : ℝ) :
    (∫ t : ℝ, gaussian A h (vertical (5/4) t) *
      (∫ x : ℝ, lap L (vertical (5/4) t) x)) =
    factor A * (∫ x : ℝ, exp (-(h:ℂ)*x*I) * smooth L A x) := by
  simp_rw [← integral_const_mul]
  refine (integral_integral_swap (integrable_matrix hc hi ha h)).trans ?_
  exact integral_congr_ae (ae_of_all _ (matrix_integral ha L h))

lemma even_of_fourier {g : ℝ → ℂ} (hc : Continuous g) (hi : Integrable g)
    (he : ∀ h : ℝ, (∫ x : ℝ, exp (-(h:ℂ)*x*I) * g x) =
      ∫ x : ℝ, exp (-((-h:ℝ):ℂ)*x*I) * g x) (x : ℝ) : g (-x) = g x := by
  let d : ℝ → ℂ := fun t => g (-t) - g t
  have hd : Continuous d := by unfold d; fun_prop
  have hid : Integrable d := hi.comp_neg.sub hi
  have hz : 𝓕 d = 0 := by
    funext t
    let h := 2*π*t
    let e (a x : ℝ) := exp (-(a:ℂ)*x*I)
    have hei (k : ℝ → ℂ) (hk : Integrable k) :
        Integrable (fun x => e h x * k x) := by
      refine hk.norm.mono' ((Continuous.aestronglyMeasurable (f := e h)
        (by unfold e; fun_prop)).mul hk.aestronglyMeasurable) ?_
      exact ae_of_all _ fun u => by simp [e, norm_exp, mul_re, mul_im]
    have hneg : (∫ u : ℝ, e h u * g (-u)) = ∫ u : ℝ, e (-h) u * g u := by
      rw [← integral_neg_eq_self _ volume]
      simp [e]
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp_rw [smul_eq_mul, show ∀ u : ℝ, exp ((-2*π*u*t:ℝ)*I) = e h u by
      intro u; unfold e h; push_cast; congr 1; ring]
    unfold d
    simp_rw [mul_sub]
    rw [integral_sub (hei _ hi.comp_neg) (hei _ hi), hneg]
    exact sub_eq_zero.mpr (he h).symm
  have hv := hd.fourierInv_fourier_eq hid (by rw [hz]; simp)
  apply sub_eq_zero.mp
  change d x = 0
  rw [← hv, hz, Real.fourierInv_eq]
  simp

end Gaussian
open Gaussian

/-- Gaussian comparison of a bilateral Laplace transform with its reflection. -/
theorem even_of_strip {L : ℝ → ℂ} {F : ℂ → ℂ} (hc : Continuous L)
    (hi : ∀ s : ℂ, line s → Integrable (lap L s) ∧ (∫ x : ℝ, lap L s x) = F s)
    (ha : AnalyticOnNhd ℂ F band) (he : ∀ s : ℂ, line s → F (1-s) = F s)
    {B : ℝ} (hB : 0 < B) (hb : ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖F s‖ ≤ Real.exp (B*(1+s.im^2))) (x : ℝ) : L (-x) = L x := by
  let A := 2*(B+1)
  have hA : 0 < A := by unfold A; positivity
  have hline (t : ℝ) : line (vertical (5/4) t) := by simp [line, vertical]
  have hint := (hi _ (hline 0)).1
  have hsym : smooth L A (-x) = smooth L A x := by
    apply even_of_fourier (by unfold smooth; fun_prop) (smooth_int hc hint hA)
    intro h
    apply mul_left_cancel₀ (factor_ne hA)
    rw [← formula hc hint hA, ← formula hc hint hA]
    simp_rw [fun t => (hi _ (hline t)).2]
    exact gaussian_shift ha he hB hb h
  unfold smooth at hsym
  rw [ofReal_neg, neg_sq] at hsym
  exact mul_left_cancel₀ (exp_ne_zero _) hsym

end GridStability
