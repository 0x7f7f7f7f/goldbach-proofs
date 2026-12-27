import Conjectures.TriangleLogSaving.Ze02.Chirp.Dilation
import Conjectures.TriangleLogSaving.Ze02.Chirp.Generator

/- Differentiate along x exp t with x fixed, then return to the real coordinate.
   This avoids differentiating a rapidly oscillating exponential on the boundary. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace GridStability.Chirp

private lemma piece_deriv {W : ℝ → ℝ} (hd : Differentiable ℝ W) (z : ℂ) (r t : ℝ) :
    HasDerivAt (fun u : ℝ => piece W u z r) (piece (gen W) t z r) t := by
  have hs : HasDerivAt (fun u : ℝ => r - u/2) (-(1/2)) t :=
    ((hasDerivAt_id' t).div_const 2).const_sub r
  have he := (hs.div_const 2).exp
  have hw := (hd (r-t/2)).hasDerivAt.comp (h := fun u : ℝ => r - u/2) t hs
  have hh := he.fun_mul hw
  have eq : Real.exp ((r-t/2)/2) * (-(1/2)/2) * W (r-t/2) +
      Real.exp ((r-t/2)/2) * (deriv W (r-t/2) * -(1/2)) =
      Real.exp ((r-t/2)/2) * gen W (r-t/2) := by
    unfold gen
    ring
  simp only [Function.comp_apply, eq] at hh
  have hm := hh.ofReal_comp.mul_const (osc z r)
  simp only [Complex.ofReal_mul] at hm
  exact hm

private lemma along_exp {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Step W C) (x : ℝ) :
    HasDerivAt (fun t : ℝ => profile W (x * Real.exp t)) (profile (gen W) x) 0 := by
  let z := (x : ℂ)
  have hz : 0 ≤ z.im := le_rfl
  let A := C * Real.exp (1/4) * (2 + 2 * π * ‖z‖)
  have hb (r t : ℝ) (ht : t ∈ Iio (1:ℝ)) : ‖piece (gen W) t z r‖ ≤ A * tail r := by
    refine (piece_bound hC hw.next t hz le_rfl r).trans ?_
    have he : Real.exp (t/4) ≤ Real.exp (1/4) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_of_lt ht) (by norm_num))
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC.le) (by positivity)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => piece W t z) (F' := fun t => piece (gen W) t z)
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (piece_cont hw.base.cont t z).aestronglyMeasurable)
    (piece_int hC hw.base 0 hz) (piece_cont hw.next.cont 0 z).aestronglyMeasurable
    (ae_of_all _ hb) (tail_int.const_mul A)
    (ae_of_all _ fun r t _ => piece_deriv hw.diff z r t)).2
  have he : profile (gen W) x = ∫ r : ℝ, piece (gen W) 0 z r := by
    simpa only [Real.exp_zero, mul_one] using dilate (gen W) x 0
  rw [he]
  exact h.congr_of_eventuallyEq (Eventually.of_forall (dilate W x))

lemma profile_deriv {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Step W C)
    {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (profile W) (profile (gen W) x / (x:ℂ)) x := by
  have hg : HasDerivAt (fun y : ℝ => Real.log (y / x)) x⁻¹ x := by
    have h := (Real.hasDerivAt_log (by norm_num : (1:ℝ) ≠ 0)).comp_of_eq x
      ((hasDerivAt_id' x).div_const x) (div_self hx).symm
    simpa only [Function.comp_def, inv_one, one_mul, one_div] using h
  have h := (along_exp hC hw x).scomp_of_eq x hg (by simp [hx])
  rw [Complex.real_smul, Complex.ofReal_inv, mul_comm, ← div_eq_mul_inv] at h
  apply h.congr_of_eventuallyEq
  have hp : ∀ᶠ y : ℝ in 𝓝 x, 0 < y / x :=
    (continuousAt_id.div_const x).eventually (lt_mem_nhds (by simp [hx] : (0:ℝ) < x / x))
  filter_upwards [hp] with y hy
  simp only [Function.comp_apply, Real.exp_log hy, mul_div_cancel₀ _ hx]

lemma profile_second {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Step W C)
    (hv : Step (gen W) C) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv (profile W))
      ((profile (gen (gen W)) x - profile (gen W) x) / (x : ℂ)^2) x := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have h := (profile_deriv hC hv hx).div (hasDerivAt_id' x).ofReal_comp hx'
  rw [div_mul_cancel₀ _ hx', Complex.ofReal_one, mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (profile_deriv hC hw hy).deriv

end GridStability.Chirp
