import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Bridge.Annulus
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Counts.Result

/- Integrated size of an annular wave and of its discrepancy majorant. -/

open Finset MeasureTheory Filter
noncomputable section
namespace Annulus.Bridge

set_option maxHeartbeats 1000000 in
lemma ann_cont (m : ℕ) : Continuous (ann m) := by
  let f (x d : ℝ) := bil 1 x (x-d) + bil 1 x (x+d)
  have hc : Continuous (Function.uncurry f) := by
    change Continuous (fun p : ℝ × ℝ => bil 1 p.1 (p.1-p.2) + bil 1 p.1 (p.1+p.2))
    apply Continuous.add
    · simpa only [Function.comp_def] using
        bil_cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.1-p.2)) by fun_prop)
    · simpa only [Function.comp_def] using
        bil_cont.comp (show Continuous (fun p : ℝ × ℝ => (p.1,p.1+p.2)) by fun_prop)
  have he : ann m = fun x => ∫ d in B m..C m, f x d := by
    funext x
    rw [intervalIntegral.integral_of_le (BC m)]
    rfl
  rw [he]
  exact Leak.interval_cont (a := fun _ => B m) (b := fun _ => C m) hc continuous_const continuous_const

lemma pulse_cont (G : Finset ℝ) (m : ℕ) (h T : ℝ) :
    Continuous (pulseSum G m h T) := by
  have he := e_cont
  have ha := ann_cont m
  unfold pulseSum u
  fun_prop

def smoothMass (G : Finset ℝ) (h T : ℝ) (W : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ G, ((mult y:ℝ) * W y) * (1 + (h*u T t y)^2)⁻¹

variable {G : Finset ℝ} {T h H k : ℝ} {m : ℕ}

lemma mass_nn (h T : ℝ) {W : ℝ → ℝ} (hw : ∀ y ∈ G, 0 ≤ W y) (t : ℝ) :
    0 ≤ smoothMass G h T W t := by
  apply sum_nonneg
  intro y hy
  have := hw y hy
  positivity

lemma mass_integrable (G : Finset ℝ) (W : ℝ → ℝ) (hh : 0 < h) (ht : 1 < T) :
    Integrable (smoothMass G h T W) := by
  have hl := Real.log_pos ht
  have hi := integrable_inv_one_add_sq.comp_mul_left'
    (by positivity : h*Real.log T ≠ 0)
  apply integrable_finsetSum
  intro y _
  simp only [u,← mul_assoc h (Real.log T)]
  exact (hi.comp_sub_left y).const_mul _

lemma mass_integral (G : Finset ℝ) (W : ℝ → ℝ) (hh : 0 < h) (ht : 1 < T) :
    (∫ t : ℝ, smoothMass G h T W t) =
      (∑ y ∈ G, (mult y:ℝ) * W y) * (Real.pi / (h * Real.log T)) := by
  have hl := Real.log_pos ht
  let f (s : ℝ) := (1+s^2)⁻¹
  have hi := integrable_inv_one_add_sq.comp_mul_left'
    (by positivity : h*Real.log T ≠ 0)
  unfold smoothMass u
  simp only [← mul_assoc h (Real.log T)]
  rw [integral_finsetSum _ (fun y _ => (hi.comp_sub_left y).const_mul _),sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [integral_const_mul,integral_sub_left_eq_self (fun s => f (h*Real.log T*s)) volume y,
    Measure.integral_comp_mul_left f,show (∫ s, f s) = Real.pi from integral_univ_inv_one_add_sq,
    abs_of_pos (by positivity),smul_eq_mul]
  ring

lemma pulse_le (G : Finset ℝ) (hm : 1 ≤ m) (hh : 0 < h)
    (hs : RegularSlice m k) (T t : ℝ) :
    ‖pulseSum G m h T t‖ ≤
      (h * B m * (C m-B m) * (2*k)) * smoothMass G h T (fun _ => 1) t := by
  have hb := Bpos hm
  rw [pulseSum,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh.le).trans ?_
  rw [smoothMass,mul_sum,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [norm_mul,Complex.norm_natCast,e_norm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hb,mul_one]
  have hh' := ann_bound hs (h * u T t y)
  calc
    _ ≤ h * ((mult y:ℝ) * (B m * ((C m-B m)*(2*k)/(1+(h*u T t y)^2)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hh' hb.le) (by positivity)) hh.le
    _ = _ := by ring

theorem pulse_mass (rh : RiemannHypothesis) (hm : 1 ≤ m)
    (hk : 0 < k) (hs : RegularSlice m k) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ G : Finset ℝ, Complete T G →
      ∀ h : ℝ, 0 < h → Integrable (pulseSum G m h T) ∧
        (∫ t : ℝ, ‖pulseSum G m h T t‖) ≤ D*T := by
  let A := B m*(C m-B m)*(2*k)
  have hp := Bpos hm
  have ha : 0 < A := by
    have hc : 0 < C m-B m := by unfold C; rw [add_sub_cancel_left]; positivity
    unfold A; positivity
  refine ⟨3*A*Real.pi,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),Counts.accurate rh (le_refl (1:ℝ))] with T ht hg
  intro G hc h hh
  have ht' : 1 < T := by linarith
  have hl := Real.log_pos ht'
  have hb := pulse_le G hm hh hs T
  have hi := (mass_integrable G (fun _ => 1) hh ht').const_mul (h * B m * (C m-B m) * (2*k))
  have hI := hi.mono' (pulse_cont G m h T).aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hI,(integral_mono hI.norm hi hb).trans ?_⟩
  have htot : (∑ y ∈ G, (mult y:ℝ)) ≤ 3*T*Real.log T :=
    Counts.total_wt ht le_rfl hc (hg G hc)
  rw [integral_const_mul,mass_integral G _ hh ht']
  simp only [mul_one]
  calc
    _ ≤ (h*A) * ((3*T*Real.log T) * (Real.pi / (h * Real.log T))) := by
      rw [show h*B m*(C m-B m)*(2*k) = h*A by unfold A; ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htot (by positivity))
        (by positivity)
    _ = _ := by field_simp

lemma err_le (hm : 1 ≤ m) (hh : 0 < H) {W : ℝ → ℝ}
    (he : ∀ y ∈ G, ∀ z : ℝ, ‖sliceErr G m H T y z‖ ≤ W y/(1+z^2)) (t : ℝ) :
    ‖cutDiff G m H⁻¹ T t - pulseSum G m H⁻¹ T t‖ ≤
      (2*Real.pi*H⁻¹^2*B m) * smoothMass G H⁻¹ T W t := by
  have hp := Bpos hm
  rw [error_eq hm G hh,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun y hy => ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast,e_norm,mul_one]
  exact (mul_le_mul_of_nonneg_left (he y hy _) (by positivity)).trans_eq (by ring)

end Annulus.Bridge
