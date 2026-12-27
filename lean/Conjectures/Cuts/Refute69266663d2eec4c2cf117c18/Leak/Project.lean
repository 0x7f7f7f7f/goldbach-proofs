import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Leak.Result
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Small
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Signals

open MeasureTheory Set
noncomputable section
namespace Annulus

namespace Leak

/- The spectral density before applying the probe, with the same sign
   convention for the frequency as in the annulus formula. -/
def component (M : ℝ → ℝ) (h T t y z : ℝ) : ℂ :=
  (mult y : ℂ) * e (u T t y) * ((M z : ℂ) * e (-(h*u T t y)*z))

def amplitude (G : Finset ℝ) (M : ℝ → ℝ) (h T t z : ℝ) : ℂ :=
  (h : ℂ) * ∑ y ∈ G, component M h T t y z

lemma component_cont {M : ℝ → ℝ} (hM : Continuous M) (h T t y : ℝ) :
    Continuous (component M h T t y) := by
  have he := e_cont
  unfold component
  fun_prop

lemma amplitude_cont (G : Finset ℝ) {M : ℝ → ℝ} (hM : Continuous M) (h T t : ℝ) :
    Continuous (amplitude G M h T t) := by
  unfold amplitude
  exact continuous_const.mul (continuous_finsetSum G fun y _ => component_cont hM h T t y)

lemma amplitude_integral (G : Finset ℝ) {M : ℝ → ℝ} (hM : Continuous M)
    (h T t a b : ℝ) (f : ℝ → ℂ) (hf : Continuous f) :
    (∫ z in Icc a b, amplitude G M h T t z * f z) =
      (h : ℂ) * ∑ y ∈ G, (mult y : ℂ) * e (u T t y) *
        ∫ z in Icc a b, ((M z : ℂ) * f z) * e (-(h*u T t y)*z) := by
  have hi (y : ℝ) : IntegrableOn (fun z => component M h T t y z * f z) (Icc a b) :=
    ((component_cont hM h T t y).mul hf).integrableOn_Icc
  unfold amplitude
  simp_rw [mul_assoc (h : ℂ), Finset.sum_mul]
  rw [integral_const_mul, integral_finsetSum G (f := fun y z => component M h T t y z * f z)
    (fun y _ => hi y)]
  apply congrArg (fun x : ℂ => (h : ℂ) * x)
  apply Finset.sum_congr rfl
  intro y hy
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  dsimp only [component]
  ring

lemma shifted_repr {m : ℕ} {M : ℝ → ℝ} (hs : Spectral m M)
    (G : Finset ℝ) {T h : ℝ} (ht : 1 < T) (hh : 0 < h) (t s : ℝ) :
    shiftedWave T h (pulseSum G m h T) t s =
      ∫ z in Icc (-1 : ℝ) 1, amplitude G M h T t z * e (s*z) := by
  have hL := Real.log_pos ht
  have hu (y : ℝ) : u T (t+s/(h*Real.log T)) y = u T t y - s/h := by
    unfold u
    field_simp
    ring
  have hx (y : ℝ) : h * u T (t+s/(h*Real.log T)) y = h * u T t y - s := by
    rw [hu]
    field_simp
  have hc : Continuous (fun z : ℝ => e (s*z)) :=
    e_cont.comp (by fun_prop : Continuous (fun z : ℝ => s*z))
  rw [amplitude_integral G hs.1 h T t (-1) 1 _ hc]
  unfold shiftedWave pulseSum
  rw [mul_left_comm (e (s/h)) (h : ℂ), Finset.mul_sum]
  apply congrArg (fun x : ℂ => (h : ℂ) * x)
  apply Finset.sum_congr rfl
  intro y hy
  have he : e (s/h) * ((mult y : ℂ) * e (u T (t+s/(h*Real.log T)) y)) =
      (mult y : ℂ) * e (u T t y) := by
    rw [mul_left_comm, ← e_add, hu, add_comm (s/h), sub_add_cancel]
  rw [← mul_assoc (e (s/h)), he, hs.2.2.2, hx]
  apply congrArg (fun x : ℂ => (mult y : ℂ) * e (u T t y) * x)
  apply setIntegral_congr_fun measurableSet_Icc
  intro z hz
  dsimp only
  rw [show -(h*u T t y - s)*z = s*z + -(h*u T t y)*z by ring, e_add, mul_assoc]

lemma probe_int (P : Probe) (j : ℕ) : Integrable (P.g j) := by
  refine (integrable_inv_one_add_sq.const_mul P.cost).mono'
    (P.continuous_g j).aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
  rw [← div_eq_mul_inv]
  exact P.decay j s

lemma probe_integral (P : Probe) (j : ℕ) (A : ℝ → ℂ) (hA : Continuous A) :
    (∫ s : ℝ, P.g j s * ∫ z in Icc (-1 : ℝ) 1, A z * e (s*z)) =
      ∫ z in subband, A z * (P.w j z : ℂ) := by
  have ha : Integrable A (volume.restrict (Icc (-1 : ℝ) 1)) := hA.integrableOn_Icc
  have hc : Continuous (fun p : ℝ × ℝ => P.g j p.1 * (A p.2 * e (p.1*p.2))) := by
    have he := e_cont
    have hg := P.continuous_g j
    fun_prop
  have hi : Integrable (Function.uncurry (fun s z : ℝ => P.g j s * (A z * e (s*z))))
      (volume.prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
    refine ((probe_int P j).norm.mul_prod ha.norm).mono' hc.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p => ?_
    simp only [Function.uncurry, norm_mul, e_norm, mul_one, le_refl]
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  calc
    _ = ∫ z in Icc (-1 : ℝ) 1, A z * (P.w j z : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro z hz
      dsimp only
      simp_rw [mul_left_comm (P.g j _) (A z), integral_const_mul, P.transform]
    _ = _ := by
      have hsub : subband ⊆ Icc (-1 : ℝ) 1 := by
        unfold subband
        exact Icc_subset_Icc (by norm_num) (by norm_num)
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc hsub
      intro z hz
      have hw : P.w j z = 0 := by
        by_contra hn
        exact hz.2 (P.supp j hn)
      simp [hw]

end Leak

open Leak

theorem shifted_limited {m : ℕ} {M : ℝ → ℝ} (hs : Spectral m M)
    (G : Finset ℝ) {T h : ℝ} (ht : 1 < T) (hh : 0 < h) (t : ℝ) :
    bandLimited (shiftedWave T h (pulseSum G m h T) t) :=
  ⟨amplitude G M h T t, (amplitude_cont G hs.1 h T t).integrableOn_Icc,
    shifted_repr hs G ht hh t⟩

theorem projected {m : ℕ} {M : ℝ → ℝ} (hs : Spectral m M)
    (G : Finset ℝ) {T h : ℝ} (ht : 1 < T) (hh : 0 < h)
    (P : Probe) (j : ℕ) (t : ℝ) :
    output P j T h (pulseSum G m h T) t =
      ZWave G h T t (fun z => M z * P.w j z) := by
  have hw : Continuous (fun z => (P.w j z : ℂ)) :=
    Complex.continuous_ofReal.comp (P.continuous_w j)
  unfold output
  simp_rw [shifted_repr hs G ht hh t]
  rw [probe_integral P j _ (amplitude_cont G hs.1 h T t)]
  unfold ZWave subband
  rw [amplitude_integral G hs.1 h T t _ _ _ hw]
  simp only [Complex.ofReal_mul]

end Annulus
