import Conjectures.TriangleLogSaving.Rv01.KernelObserve

/-! A single positive majorant controls the product error even if the
    two evaluation points coincide. -/
noncomputable section
namespace TriangleRv01.LogKernel
open MeasureTheory Filter Set
open PrimeRows (X μ)
open Many (Tune)
open scoped Classical

def lg (z : ℂ) : ℂ := (Real.log ‖z‖ : ℂ)

lemma second_log (pair : Bool) (w : ℂ) : ‖second pair lg w‖ ≤ 24 * size w := by
  cases pair
  · change ‖test 0 w‖ ≤ _
    rw [norm_test]
    linarith [size_one w]
  · simpa only [second,ite_true,lg,Complex.norm_real,Real.norm_eq_abs] using log_size w

lemma second_tail (hd : Decay) {T : ℝ} (hT : 0 ≤ T) {w : ℂ} (hw : w ≠ 0)
    (pair : Bool) : ‖second pair lg w - second pair (smooth T) w‖ ≤
      6000 * Real.exp (-T/48) * size w := by
  cases pair
  · simp only [second,Bool.false_eq_true,ite_false,sub_self,norm_zero]
    have : 0 ≤ size w := zero_le_one.trans (size_one w)
    positivity
  · exact tail hd hT hw

lemma point (hd : Decay) {H : ℝ} (hH : 1000000 ≤ H) {z w : ℂ}
    (hz : z ≠ 0) (hw : w ≠ 0) (pair : Bool) :
    ‖lg z * second pair lg w - smooth (cut H) z * second pair (smooth (cut H)) w‖ ≤
      tiny H 996 * (weight z + weight w) := by
  let T := cut H
  let R := Real.exp (-T/48)
  have hT : 0 ≤ T := cut_nn (by linarith)
  have hs : 0 ≤ size w := zero_le_one.trans (size_one w)
  have hu : size z * size w ≤ weight z + weight w := by
    nlinarith [size_sq hz,size_sq hw,sq_nonneg (size z - size w),sq_nonneg (size z + size w)]
  have hn : 0 ≤ size z * size w := mul_nonneg (zero_le_one.trans (size_one z)) hs
  have he (a b c d : ℂ) : a*b-c*d = (a-c)*b+c*(b-d) := by ring
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  have hl : ‖lg z - smooth T z‖ ≤ 6000*R*size z := tail hd hT hz
  have hr := second_tail hd hT hw pair
  have hp : 0 ≤ 6000*R := by unfold R;positivity
  calc
    _ ≤ 6000*R*size z * (24 * size w) + (4*T) * (6000*R*size w) :=
      (add_le_add (mul_le_mul hl (second_log pair w) (norm_nonneg _) ((norm_nonneg _).trans hl))
        (mul_le_mul (smooth_le hT z) hr (norm_nonneg _) (by positivity)))
    _ ≤ 6000*R*size z * (24 * size w) + (4*T) * (6000*R*(size z * size w)) := by
      gcongr
      exact le_mul_of_one_le_left hs (size_one z)
    _ = (6000 * (24 + 4 * T)) * R * (size z * size w) := by ring
    _ ≤ _ := mul_le_mul (cut_factor hH) hu hn (tiny_nn (by linarith) _)

variable {c : Case} {q : ℕ} {d : Tune} {a : ℝ} {j : ℕ} {z w : ℂ}

lemma sixth {H : ℝ} (h : 1000000 ≤ H) : (1 + H^4 + H^4) + (1 + H^4 + H^4) ≤ H^6 := by
  have h1 : 1 ≤ H := by linarith
  have h4 : 1 ≤ H^4 := one_le_pow₀ h1
  calc
    _ ≤ 6 * H^4 := by linarith
    _ ≤ H^2 * H^4 := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = H^6 := by ring

lemma reg_weight (hr : c.Regular) (hj : j < c.K) (hq : c.adjacent q)
    (d : Tune) (ha : a ∈ Icc (0:ℝ) (3/5)) (hz : z ∈ c.sheetAt j) :
    (∀ᵐ x ∂μ c.K, c.wave q d a x z ≠ 0) ∧
    Integrable (fun x => weight (c.wave q d a x z)) (μ c.K) ∧
    (∫ x, weight (c.wave q d a x z) ∂μ c.K) ≤ 1 + c.H^4 + c.H^4 := by
  obtain ⟨hn,hb,hi,hu⟩ := (hr j hj q hq d a ha).2.2.2 z hz
  let _ := cube_prob c.K
  have hs : Integrable (fun x => ‖c.wave q d a x z‖ ^ 2) (μ c.K) :=
    ((wave_cont c d z q a).norm.pow 2).integrableOn_Icc
  have h1 : Integrable (fun _ => (1:ℝ)) (μ c.K) := integrable_const _
  refine ⟨hn, (h1.add hs).add hi, ?_⟩
  unfold weight
  have hh : Integrable (fun x => 1 + ‖c.wave q d a x z‖ ^ 2) (μ c.K) := h1.add hs
  rw [integral_add hh hi,integral_add h1 hs,integral_const]
  simpa using add_le_add (add_le_add (le_refl (1:ℝ)) hu) hb

lemma lg_meas : Measurable lg := by
  unfold lg
  fun_prop

lemma second_meas (pair : Bool) : Measurable (second pair lg) := by
  cases pair
  · exact (test_cont 0).measurable
  · exact lg_meas

lemma second_cont (T : ℝ) (pair : Bool) : Continuous (second pair (smooth T)) := by
  cases pair
  · exact test_cont 0
  · exact continuous_smooth _

lemma avg_diff (hd : Decay) (hH : 1000000 ≤ c.H) (hr : c.Regular)
    (hj : j < c.K) (hq : c.adjacent q) (d : Tune) (ha : a ∈ Icc (0:ℝ) (3/5))
    (hz : z ∈ c.sheetAt j) (hw : w ∈ c.sheetAt j) (pair : Bool) :
    ‖avg c d z w q a lg (second pair lg) -
      avg c d z w q a (smooth (cut c.H)) (second pair (smooth (cut c.H)))‖ ≤ tiny c.H 990 := by
  obtain ⟨hn,hi,hb⟩ := reg_weight hr hj hq d ha hz
  obtain ⟨hn',hi',hb'⟩ := reg_weight hr hj hq d ha hw
  let U := fun x => c.wave q d a x z
  let V := fun x => c.wave q d a x w
  let T := cut c.H
  let F := fun x => lg (U x) * second pair lg (V x)
  let G := fun x => smooth T (U x) * second pair (smooth T) (V x)
  let A := fun x => tiny c.H 996 * (weight (U x) + weight (V x))
  have hu : Continuous U := wave_cont c d z q a
  have hv : Continuous V := wave_cont c d w q a
  have hf : Measurable F :=
    (lg_meas.comp hu.measurable).mul ((second_meas pair).comp hv.measurable)
  have hg : Continuous G := ((continuous_smooth T).comp hu).mul ((second_cont T pair).comp hv)
  have hg' : Integrable G (μ c.K) := hg.integrableOn_Icc
  have hm : ∀ᵐ x ∂μ c.K, ‖F x - G x‖ ≤ A x := by
    filter_upwards [hn,hn'] with x hx hy
    exact point hd hH hx hy pair
  have hiA : Integrable A (μ c.K) := (hi.add hi').const_mul _
  have hiD : Integrable (fun x => F x - G x) (μ c.K) :=
    hiA.mono' (hf.sub hg.measurable).aestronglyMeasurable hm
  have hiF : Integrable F (μ c.K) :=
    (hiD.add hg').congr (Eventually.of_forall fun x => sub_add_cancel _ _)
  change ‖(∫ x, F x ∂μ c.K) - ∫ x, G x ∂μ c.K‖ ≤ _
  rw [← integral_sub hiF hg']
  refine (norm_integral_le_of_norm_le hiA hm).trans ?_
  unfold A U V
  rw [integral_const_mul,integral_add hi hi',mul_comm]
  have h1 : 1 ≤ c.H := by linarith
  exact (mul_le_mul_of_nonneg_right ((add_le_add hb hb').trans (sixth hH))
    (tiny_nn h1 _)).trans (pay h1 (by decide))

end TriangleRv01.LogKernel
end
