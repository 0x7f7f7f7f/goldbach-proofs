import Conjectures.TriangleLogSaving.Rv03.WindowDefs
import Conjectures.TriangleLogSaving.SM12.JApproach
import Conjectures.TriangleLogSaving.SM12.JShift

open Filter Metric MeasureTheory Set Mesh12.Jensen
open scoped Topology Classical
noncomputable section

namespace TriangleRv03

/-- Each zero has a locally integrable multiple of log distance as its singular part. -/
theorem good.log_integrable {S : Set ℂ} {f : ℂ → ℂ} (h : good S f) (hc : IsCompact S) :
    IntegrableOn (fun z => Real.log ‖f z‖) S := by
  refine LocallyIntegrableOn.integrableOn_isCompact ?_ hc
  intro a ha
  obtain ⟨g, hg, hg0, hfg⟩ := (h a ha).1.analyticOrderAt_ne_top.mp (h a ha).2
  let n := analyticOrderNatAt f a
  have hv : ∀ᶠ z in 𝓝 a, ContinuousAt g z ∧ g z ≠ 0 ∧ f z = (z-a)^n * g z :=
    hg.eventually_continuousAt.and ((hg.continuousAt.eventually_ne hg0).and hfg)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  let B := closedBall a (min r 1)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hv' (z) (hz : z ∈ B) : ContinuousAt g z ∧ g z ≠ 0 ∧ f z = (z-a)^n * g z :=
    hr' (closedBall_subset_closedBall (min_le_left _ _) hz)
  have hgc : ContinuousOn g B := fun z hz => (hv' z hz).1.continuousWithinAt
  have hi : IntegrableOn (fun z => Real.log ‖g z‖) B :=
    (hgc.norm.log (fun z hz => norm_ne_zero_iff.mpr (hv' z hz).2.1)).integrableOn_compact hB
  have hk : IntegrableOn (fun z : ℂ => -(n:ℝ) * kern 1 (z-a)) B :=
    (((kern_integrable le_rfl).comp_sub_right a).const_mul _).integrableOn
  refine ⟨B, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (lt_min hr zero_lt_one)),
    (hk.add hi).congr_fun_ae ?_⟩
  filter_upwards [ae_restrict_mem hB.measurableSet,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℂ) a)] with z hz hza
  obtain ⟨_,hgn,he⟩ := hv' z hz
  have hz' : ‖z-a‖ ≤ 1 := (mem_closedBall_iff_norm.mp hz).trans (min_le_right _ _)
  have hp := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hza)
  change -(n:ℝ) * kern 1 (z-a) + Real.log ‖g z‖ = Real.log ‖f z‖
  rw [he,norm_mul,norm_pow,Real.log_mul (pow_ne_zero _ hp) (norm_ne_zero_iff.mpr hgn),
    Real.log_pow,kern,ite_eq_left hz',one_mul,Real.log_inv,neg_mul_neg]

namespace Window

def Buffered (S : Set ℂ) (w : ℂ → ℂ) :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : ℂ, w z ≠ 0 → closedBall z ρ ⊆ S

variable {S : Set ℂ} {w f : ℂ → ℂ}

theorem Buffered.support (hw : Buffered S w) : Function.support w ⊆ S := by
  obtain ⟨ρ,hρ,hb⟩ := hw
  exact fun z hz => hb z hz (mem_closedBall_self hρ.le)

theorem Buffered.compact (hw : Buffered S w) (hc : IsCompact S) : HasCompactSupport w :=
  hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hw.support hc.isClosed)

theorem trace_sum {s : Finset ℂ} (hs : ∀ z, z ∈ s ↔ z ∈ S ∧ f z = 0) (w : ℂ → ℂ) :
    trace S w f = ∑ z ∈ s, (analyticOrderNatAt f z : ℂ) * w z := by
  unfold trace
  rw [finsum_eq_sum_of_support_subset _ (s := s)]
  · exact Finset.sum_congr rfl fun z hz => ite_eq_left ((hs z).mp hz).1
  · intro z hz
    rw [Function.mem_support] at hz
    by_cases h : z ∈ S
    · refine (hs z).mpr ⟨h, apply_eq_zero_of_analyticOrderNatAt_ne_zero ?_⟩
      exact fun e => hz (by simp [h,e])
    · exact False.elim (hz (by simp [h]))

def logField (S : Set ℂ) (f : ℂ → ℂ) : ℂ → ℝ :=
  S.indicator (fun z => Real.log ‖f z‖)

def pair (w : ℂ → ℂ) (l : ℂ → ℝ) (r : ℝ) : ℂ :=
  (∫ z : ℂ, (l z : ℂ) * (Real.circleAverage w z r - w z)) / (mass r : ℂ)

def Represents (w : ℂ → ℂ) (l : ℂ → ℝ) (x : ℂ) :=
  Integrable l ∧ Tendsto (pair w l) (𝓝[>] 0) (𝓝 x)

/-- Jensen's trace limit in shifted form. For measurable parameter dependence we need the
continuous-weight version of SM12.JApproach, without any second difference hypothesis. -/
theorem represents_trace (hS : IsCompact S) (hw : Continuous w)
    (hb : Buffered S w) (hf : good S f) : Represents w (logField S f) (trace S w f) := by
  have hcomp := hb.compact hS
  have hi : Integrable (logField S f) :=
    (hf.log_integrable hS).integrable_indicator hS.measurableSet
  refine ⟨hi,?_⟩
  obtain ⟨s,hs⟩ := roots hS hf
  obtain ⟨ρ,hρ,hball⟩ := hb
  let n := fun a => (analyticOrderNatAt f a : ℂ)
  let V := fun (r : ℝ) (a : ℂ) => (∫ z : ℂ, (kern r (z-a):ℂ) * w z) / (mass r:ℂ)
  have hlim : Tendsto (fun r => ∑ a ∈ s, n a * V r a) (𝓝[>] 0)
      (𝓝 (trace S w f)) := by
    rw [trace_sum hs]
    exact tendsto_finsetSum _ fun a _ => tendsto_const_nhds.mul (approx w hw a)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min hρ zero_lt_one)] with r hr
  have h₀ := hr.1
  have h₁ := hr.2.le.trans (min_le_right _ _)
  have h₂ := hr.2.le.trans (min_le_left _ _)
  let g := logField S f
  have hae : ∀ᵐ z : ℂ, z ∉ (s : Set ℂ) := s.finite_toSet.countable.ae_notMem volume
  have he : (∫ z : ℂ, ((Real.circleAverage g z r - g z : ℝ):ℂ)*w z) =
      ∫ z : ℂ, ∑ a ∈ s, n a * ((kern r (z-a):ℂ) * w z) := by
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    by_cases hzw : w z = 0
    · simp [hzw]
    have hsub := (closedBall_subset_closedBall (x := z) h₂).trans (hball z hzw)
    have hzS := hsub (mem_closedBall_self h₀.le)
    have hzf : f z ≠ 0 := fun eq => hz ((hs z).mpr ⟨hzS,eq⟩)
    have hav : Real.circleAverage g z r =
        Real.circleAverage (fun a => Real.log ‖f a‖) z r := by
      apply Real.circleAverage_congr_sphere
      intro a ha
      rw [abs_of_pos h₀] at ha
      exact indicator_of_mem (hsub (sphere_subset_closedBall ha)) _
    have hg : g z = Real.log ‖f z‖ := indicator_of_mem hzS _
    rw [hav, hg, Mesh12.Jensen.identity hf hs h₀ hsub hzf]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
  have hs' : (∫ z : ℂ, ∑ a ∈ s, n a * ((kern r (z-a):ℂ) * w z)) =
      ∑ a ∈ s, n a * ∫ z : ℂ, (kern r (z-a):ℂ) * w z := by
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · exact fun a _ => (approx_integrable w hw a h₀ h₁).const_mul _
  change (∑ a ∈ s, n a * V r a) = pair w g r
  rw [pair,← (shift w hw hcomp g hi r).2,he,hs',Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => (mul_div_assoc _ _ _).symm

variable {l k : ℂ → ℝ} {x y : ℂ}

theorem Represents.add (hx : Represents w l x) (hy : Represents w k y)
    (hw : Continuous w) (hc : HasCompactSupport w) : Represents w (l+k) (x+y) := by
  refine ⟨hx.1.add hy.1, (hx.2.add hy.2).congr' (Eventually.of_forall fun r => ?_)⟩
  simp only [pair,Pi.add_apply,Complex.ofReal_add,add_mul]
  rw [← add_div,integral_add (shift_int w hw hc l hx.1 r) (shift_int w hw hc k hy.1 r)]

theorem Represents.sub (hx : Represents w l x) (hy : Represents w k y)
    (hw : Continuous w) (hc : HasCompactSupport w) : Represents w (l-k) (x-y) := by
  refine ⟨hx.1.sub hy.1, (hx.2.sub hy.2).congr' (Eventually.of_forall fun r => ?_)⟩
  simp only [pair,Pi.sub_apply,Complex.ofReal_sub,sub_mul]
  rw [← sub_div,integral_sub (shift_int w hw hc l hx.1 r) (shift_int w hw hc k hy.1 r)]

/-- The same constant bounds all finite signed combinations of traces. -/
theorem Represents.bound (hx : Represents w l x) {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r) (hw : diffBound A w)
    (hs : MeasurableSet S) (p : ℂ → ℝ) (he : ∀ z, l z = S.indicator p z) :
    ‖x‖ ≤ A / b * ∫ z in S, |p z| := by
  have eq : (∫ z, |l z|) = ∫ z in S, |p z| := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    dsimp only
    rw [he]
    by_cases hz : z ∈ S <;> simp [hz]
  rw [← eq]
  have hp : 0 ≤ ∫ z, |l z| := integral_nonneg fun _ => abs_nonneg _
  apply le_of_tendsto hx.2.norm
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
  have hrm := hm r hr.1 hr.2.le
  have hmr := (show 0 < b * r^2 by have := hr.1; positivity).trans_le hrm
  rw [pair,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hmr,div_le_iff₀ hmr]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ (∫ z, |l z|) * (A * r^2) := by
      rw [← integral_mul_const]
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hx.1.abs.mul_const _)
      apply ae_of_all
      intro z
      dsimp only
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (second hw.1 hw.2 hr.1 hr.2.le z) (abs_nonneg _)
    _ = A / b * (∫ z, |l z|) * (b * r^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hrm (by positivity)

structure Estimates (S : Set ℂ) (w : ℂ → ℂ) (B : ℝ) : Prop where
  single : ∀ {f : ℂ → ℂ}, good S f →
    ‖trace S w f‖ ≤ B * ∫ z in S, |Real.log ‖f z‖|
  edge : ∀ {f g : ℂ → ℂ}, good S f → good S g →
    ‖trace S w f - trace S w g‖ ≤ B * ∫ z in S, |Real.log ‖f z‖ - Real.log ‖g z‖|
  mixed : ∀ {a b c d : ℂ → ℂ}, good S a → good S b → good S c → good S d →
    ‖trace S w a + trace S w d - (trace S w b + trace S w c)‖ ≤
      B * ∫ z in S, |Real.log ‖a z‖ + Real.log ‖d z‖ - (Real.log ‖b z‖ + Real.log ‖c z‖)|

theorem estimates {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r) (hw : diffBound A w)
    (hs : IsCompact S) (h : Buffered S w) : Estimates S w (A/b) := by
  have hc := h.compact hs
  have ht {f : ℂ → ℂ} (hf : good S f) := represents_trace hs hw.1 h hf
  constructor
  · intro f hf
    exact (ht hf).bound hA hb hm hw hs.measurableSet _ fun _ => rfl
  · intro f g hf hg
    apply ((ht hf).sub (ht hg) hw.1 hc).bound hA hb hm hw hs.measurableSet
    intro z
    by_cases hz : z ∈ S <;> simp [logField,hz]
  · intro a d e f ha hd he hf
    apply (((ht ha).add (ht hf) hw.1 hc).sub
      ((ht hd).add (ht he) hw.1 hc) hw.1 hc).bound hA hb hm hw hs.measurableSet
    intro z
    by_cases hz : z ∈ S <;> simp [logField,hz]

end Window
end TriangleRv03
