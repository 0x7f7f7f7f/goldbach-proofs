import Conjectures.TriangleLogSaving.Rv01.TraceView
import Conjectures.TriangleLogSaving.Rv03.WindowSupport
import Conjectures.TriangleLogSaving.Rv03.WindowWeight
import Conjectures.TriangleLogSaving.Rv03.Geometry

noncomputable section
namespace TriangleRv01.Traces
open Filter MeasureTheory Set Mesh12.Jensen
open TriangleRv03 TriangleRv03.Window
open PrimeRows (μ)
open scoped Topology

private def radius (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

private theorem radius_lim : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall radius_pos⟩

/-- Normalized circular difference of a fixed weight, paired with the log field. -/
def kernel (w : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  (Real.circleAverage w z (radius n) - w z) / (mass (radius n) : ℂ)

private theorem kernel_meas {w : ℂ → ℂ} (hw : Continuous w) (n : ℕ) :
    Measurable (kernel w n) := by
  let r := radius n
  let ν : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have hv : Continuous (fun p : ℂ × ℝ => w (p.1 + circleMap 0 r p.2)) :=
    hw.comp (continuous_fst.add ((continuous_circleMap _ _).comp continuous_snd))
  have he : (fun z : ℂ => Real.circleAverage w z r) =
      fun z : ℂ => (2 * Real.pi)⁻¹ • ∫ a, w (z + circleMap 0 r a) ∂ν := by
    funext z
    rw [Real.circleAverage_def,intervalIntegral.integral_of_le (by positivity)]
    simp only [circleMap,zero_add,ν]
  have hm : Measurable (fun z : ℂ => Real.circleAverage w z r) := by
    rw [he]
    exact (measurable_const (a := (2 * Real.pi)⁻¹)).smul
      (hv.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  exact (hm.sub hw.measurable).div measurable_const

theorem kernel_control {A b L : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hm : ∀ r : ℝ, 0 < r → r ≤ 1 → b*r^2 ≤ mass r) {w : ℂ → ℂ}
    (hw : diffBound (A * L^2) w) : Control (kernel w) (A/b * L^2) := by
  refine ⟨kernel_meas hw.1,?_⟩
  intro n z
  have hr := radius_pos n
  have hr' : radius n ≤ 1 := div_le_self zero_le_one (by simp)
  have hm' := hm _ hr hr'
  have hp := (show 0 < b * radius n ^ 2 by positivity).trans_le hm'
  rw [kernel,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_le_iff₀ hp]
  refine (second hw.1 hw.2 hr hr' z).trans ?_
  calc
    _ = A / b * L^2 * (b * radius n ^ 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hm' (by positivity)

theorem kernel_limit {S : Set ℂ} {w f : ℂ → ℂ}
    (hS : IsCompact S) (hw : Continuous w) (hb : Buffered S w) (hf : good S f) :
    Tendsto (fun n => ∫ z in S, (Real.log ‖f z‖ : ℂ) * kernel w n z)
      atTop (𝓝 (trace S w f)) := by
  have h := (represents_trace hS hw hb hf).2.comp radius_lim
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply,pair]
  rw [← integral_div,← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ S <;> simp [kernel,logField,hz,mul_div_assoc]

structure Family (c : Case) (j : ℕ) (A : ℝ) (k d : ℕ → ℂ → ℂ) : Prop where
  compact : IsCompact (c.sheetAt j)
  volume_le : (volume.restrict (c.sheetAt j)).real univ ≤ 100
  first : Control k (A * c.L^2)
  diag : Control d (A * c.L^2)
  formula : ∀ q, c.adjacent q → ∀ u, ∀ a ∈ Icc (0 : ℝ) (3/5),
    View (c.sheetAt j) k d (c.resp j q u a) (fun z w b => c.moment q u z w b a)

theorem exists_family :
    ∃ A : ℝ, 0 < A ∧ ∀ c : Case, c.Legal → c.Regular → ∀ j, c.inside j →
      ∃ k d, Family c j A k d := by
  obtain ⟨A,hA,hw⟩ := window_diff
  obtain ⟨b,hb,hm⟩ := mass_lower
  have hA' := zero_lt_one.trans_le hA
  refine ⟨A/b,by positivity,?_⟩
  intro c hc hr j hj
  have hjk : j < c.K := Nat.lt_trans (Nat.lt_succ_self _) hj.2
  have p := hc.time
  have hL : 100 ≤ c.L := by linarith [p.freq,p.log]
  have hs : IsCompact (c.sheetAt j) := sheet_compact (by linarith : 0 < c.L)
  have hv := (area (t := c.t) p.large p.dx p.dy hL p.freq hjk).vol
  obtain ⟨h₁,h₂,_⟩ := hw c.K c.t c.E c.L j p.large p.dx p.dy hL hjk
  have hk := kernel_control hA' hb hm h₁
  have hd := kernel_control hA' hb hm h₂
  obtain ⟨b₁,b₂,_⟩ := buffered_all (t := c.t) (j := j) hL p.dx
  refine ⟨_,_,hs,hv,hk,hd,?_⟩
  intro q hq u a ha
  let F := c.wave q u a
  obtain ⟨hF,hg,hfin,hneg⟩ := hr j hjk q hq u a ha
  obtain ⟨hi,hii⟩ := logs_integrable (H := c.H^4) hs hF
    (fun z hz => ⟨(hneg z hz).2.1,(hneg z hz).2.2.1⟩)
  have : IsFiniteMeasure (μ c.K) := finite_cube _
  refine view_of_limits hs hk hd (logs F)
    (fun x => W c.K c.t c.E c.L j (F x)) (fun x => D c.K c.t c.E c.L j (F x)) hi hii ?_ ?_
  · intro x
    rw [W_eq p.dxp b₁,interior_trim p.dxp hj.1 hj.2 (fun _ h => h)]
    exact kernel_limit hs h₁.1 b₁ (hg x)
  · intro x
    rw [D_eq p.dxp b₁ (F x) (hfin x),interior_trim p.dxp hj.1 hj.2
      (fun _ h => wtSq_support h)]
    exact kernel_limit hs h₂.1 b₂ (hg x)

end TriangleRv01.Traces
