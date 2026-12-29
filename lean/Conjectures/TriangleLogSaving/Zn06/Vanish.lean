import Conjectures.TriangleLogSaving.Zn06.Patch

noncomputable section
open MeasureTheory Filter ZE
open scoped Topology
open private ZE.lap_deriv from Conjectures.TriangleLogSaving.Ze01.Lap
namespace OneSide

def Van (T : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ s, ZE.zero s → T < |s.im| →
    0 < analyticOrderNatAt riemannZeta s ∧ divAt (lap f) (s-1/2) (analyticOrderNatAt riemannZeta s)

variable {T T₀ a δ C : ℝ} {f g k p w v : ℝ → ℝ} {B : ℂ → ℂ} {m : ℕ}

lemma fast_add (hf : fast 2 f) (hg : fast 2 g) : fast 2 (fun x => f x + g x) := by
  obtain ⟨hc,A,hA,ha⟩ := hf
  obtain ⟨hd,D,hD,hb⟩ := hg
  refine ⟨hc.add hd,A+D,by positivity,fun x => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha x) (hb x))

lemma fast_scale (hf : fast 2 f) {b : ℝ} (hb : 0 < b) : fast 2 (fun x => b*f x) := by
  obtain ⟨hc,A,hA,ha⟩ := hf
  refine ⟨continuous_const.mul hc,b*A,by positivity,fun x => ?_⟩
  rw [abs_mul,abs_of_pos hb,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha x) hb.le

lemma fast_int (hf : fast 2 f) : Integrable f := by
  have h := (lap_int hf (z := 0) (by norm_num)).norm
  apply (integrable_norm_iff hf.1.aestronglyMeasurable).mp
  simpa using h

lemma fast_paid (hf : fast 2 f) : Integrable (paid f) := by
  have h := (lap_int hf (z := 1/2) (by norm_num)).norm
  apply (integrable_norm_iff (show Continuous (paid f) by have := hf.1; unfold paid; fun_prop).aestronglyMeasurable).mp
  refine h.congr (ae_of_all _ fun x => ?_)
  simp [paid,Complex.norm_exp]
  ring_nf
  simp

lemma lap_add (hf : fast 2 f) (hg : fast 2 g) {z : ℂ} (hz : |z.re| < 1) :
    lap (fun x => f x + g x) z = lap f z + lap g z := by
  have he : |z.re| < 2-1 := by linarith
  simp only [lap,Complex.ofReal_add,mul_add,integral_add (lap_int hf he) (lap_int hg he)]

lemma lap_scale (b : ℝ) (v : ℝ → ℝ) (z : ℂ) :
    lap (fun x => b*v x) z = (b:ℂ)*lap v z := by
  rw [lap,lap,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [Complex.ofReal_mul]; ring)

lemma root_center {s : ℂ} (hs : ZE.zero s) : |(s-1/2).re| < 1 := by
  norm_num
  rw [abs_lt]
  constructor <;> linarith [hs.1,hs.2.1]

lemma Proper.vanish (hf : Proper T₀ f) (ht : T₀ ≤ T) : Van T f := by
  intro s hs hh
  have h := hf.kill s hs (ht.trans_lt hh)
  have hz : |(s-1/2).re| < 2-1 := by linarith [root_center hs]
  have ha := lap_analytic hf.fast hz
  refine ⟨h.1,(natCast_le_analyticOrderAt ha).mp ?_⟩
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  intro j hj
  rw [ZE.lap_deriv hf.fast hz]
  exact h.2 _ hj

lemma Van.add (hf : Van T f) (hg : Van T g) (h₁ : fast 2 f) (h₂ : fast 2 g) :
    Van T (fun x => f x + g x) := by
  intro s hs hh
  obtain ⟨hp,u,hu,he⟩ := hf s hs hh
  obtain ⟨_,v,hv,hv'⟩ := hg s hs hh
  refine ⟨hp,fun z => u z + v z,hu.add hv,?_⟩
  filter_upwards [he,hv',Complex.continuous_re.abs.continuousAt.eventually
    (gt_mem_nhds (root_center hs))] with z hz hz' h
  rw [lap_add h₁ h₂ h,hz,hz',mul_add]

lemma Van.scale (hf : Van T f) (b : ℝ) : Van T (fun x => b*f x) := by
  intro s hs hh
  obtain ⟨hp,u,hu,he⟩ := hf s hs hh
  refine ⟨hp,fun z => b*u z,analyticAt_const.mul hu,?_⟩
  filter_upwards [he] with z hz
  rw [lap_scale,hz,mul_left_comm]

lemma Van.conv_right (hf : Van T f) (h₁ : fast 2 f) (h₂ : fast 2 g) : Van T (conv f g) := by
  intro s hs hh
  obtain ⟨hp,u,hu,he⟩ := hf s hs hh
  have hz : |(s-1/2).re| < 2-1 := by linarith [root_center hs]
  refine ⟨hp,fun z => u z * lap g z,hu.mul (lap_analytic h₂ hz),?_⟩
  filter_upwards [he,Complex.continuous_re.abs.continuousAt.eventually
    (gt_mem_nhds hz)] with z he' h
  rw [lap_conv (lap_int h₁ h) (lap_int h₂ h),he',mul_assoc]

lemma Van.kill (hv : Van T f) (hf : fast 2 f) (s : ℂ) (hs : ZE.zero s) (ht : T < |s.im|) :
    kills f s := yields hf hs (hv s hs ht).1 (hv s hs ht).2

lemma glued (ht : 0 < T) (ha : 0 < a) (hw : Law w (1/a)) (hk : Box k (1/a))
    (hb : Barrier δ T C m B) (hp : Patch T B k w p)
    (he : fast 2 (echo (residual w k))) :
    Van T (fun x => w x + (echo (residual w k) x + p x)) := by
  intro s hs hh
  have hi : (s-1/2).im ≠ 0 := by
    have : s.im ≠ 0 := abs_pos.mp (ht.trans hh)
    simpa using this
  have hc := root_center hs
  obtain ⟨ho,U,hU,hu⟩ := hb.zero s hs hh
  obtain ⟨V,hV,hv⟩ := eta_zero hs
  let G := fun z => lap w z * (V z * (1-lap k z) + lap k z * U z)
  refine ⟨ho,G,?_,?_⟩
  · have hka := hk.analytic (s-1/2)
    exact (hw.toBox.analytic _).mul
      ((hV.mul (analyticAt_const.sub hka)).add (hka.mul hU))
  filter_upwards [hu,hv,Complex.continuous_re.abs.continuousAt.eventually (gt_mem_nhds hc),
    Complex.continuous_im.continuousAt.eventually (eventually_ne_nhds hi)] with z hu' hv' h him
  change |z.re| < 1 at h
  change z.im ≠ 0 at him
  change eta (1/2-z) = _ at hv'
  rw [lap_add (hw.toBox.fast 2) (fast_add he hp.fast) h,lap_add he hp.fast h,hp.laplace _ h,
    echo_eq (residual_box hw ha hk) he h him,lap_residual hw hk,hv',hu']
  unfold G
  simp only [Causal.ord]
  ring

end OneSide
