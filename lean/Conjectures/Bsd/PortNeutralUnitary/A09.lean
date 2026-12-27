import Conjectures.Bsd.PortNeutralUnitary.A08

-- Ported from openai/math (Apache-2.0), BSD/RADCOM at 25d68c071b48.
noncomputable section
open OAI.NumberTheory.BSD.RADCOM
open PortAuxPortNeutralUnitary
open Conjectures.Bsd.SeedC03
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03

-- C03.Slope.LawWasserstein.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable (a b : SLaw) {s t : ℝ}
variable {ι : Type*} {l : Filter ι} {f : ι → SLaw}

namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
def qdist : ℝ := ∫ r, |a.quant r - b.quant r|

lemma qdist_nonneg : 0 ≤ a.qdist b := integral_nonneg (fun _ ↦ abs_nonneg _)

lemma qdist_comm : a.qdist b = b.qdist a := by
  unfold qdist; congr 1; funext; exact abs_sub_comm ..

@[simp] lemma qdist_self : a.qdist a = 0 := by simp [qdist]

lemma qdist_int : Integrable (fun r ↦ |a.quant r - b.quant r|) volume :=
  (a.quant_int.sub b.quant_int).abs

lemma qdist_triangle (c : SLaw) : a.qdist c ≤ a.qdist b + b.qdist c := by
  rw [qdist, qdist, qdist, ← integral_add (a.qdist_int b) (b.qdist_int c)]
  exact integral_mono (a.qdist_int c) ((a.qdist_int b).add (b.qdist_int c))
    (fun r ↦ abs_sub_le _ (b.quant r) _)

lemma qdist_four (c d : SLaw) : |a.qdist b - c.qdist d| ≤ a.qdist c + b.qdist d := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [a.qdist_triangle c b, c.qdist_triangle d b, b.qdist_comm d]
  · linarith [c.qdist_triangle a d, a.qdist_triangle b d, c.qdist_comm a]

lemma TailLE.qdist {a b : SLaw} (h : a.TailLE b) (hm : a.mass = b.mass) :
    a.qdist b = b.moment - a.moment := by
  rw [SLaw.qdist, ← a.integral_quant_eq, ← b.integral_quant_eq,
    ← integral_sub b.quant_int a.quant_int]
  congr 1; funext r
  rw [abs_sub_comm]
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact abs_of_nonneg (sub_nonneg.mpr (h.quant hr))
  · rw [a.quant_of_notMem hr, b.quant_of_notMem (hm ▸ hr), sub_self, abs_zero]

lemma moment_qdist : |a.moment - b.moment| ≤ a.qdist b := by
  rw [← a.integral_quant_eq, ← b.integral_quant_eq, ← integral_sub a.quant_int b.quant_int]
  exact abs_integral_le_integral_abs

lemma integral_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    (∫ r, φ (a.quant r) - φ 0) = (∫ x, φ x ∂a.μ) - a.mass * φ 0 := by
  rw [mass, ← smul_eq_mul, ← integral_const, ← integral_sub hφ (integrable_const _)]
  exact a.integral_quant_full (f := fun x => φ x - φ 0) (hφ.sub (integrable_const _)) (by simp)

lemma integrable_quant_full {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) (h0 : φ 0 = 0) :
    Integrable (fun r ↦ φ (a.quant r)) volume := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr (a.integrable_quant hφ)
  refine h.congr (.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Ioo 0 a.mass
  · exact indicator_of_mem hr _
  · dsimp only
    rw [indicator_of_notMem hr, a.quant_of_notMem hr, h0]

lemma integrable_quant_center {φ : ℝ → ℝ} (hφ : Integrable φ a.μ) :
    Integrable (fun r ↦ φ (a.quant r) - φ 0) volume :=
  a.integrable_quant_full (φ := fun x => φ x - φ 0) (hφ.sub (integrable_const _)) (by simp)

lemma lipschitz_qdist_center {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |((∫ x, φ x ∂a.μ) - a.mass * φ 0) - ((∫ x, φ x ∂b.μ) - b.mass * φ 0)| ≤ K * a.qdist b := by
  rw [← a.integral_quant_center ha, ← b.integral_quant_center hb,
    ← integral_sub (a.integrable_quant_center ha) (b.integrable_quant_center hb),
    qdist, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  refine integral_mono ((a.integrable_quant_center ha).sub (b.integrable_quant_center hb)).abs
    ((a.qdist_int b).const_mul K) ?_
  intro r; simpa using h (a.quant r) (b.quant r)

lemma lipschitz_qdist {φ : ℝ → ℝ} {K : ℝ}
    (h : ∀ x y, |φ x - φ y| ≤ K * |x - y|)
    (ha : Integrable φ a.μ) (hb : Integrable φ b.μ) :
    |(∫ x, φ x ∂a.μ) - (∫ x, φ x ∂b.μ)| ≤
      K * a.qdist b + |a.mass - b.mass| * |φ 0| := by
  rw [← abs_mul]
  apply (abs_sub_le _ ((∫ x, φ x ∂b.μ) + (a.mass - b.mass) * φ 0) _).trans
  rw [add_sub_cancel_left]
  refine add_le_add ?_ le_rfl
  exact le_trans (le_of_eq (congrArg abs (by ring))) (a.lipschitz_qdist_center b h ha hb)

lemma call_qdist (t) :
    |a.call t - b.call t| ≤ a.qdist b + |a.mass - b.mass| * max (-t) 0 := by
  have h : ∀ x y, |max (x - t) 0 - max (y - t) 0| ≤ 1 * |x - y| := by
    intro x y; rw [one_mul]
    exact (abs_max_sub_max_le_abs ..).trans_eq (by rw [sub_sub_sub_cancel_right])
  simpa only [call, one_mul, zero_sub, abs_of_nonneg (le_max_right (-t) 0)]
    using a.lipschitz_qdist b h (a.call_int t) (b.call_int t)

lemma call_mul_qdist (c : SLaw) (t) :
    |(a * c).call t - (b * c).call t| ≤ c.mass * a.qdist b + |a.mass - b.mass| * c.call t := by
  rw [call_mul, call_mul]
  have h : ∀ x y, |c.call (t - x) - c.call (t - y)| ≤ c.mass * |x - y| := by
    intro x y; exact (c.call_lip _ _).trans_eq (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
  simpa only [sub_zero, abs_of_nonneg (c.call_nonneg t)]
    using a.lipschitz_qdist b h (a.call_mul_int c t) (b.call_mul_int c t)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
variable {a b}
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw

lemma quant_tendsto (h : Tendsto f l (𝓝 a)) {r : ℝ}
    (hr : r ≠ a.mass) (hrq : ∀ q : ℚ, r ≠ a.μ.real (Ici (q : ℝ))) :
    Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  rcases le_or_gt r 0 with hr0|hr0
  · apply tendsto_const_nhds.congr
    intro i
    exact (a.quant_of_notMem (fun he ↦ hr0.not_gt he.1)).trans
      ((f i).quant_of_notMem (fun he ↦ hr0.not_gt he.1)).symm
  rcases hr.lt_or_gt with hr'|hr'
  · have hra : r ∈ Ioo 0 a.mass := ⟨hr0,hr'⟩
    have hrf : ∀ᶠ i in l, r ∈ Ioo 0 (f i).mass := by
      filter_upwards [h.slMass.eventually (eventually_gt_nhds hr')] with i hi
      exact ⟨hr0,hi⟩
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨q, hxq, hq⟩ := exists_rat_btwn hx
      have hlt := ((a.le_quant_iff hra).mp hq.le).lt_of_ne (hrq q)
      obtain ⟨y,hxy,hyq⟩ := exists_between hxq
      have hy := hlt.trans_le (a.Ici_le_Ioi hyq)
      filter_upwards [hrf, eventually_lt_Ioi h tendsto_const_nhds hy] with i hi hi'
      exact hxy.trans_le (((f i).le_quant_iff hi).mpr (hi'.le.trans ((f i).Ioi_le_Ici _)))
    · intro x hx
      have hx' := (a.quant_lt_iff hra).mp hx
      filter_upwards [hrf, eventually_Ici_lt h tendsto_const_nhds hx'] with i hi hi'
      exact ((f i).quant_lt_iff hi).mpr hi'
  · apply tendsto_const_nhds.congr'
    filter_upwards [h.slMass.eventually (eventually_lt_nhds hr')] with i hi
    exact (a.quant_of_notMem (fun he ↦ hr'.not_gt he.2)).trans
      ((f i).quant_of_notMem (fun he ↦ hi.not_gt he.2)).symm

lemma ae_quant_tendsto (h : Tendsto f l (𝓝 a)) :
    ∀ᵐ r ∂volume, Tendsto (fun i ↦ (f i).quant r) l (𝓝 (a.quant r)) := by
  have hne (x : ℝ) : ∀ᵐ r ∂volume, r ≠ x := by simp [ae_iff]
  filter_upwards [hne a.mass, ae_all_iff.mpr (fun q : ℚ ↦ hne (a.μ.real (Ici (q : ℝ))))]
    with r hr hrq
  exact quant_tendsto h hr hrq

lemma qdist_lim (a : SLaw) : Tendsto (fun b ↦ b.qdist a) (𝓝 a) (𝓝 0) := by
  have h₁ := tendsto_id.slDev (a := a) 0
  have h₂ : Tendsto (fun b : SLaw ↦ ∫ r, |b.quant r| - |b.quant r - a.quant r|) (𝓝 a)
      (𝓝 (∫ r, |a.quant r|)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun r ↦ |a.quant r|)
      (.of_forall fun b ↦ (b.quant_int.abs.sub (b.qdist_int a)).1) _ a.quant_int.abs
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa using hr.abs.sub (hr.sub_const (a.quant r)).abs
    · filter_upwards with b
      filter_upwards with r
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq (by rw [sub_sub_cancel])
  rw [integral_abs_quant_eq] at h₂
  rw [← sub_self (a.dev 0)]
  refine (h₁.sub h₂).congr fun b ↦ ?_
  rw [integral_sub b.quant_int.abs (b.qdist_int a), integral_abs_quant_eq, id_eq, sub_sub_cancel]
  rfl

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
section
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slQdist (h : Tendsto f l (𝓝 a)) :
    Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0) :=
  (qdist_lim a).comp h

end
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma tendsto_of_qdist (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 a.mass))
    (hq : Tendsto (fun i ↦ (f i).qdist a) l (𝓝 0)) :
    Tendsto f l (𝓝 a) := by
  apply tendsto_of_call hm
  · rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ moment_qdist ..) hq
  · intro t
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_qdist ..) ?_
    simpa using hq.add ((hm.sub_const a.mass).abs.mul_const (max (-t) 0))

lemma continuous_qdist {X : Type*} [TopologicalSpace X] {f g : X → SLaw}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x ↦ (f x).qdist (g x)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ qdist_four ..) ?_
  simpa using (hf.tendsto x).slQdist.add (hg.tendsto x).slQdist

lemma qdist_eq_zero_iff (hm : a.mass = b.mass) : a.qdist b = 0 ↔ a = b := by
  refine ⟨fun h ↦ call_ext fun t ↦ ?_, by rintro rfl; simp⟩
  have := a.call_qdist b t
  rwa [h, hm, sub_self, abs_zero, zero_mul, add_zero, abs_nonpos_iff, sub_eq_zero] at this

lemma tendsto_mul (h : Tendsto f l (𝓝 a)) {g : ι → SLaw} (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun i ↦ f i * g i) l (𝓝 (a * b)) := by
  apply tendsto_of_call
  · simpa only [mass_mul] using h.slMass.mul k.slMass
  · simpa only [moment_mul] using (h.slMoment.mul k.slMass).add (h.slMass.mul k.slMoment)
  intro t
  have h₂ : Tendsto (fun i ↦ (a * g i).call t) l (𝓝 ((a * b).call t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, mul_comm a]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun _ ↦ call_mul_qdist ..) ?_
    simpa using (k.slQdist.const_mul a.mass).add
      ((k.slMass.sub_const b.mass).abs.mul_const (a.call t))
  apply h₂.congr_dist
  apply squeeze_zero (fun _ ↦ dist_nonneg)
    (fun i ↦ (show dist _ _ = |(f i * g i).call t - (a * g i).call t| by
        rw [dist_comm, Real.dist_eq]).trans_le ((f i).call_mul_qdist a (g i) t))
  simpa using (k.slMass.mul h.slQdist).add ((h.slMass.sub_const a.mass).abs.mul (k.slCall t))

instance : ContinuousMul SLaw where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ ↦
    tendsto_mul (continuous_fst.tendsto _) (continuous_snd.tendsto _)

instance : IsTopologicalSemiring SLaw where

private lemma tendsto_dilate_pos (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  apply tendsto_of_call
  · simpa using h.slMass
  · simpa using hg.mul h.slMoment
  intro t
  have e : (a.dilate c).call t = c * a.call (t / c) := by
    rw [← call_dilate _ hc.le, mul_div_cancel₀ _ hc.ne']
  rw [e]
  refine (hg.mul (h.slCall₂ (tendsto_const_nhds.div hg hc.ne'))).congr' ?_
  filter_upwards [hg.eventually (eventually_gt_nhds hc)] with i hi
  rw [← call_dilate _ hi.le, Pi.div_apply, mul_div_cancel₀ _ hi.ne']

@[simp] lemma dilate_zero (a : SLaw) : a.dilate 0 = (dirac 0).scale a.mass := by
  have hd : (a.dilate 0).dev 0 = 0 := by simpa using a.dev_dilate 0 0
  rw [dev_eq_zero] at hd
  simpa using eq_dirac hd.2 hd.1

end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
section
open PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma PortAuxPortNeutralUnitary.Filter.Tendsto.slDilate (h : Tendsto f l (𝓝 a)) {g : ι → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun i ↦ (f i).dilate (g i)) l (𝓝 (a.dilate c)) := by
  rcases lt_trichotomy 0 c with hc|hc|hc
  · exact tendsto_dilate_pos h hg hc
  · subst c
    rw [dilate_zero]
    apply tendsto_dirac_scale a.mass_nonneg
    · simpa only [mass_dilate] using h.slMass
    · have hd (a : SLaw) (c : ℝ) : (a.dilate c).dev 0 = |c| * a.dev 0 := by
        simpa only [mul_zero] using a.dev_dilate c 0
      simpa only [hd, abs_zero, zero_mul] using hg.abs.mul (h.slDev 0)
  · have hd := tendsto_dilate_pos h hg.neg (neg_pos.mpr hc)
    simpa only [Function.comp_def, dilate_neg, reflect_reflect]
      using (continuous_reflect.tendsto _).comp hd

end
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
lemma continuous_dilate {X : Type*} [TopologicalSpace X]
    {f : X → SLaw} {g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ (f x).dilate (g x)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.tendsto x).slDilate (hg.tendsto x)

lemma integrable_of_growth (a : SLaw) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) : Integrable φ a.μ :=
  ((integrable_const A).add (a.integrable.abs.const_mul B)).mono' hφ.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact h x)

lemma continuous_integral_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ ∫ x, φ x ∂a.μ) := by
  have hi (a : SLaw) := a.integrable_of_growth hφ.measurable h
  have ha : 0 ≤ A := (abs_nonneg (φ 0)).trans (by simpa using h 0)
  have hb : 0 ≤ |B| := abs_nonneg _
  have hdiff (x y : ℝ) :
      |φ x - φ y| ≤ (2 * A + (2 * |B|) * |y|) + |B| * |x - y| := by
    have h' (z : ℝ) : |φ z| ≤ A + |B| * |z| :=
      (h z).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)))
    apply (abs_sub _ _).trans
    have hxy : |x| ≤ |x - y| + |y| := by simpa using abs_sub_le x y 0
    linarith [h' x, h' y, mul_le_mul_of_nonneg_left hxy hb]
  apply continuous_iff_continuousAt.mpr
  intro a
  let F (b : SLaw) (r : ℝ) := φ (b.quant r) - φ (a.quant r)
  have iF (b) : Integrable (F b) volume :=
    ((b.integrable_quant_center (hi b)).sub (a.integrable_quant_center (hi a))).congr
      (.of_forall fun r ↦ sub_sub_sub_cancel_right ..)
  have eF (b) : (∫ r, F b r) =
      ((∫ x, φ x ∂b.μ) - b.mass * φ 0) - ((∫ x, φ x ∂a.μ) - a.mass * φ 0) := by
    rw [← b.integral_quant_center (hi b), ← a.integral_quant_center (hi a),
      ← integral_sub (b.integrable_quant_center (hi b)) (a.integrable_quant_center (hi a))]
    congr 1; funext; exact (sub_sub_sub_cancel_right ..).symm
  let G (b : SLaw) (r : ℝ) := max (|F b r| - |B| * |b.quant r - a.quant r|) 0
  have iG (b) : Integrable (G b) volume :=
    ((iF b).abs.sub ((b.qdist_int a).const_mul |B|)).sup (integrable_zero ..)
  have hG : Tendsto (fun b ↦ ∫ r, G b r) (𝓝 a) (𝓝 0) := by
    classical
    rw [← integral_zero ℝ ℝ (μ := volume)]
    let S := Ioo 0 (a.mass + 1)
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r ↦ S.indicator (fun _ ↦ 2 * A) r + (2 * |B|) * |a.quant r|)
      (.of_forall fun b ↦ (iG b).1)
    · filter_upwards [(continuous_mass.tendsto a).eventually
        (eventually_lt_nhds (lt_add_one _))] with b hm
      filter_upwards with r
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ G b r from le_max_right ..)]
      by_cases hr : r ∈ S
      · rw [indicator_of_mem hr]
        exact max_le (sub_le_iff_le_add.mpr (hdiff ..)) (by positivity)
      · have qa : a.quant r = 0 :=
          a.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans (lt_add_one _)⟩
        have qb : b.quant r = 0 :=
          b.quant_of_notMem fun h ↦ hr ⟨h.1, h.2.trans hm⟩
        simp [G, F, qa, qb, hr]
    · refine Integrable.add ?_ (a.quant_int.abs.const_mul _)
      exact (integrable_indicator_iff measurableSet_Ioo).mpr (integrable_const _)
    · filter_upwards [ae_quant_tendsto (a := a) tendsto_id] with r hr
      simpa [G, F, Function.comp_def] using
        ((((hφ.tendsto _).comp hr).sub_const (φ (a.quant r))).abs.sub
          ((hr.sub_const (a.quant r)).abs.const_mul |B|)).max (tendsto_const_nhds (x := 0))
  have hF : Tendsto (fun b ↦ ∫ r, F b r) (𝓝 a) (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have ht : Tendsto (fun b ↦ (∫ r, G b r) + |B| * b.qdist a) (𝓝 a) (𝓝 0) := by
      simpa using hG.add ((qdist_lim a).const_mul |B|)
    refine squeeze_zero (fun _ ↦ dist_nonneg) ?_ ht
    intro b
    rw [Real.dist_eq, sub_zero, qdist, ← integral_const_mul,
      ← integral_add (iG b) ((b.qdist_int a).const_mul _)]
    exact abs_integral_le_integral_abs.trans (integral_mono (iF b).abs
      ((iG b).add ((b.qdist_int a).const_mul _))
      (fun _ ↦ sub_le_iff_le_add.mp (le_max_left ..)))
  have ht := (hF.add_const ((∫ x, φ x ∂a.μ) - a.mass * φ 0)).add
    ((continuous_mass.tendsto a).mul_const (φ 0))
  simpa only [ContinuousAt, eF, zero_add, sub_add_cancel] using ht

lemma continuous_map_of_growth {φ : ℝ → ℝ} (hφ : Continuous φ)
    {A B : ℝ} (h : ∀ x, |φ x| ≤ A + B * |x|) :
    Continuous (fun a : SLaw ↦ a.map φ (a.integrable_of_growth hφ.measurable h)) := by
  rw [continuous_iff]
  constructor
  · intro t; simp only [call_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) (by fun_prop)
    intro x
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, le_abs_self (φ x), neg_le_abs t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])
  · intro t; simp only [put_map]
    apply continuous_integral_of_growth (A := A + |t|) (B := B) (by fun_prop)
    intro x
    rw [abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [h x, neg_le_abs (φ x), le_abs_self t])
      (by linarith [h x, abs_nonneg (φ x), abs_nonneg t])
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
end
end
end

-- C03.Slope.LawUI.lean
section
section
noncomputable section
open Filter Conjectures.Bsd.SeedC03.SLaw
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
variable (a b : SLaw) {s t : ℝ}
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {f g : ι → SLaw} {a b}
namespace UI

lemma mass (h : UI f l) : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M := h.1

lemma tails (h : UI f l) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε ∧ (f i).put (-t) ≤ ε := h.2 ε hε

lemma tails_eventually (h : UI f l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ i in l, (f i).call t ≤ ε ∧ (f i).put (-t) ≤ ε := by
  obtain ⟨s, hs⟩ := h.tails hε
  filter_upwards [eventually_ge_atTop s] with t ht
  filter_upwards [hs] with i hi
  exact ⟨((f i).call_antitone ht).trans hi.1,
    ((f i).put_monotone (neg_le_neg ht)).trans hi.2⟩

lemma mass_pos (h : UI f l) : ∃ M, 0 < M ∧ ∀ᶠ i in l, (f i).mass ≤ M := by
  obtain ⟨M,H⟩ := h.mass
  exact ⟨max 1 M, lt_max_of_lt_left zero_lt_one, H.mono fun _ hi ↦ le_max_of_le_right hi⟩

lemma mk' (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).call t ≤ ε)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ t, ∀ᶠ i in l, (f i).put t ≤ ε) : UI f l := by
  refine ⟨hm, fun ε hε ↦ ?_⟩
  obtain ⟨s,hs⟩ := hc ε hε
  obtain ⟨t,ht⟩ := hp ε hε
  refine ⟨max s (-t), ?_⟩
  filter_upwards [hs,ht] with i hi hj
  exact ⟨((f i).call_antitone (le_max_left ..)).trans hi,
    ((f i).put_monotone (neg_le.mp (le_max_right ..))).trans hj⟩

lemma of_tendsto (h : Tendsto f l (𝓝 a)) : UI f l := by
  apply mk'
  · exact ⟨_, (h.slMass.eventually (eventually_lt_nhds (lt_add_one _))).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.call_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((h.slCall t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := (a.put_tail.eventually (eventually_lt_nhds hε)).exists
    exact ⟨t, ((h.slPut t).eventually (eventually_lt_nhds ht)).mono fun _ hi ↦ hi.le⟩

lemma const (a : SLaw) (l : Filter ι) : UI (fun _ ↦ a) l :=
  of_tendsto tendsto_const_nhds

lemma dev (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).dev t ≤ M := by
  obtain ⟨M,hm⟩ := h.mass
  obtain ⟨s,hs⟩ := h.tails zero_lt_one
  refine ⟨2 + M * |t - s| + M * |t - -s|, ?_⟩
  filter_upwards [hm,hs] with i hi hcp
  have hc := (abs_le.mp ((f i).call_lip t s)).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  have hp := (abs_le.mp ((f i).put_lip t (-s))).2.trans
    (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  rw [← call_add_put]
  linarith [hcp.1,hcp.2]

lemma call (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).call t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (call_le_dev ..).trans hi⟩

lemma put (h : UI f l) (t) : ∃ M, ∀ᶠ i in l, (f i).put t ≤ M := by
  obtain ⟨M,hM⟩ := h.dev t
  exact ⟨M,hM.mono fun _ hi ↦ (put_le_dev ..).trans hi⟩

lemma moment (h : UI f l) : ∃ M, ∀ᶠ i in l, |(f i).moment| ≤ M := by
  obtain ⟨M,hM⟩ := h.dev 0
  exact ⟨M,hM.mono fun i hi ↦ le_trans (by simpa using (f i).le_dev 0) hi⟩

lemma comp (h : UI f l) {u : κ → ι} (hu : Tendsto u k l) : UI (fun i ↦ f (u i)) k :=
  ⟨h.mass.imp fun _ ↦ hu.eventually, fun _ hε ↦ (h.tails hε).imp fun _ ↦ hu.eventually⟩

lemma mono (h : UI f l) {l' : Filter ι} (h' : l' ≤ l) : UI f l' :=
  h.comp (tendsto_id.mono_left h')

lemma of_dom (h : UI g l)
    (he : ∀ᶠ i in l, (f i).CallLE (g i) ∧ (f i).PutLE (g i)) : UI f l :=
  ⟨h.mass.imp fun _ hM ↦ (he.and hM).mono fun _ hi ↦ hi.1.1.mass.trans hi.2,
    fun _ hε ↦ (h.tails hε).imp fun _ ht ↦ (he.and ht).mono fun _ hi ↦
      ⟨(hi.1.1 _).trans hi.2.1, (hi.1.2 _).trans hi.2.2⟩⟩

lemma congr (h : UI f l) (he : f =ᶠ[l] g) : UI g l :=
  h.of_dom (he.mono fun i hi ↦ by rw [hi]; exact ⟨.rfl,.rfl⟩)

private lemma ultrareal {u : Ultrafilter ι} {g : ι → ℝ} (hn : ∀ i, 0 ≤ g i)
    (hb : ∃ M, ∀ᶠ i in (u : Filter ι), g i ≤ M) :
    ∃ x, Tendsto g u (𝓝 x) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := 0) (b := M)).ultrafilter_le_nhds (u.map g)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), g i ∈ Icc 0 M
      from hM.mono fun i hi ↦ ⟨hn i,hi⟩))
  exact ⟨x,hx⟩

lemma ultralimit {u : Ultrafilter ι} (h : UI f u) : ∃ a, Tendsto f u (𝓝 a) := by
  obtain ⟨r,hr⟩ := ultrareal (fun i ↦ (f i).mass_nonneg) h.mass
  choose C hc using fun t ↦ ultrareal (fun i ↦ (f i).call_nonneg t) (h.call t)
  choose P hp using fun t ↦ ultrareal (fun i ↦ (f i).put_nonneg t) (h.put t)
  have hc0 (t) := ge_of_tendsto' (hc t) (fun i ↦ (f i).call_nonneg t)
  have hp0 (t) := ge_of_tendsto' (hp t) (fun i ↦ (f i).put_nonneg t)
  have hca : Antitone C := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hc _) (hc _) (fun i ↦ (f i).call_antitone hst)
  have hpm : Monotone P := fun _ _ hst ↦ le_of_tendsto_of_tendsto'
    (hp _) (hp _) (fun i ↦ (f i).put_monotone hst)
  have hm : Tendsto (fun i ↦ (f i).moment) u (𝓝 (C 0 - P 0)) := by
    simpa only [← moment_eq] using (hc 0).sub (hp 0)
  have ex : ∃ a : SLaw, a.call = C ∧ a.put = P ∧ a.mass = r ∧ a.moment = C 0 - P 0 := by
    refine exists_law (ge_of_tendsto' hr (fun i ↦ (f i).mass_nonneg)) hc0 hp0 hca hpm ?_ ?_ ?_ ?_
    · intro t
      apply tendsto_nhds_unique ((hc t).sub (hp t))
      simpa only [parity] using hm.sub (hr.mul_const t)
    · refine ⟨convex_univ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      exact le_of_tendsto_of_tendsto' (hc _) (((hc x).const_mul a).add ((hc y).const_mul b))
        (fun i ↦ (f i).call_convex.2 hx hy ha hb hab)
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hc0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hc t) (ht.mono fun _ hi ↦ hi.1)
      filter_upwards [eventually_ge_atTop t] with s hs
      exact (hca hs).trans_lt (ht'.trans_lt (half_lt_self he))
    · refine tendsto_order.mpr ⟨fun _ he ↦ .of_forall (fun _ ↦ he.trans_le (hp0 _)), fun ε he ↦ ?_⟩
      obtain ⟨t,ht⟩ := h.tails (half_pos he)
      have ht' := le_of_tendsto (hp (-t)) (ht.mono fun _ hi ↦ hi.2)
      filter_upwards [eventually_le_atBot (-t)] with s hs
      exact (hpm hs).trans_lt (ht'.trans_lt (half_lt_self he))
  obtain ⟨a,hac,hap,-⟩ := ex
  exact ⟨a,tendsto_iff.mpr (by rw [hac,hap]; exact ⟨hc,hp⟩)⟩

lemma tendsto {u : Ultrafilter ι} (h : UI f u) : Tendsto f u (𝓝 (limUnder ↑u f)) :=
  tendsto_nhds_limUnder h.ultralimit

private lemma of_ultra_directed {p : ℝ → ι → Prop} (hp : Monotone p)
    (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∃ t, ∀ᶠ i in (u : Filter ι), p t i) :
    ∃ t, ∀ᶠ i in l, p t i := by
  by_contra! hh
  let F (t) := l ⊓ 𝓟 {i | ¬p t i}
  have hd : Antitone F := fun _ _ hst ↦
    inf_le_inf le_rfl (principal_mono.mpr fun _ hi ↦ mt (hp hst _) hi)
  have : (⨅ t, F t).NeBot :=
    iInf_neBot_of_directed' hd.directed_ge (fun t ↦ frequently_iff_neBot.mp (hh t))
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le (⨅ t, F t)
  obtain ⟨t,ht⟩ := h u (hu.trans ((iInf_le F 0).trans inf_le_left))
  have hnt : ∀ᶠ i in (u : Filter ι), ¬p t i :=
    le_principal_iff.mp (hu.trans ((iInf_le F t).trans inf_le_right))
  obtain ⟨i,hi,ni⟩ := (ht.and hnt).exists
  exact ni hi

lemma of_ultra (h : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → UI f u) : UI f l := by
  constructor
  · exact of_ultra_directed (fun _ _ hst _ hi ↦ le_trans hi hst) (fun u hu ↦ (h u hu).mass)
  · intro ε he
    refine of_ultra_directed ?_ (fun u hu ↦ (h u hu).tails he)
    intro s t hst i hi
    exact ⟨((f i).call_antitone hst).trans hi.1,
      ((f i).put_monotone (neg_le_neg hst)).trans hi.2⟩

lemma iff_ultra : UI f l ↔ ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
    ∃ a, Tendsto f u (𝓝 a) :=
  ⟨fun h _ hu ↦ (h.mono hu).ultralimit,
    fun h ↦ of_ultra fun u hu ↦ (h u hu).elim fun _ ↦ of_tendsto⟩

lemma continuous (h : UI f l) {F : SLaw → SLaw} (hF : Continuous F) :
    UI (fun i ↦ F (f i)) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hF.tendsto _).comp (h.mono hu).tendsto)

lemma add (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i + g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.add (hg.mono hu).tendsto)

lemma mul (hf : UI f l) (hg : UI g l) : UI (fun i ↦ f i * g i) l :=
  of_ultra fun _ hu ↦ of_tendsto ((hf.mono hu).tendsto.mul (hg.mono hu).tendsto)

lemma of_compact {S : Set SLaw} (hS : IsCompact S) (h : ∀ᶠ i in l, f i ∈ S) : UI f l := by
  refine iff_ultra.mpr fun u hu ↦ ?_
  obtain ⟨a,-,ha⟩ := hS.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), f i ∈ S from h.filter_mono hu))
  exact ⟨a,ha⟩

lemma dirac {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI (fun i ↦ SLaw.dirac (x i)) l :=
  of_compact (isCompact_Icc.image continuous_dirac)
    (h.mono fun _ hi ↦ mem_image_of_mem _ (abs_le.mp hi))

lemma shift (hf : UI f l) {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI (fun i ↦ (f i).shift (x i)) l := hf.mul (dirac h)

lemma scale (hf : UI f l) {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, x i ≤ C) :
    UI (fun i ↦ (f i).scale (x i)) l := by
  have H : UI (fun i ↦ (1 : SLaw).scale (max (x i) 0)) l :=
    of_compact (isCompact_Icc.image (continuous_scale continuous_const continuous_id'))
      (h.mono fun _ hi ↦ mem_image_of_mem _ (show max _ 0 ∈ Icc 0 (max C 0)
        from ⟨le_max_right .., max_le_max hi le_rfl⟩))
  have e (x : ℝ) : (max x 0).toNNReal = x.toNNReal := by
    rcases le_total x 0 with h|h
    · symm; simp [h]
    · simp [max_eq_left h]
  simpa [SLaw.scale, e, smul_mul_assoc] using H.mul hf

lemma restrict (hf : UI f l) (s : ι → Set ℝ) : UI (fun i ↦ (f i).restrict (s i)) l := by
  apply hf.of_dom
  filter_upwards with i
  constructor
  · intro t
    exact setIntegral_le_integral (call_int ..) (.of_forall fun _ ↦ le_max_right ..)
  · intro t
    exact setIntegral_le_integral (put_int ..) (.of_forall fun _ ↦ le_max_right ..)

lemma sum {F : κ → ι → SLaw} {s : Finset κ} (h : ∀ j ∈ s, UI (F j) l) :
    UI (fun i ↦ ∑ j ∈ s, F j i) l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0 l
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi ↦ h _ (Finset.mem_insert_of_mem hi))
end UI

lemma ui_add_iff : UI (fun i ↦ f i + g i) l ↔ UI f l ∧ UI g l := by
  refine ⟨fun h ↦ ⟨h.of_dom ?_, h.of_dom ?_⟩, fun h ↦ h.1.add h.2⟩
  all_goals
    filter_upwards with i
    simp [CallLE, PutLE, call_nonneg, put_nonneg]

lemma isCompact_iff {S : Set SLaw} :
    IsCompact S ↔ IsClosed S ∧ UI id (𝓟 S) := by
  refine ⟨fun h ↦ ⟨h.isClosed, UI.of_compact h (mem_principal_self S)⟩, fun h ↦ ?_⟩
  rw [isCompact_iff_ultrafilter_le_nhds]
  intro u hu
  have ht := (h.2.mono hu).tendsto
  exact ⟨_, h.1.mem_of_tendsto ht (le_principal_iff.mp hu), tendsto_id'.mp ht⟩

lemma isCompact_supported (M l u : ℝ) :
    IsCompact {a : SLaw | a.mass ≤ M ∧ a.Lower l ∧ a.Upper u} := by
  rw [isCompact_iff]
  constructor
  · exact (isClosed_le continuous_mass continuous_const).inter
      ((isClosed_lower continuous_id continuous_const).inter
        (isClosed_upper continuous_id continuous_const))
  · apply UI.mk'
    · exact ⟨M, eventually_principal.mpr fun _ ha ↦ ha.1⟩
    · exact fun _ he ↦ ⟨u, eventually_principal.mpr fun a ha ↦ ha.2.2.call.trans_le he.le⟩
    · exact fun _ he ↦ ⟨l, eventually_principal.mpr fun a ha ↦ ha.2.1.put.trans_le he.le⟩

lemma isCompact_closure_range (h : UI f ⊤) : IsCompact (closure (range f)) := by
  refine isCompact_iff.mpr ⟨isClosed_closure, ?_⟩
  have lift {p : SLaw → Prop} (hp : IsClosed {a | p a})
      (hf : ∀ᶠ i in (⊤ : Filter ι), p (f i)) :
      ∀ᶠ a in 𝓟 (closure (range f)), p a :=
    mem_principal.mpr (closure_minimal (range_subset_iff.mpr (eventually_top.mp hf)) hp)
  constructor
  · obtain ⟨M,hM⟩ := h.mass
    exact ⟨M,lift (isClosed_le continuous_mass continuous_const) hM⟩
  · intro ε he
    obtain ⟨t,ht⟩ := h.tails he
    refine ⟨t,lift ?_ ht⟩
    exact (isClosed_le (continuous_call _) continuous_const).inter
      (isClosed_le (continuous_put _) continuous_const)

lemma UI.tendsto_of_unique (h : UI f l)
    (hu : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l → ∀ b, Tendsto f u (𝓝 b) → b = a) :
    Tendsto f l (𝓝 a) := by
  rw [tendsto_iff_ultrafilter]
  intro u hul
  obtain ⟨b,hb⟩ := (h.mono hul).ultralimit
  rwa [← hu u hul b hb]

lemma UI.tendsto_of_call (h : UI f l)
    (hc : ∀ t, Tendsto (fun i ↦ (f i).call t) l (𝓝 (a.call t))) :
    Tendsto f l (𝓝 a) :=
  h.tendsto_of_unique fun _ hu _ hb ↦ call_ext fun t ↦
    tendsto_nhds_unique (hb.slCall t) ((hc t).mono_left hu)

lemma UI.tendsto_zero (h : UI f l)
    (hm : Tendsto (fun i ↦ (f i).mass) l (𝓝 0)) : Tendsto f l (𝓝 0) :=
  h.tendsto_of_unique fun _ hu b hb ↦
    b.mass_eq_zero.mp (tendsto_nhds_unique hb.slMass (hm.mono_left hu))

lemma UI.of_error (h : UI g l)
    (hc : ∀ t ε, 0 < ε → ∀ᶠ i in l, (f i).call t ≤ (g i).call t + ε)
    (hp : ∀ t ε, 0 < ε → ∀ᶠ i in l, (f i).put t ≤ (g i).put t + ε) :
    UI f l := by
  refine ⟨?_, fun ε he ↦ ?_⟩
  · obtain ⟨M,hM⟩ := h.call 0
    obtain ⟨N,hN⟩ := h.put 1
    refine ⟨M + N + 2, ?_⟩
    filter_upwards [hM,hN,hc 0 1 zero_lt_one,hp 1 1 zero_lt_one] with i hi hj hc' hp'
    linarith [(f i).parity 0, (f i).parity 1, (f i).call_nonneg 1, (f i).put_nonneg 0]
  obtain ⟨t,ht⟩ := h.tails (half_pos he)
  refine ⟨t, ?_⟩
  filter_upwards [ht, hc t _ (half_pos he), hp (-t) _ (half_pos he)] with i hi hc' hp'
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

lemma UI.of_bounds {g₁ g₂ : ι → SLaw} (h₁ : UI g₁ l) (h₂ : UI g₂ l)
    (he : ∀ᶠ i in l, (f i).CallLE (g₁ i) ∧ (f i).PutLE (g₂ i)) : UI f l :=
  (h₁.add h₂).of_dom (he.mono fun i hi ↦
    ⟨hi.1.trans (by simp [CallLE, call_nonneg]),
     hi.2.trans (by simp [PutLE, put_nonneg])⟩)

lemma tail_dev_le (a : SLaw) {t : ℝ} :
    (a.restrict {x | 2 * t ≤ |x|}).dev 0 ≤ 2 * (a.call t + a.put (-t)) := by
  classical
  have hS : MeasurableSet {x : ℝ | 2 * t ≤ |x|} := measurableSet_le
    measurable_const (by fun_prop)
  rw [dev, μ_restrict, ← integral_indicator hS, call, put,
    ← integral_add (a.call_int _) (a.put_int _), ← integral_const_mul]
  refine integral_mono ((a.dev_int 0).indicator hS)
    (((a.call_int t).add (a.put_int (-t))).const_mul 2) ?_
  intro x
  simp only [indicator_apply, sub_zero, mem_ofPred_eq]
  grind

lemma calls_le_tail_dev (a : SLaw) (ht : 0 ≤ t) :
    a.call t + a.put (-t) ≤ (a.restrict {x | t ≤ |x|}).dev 0 := by
  classical
  have hS : MeasurableSet {x : ℝ | t ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  rw [dev, μ_restrict, ← integral_indicator hS, call, put, ← integral_add (a.call_int _) (a.put_int _)]
  refine integral_mono ((a.call_int t).add (a.put_int (-t))) ((a.dev_int 0).indicator hS) ?_
  intro x
  simp only [indicator_apply, sub_zero, mem_ofPred_eq]
  grind

lemma UI.tail_dev (h : UI f l) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ i in l, ((f i).restrict {x | t ≤ |x|}).dev 0 ≤ ε := by
  obtain ⟨t,ht,hcp⟩ := ((eventually_gt_atTop 0).and
    (h.tails_eventually (show 0 < ε / 4 by positivity))).exists
  refine ⟨2 * t, by positivity, ?_⟩
  filter_upwards [hcp] with i hi
  exact (tail_dev_le _).trans (by linarith [hi.1,hi.2])

lemma UI.of_tail_dev (hm : ∃ M, ∀ᶠ i in l, (f i).mass ≤ M)
    (h : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧
      ∀ᶠ i in l, ((f i).restrict {x | t ≤ |x|}).dev 0 ≤ ε) : UI f l := by
  refine ⟨hm, fun ε he ↦ ?_⟩
  obtain ⟨t,ht,hdev⟩ := h ε he
  refine ⟨t, ?_⟩
  filter_upwards [hdev] with i hi
  have hh := ((f i).calls_le_tail_dev ht.le).trans hi
  exact ⟨(le_add_of_nonneg_right (put_nonneg ..)).trans hh,
    (le_add_of_nonneg_left (call_nonneg ..)).trans hh⟩

lemma UI.dilate (hf : UI f l) {x : ι → ℝ} {C : ℝ} (h : ∀ᶠ i in l, |x i| ≤ C) :
    UI (fun i ↦ (f i).dilate (x i)) l := by
  apply UI.of_ultra
  intro u hu
  obtain ⟨r,-,hr⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (u.map x)
    (le_principal_iff.mpr (show ∀ᶠ i in (u : Filter ι), x i ∈ Icc (-C) C from
      (h.filter_mono hu).mono (fun _ hi ↦ abs_le.mp hi)))
  exact UI.of_tendsto ((hf.mono hu).tendsto.slDilate (show Tendsto x u (𝓝 r) from hr))

lemma UI.normalize (hf : UI f l) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ i in l, c ≤ (f i).mass) : UI (fun i ↦ (f i).normalize) l :=
  hf.scale (h.mono (fun _ hi ↦ inv_anti₀ hc hi))

lemma UI.reflect (hf : UI f l) : UI (fun i ↦ (f i).reflect) l :=
  hf.continuous continuous_reflect
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.SLaw
end
end
end

-- Cat.Length.Biexact.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Arr
variable {C : Sheet} [C.Length] [C.Ranked]

theorem Exact.of_rk {f g : C.Arr} (mid : f.tgt = g.src)
    (h : (Sheet.Arr.comp g f) = f.src.zero g.tgt) (hl : f.tgt.rk ≤ len f + len g) : Exact f g := by
  refine ⟨mid, eq_of_len ((comp_eq_zero_iff mid).mp h) ?_⟩
  rw [mid, add_comm, ← g.len_add_ker] at hl
  exact le_of_add_le_add_left hl

theorem Ob.flat_of_len [C.Tensor] (X : C.Ob) (c : ℝ)
    (h : ∀ f : C.Arr, len (f * X.id) = len f * c) : X.Flat := by
  intro f g p
  apply Exact.of_rk (by simp [p.mid])
  · rw [← comp_mul_id p.mid, p.comp]
    simp
  · rw [tgt_mul, Ob.tgt_id, ← Ob.len_id, id_mul, h, h, h, ← add_mul,
      Ob.len_id, p.rk_eq]

theorem biexact_of_len_mul [C.Tensor]
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.Biexact :=
  ⟨fun X => X.flat_of_len _ (h · _)⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Length.Product.lean
section
section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Cut
open Conjectures.Bsd.SeedC03.Sheet.Arr
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Cut Arr
variable {C : Sheet} [C.Tensor] [C.Rectangle] [C.Length]
  {U V W : C.Cut} {X Y : C.Ob}

theorem ProductLength.ofArr [C.Reg] (h1 : len (1 : C.Arr) = 1)
    (h : ∀ f g : C.Arr, len (f * g) = len f * len g) : C.ProductLength where
  len_one := by
    rw [← Ob.full_one, Ob.len_full, ← Ob.len_id, Ob.id_one, h1]
  len_mul hu hv := by
    rw [← Ob.im_incl hu, ← Ob.im_incl hv, ← im_mul, len_im, h, len_im, len_im]
variable [C.ProductLength]

theorem Cut.len_one : len (1 : C.Cut) = 1 := ProductLength.len_one

theorem Cut.len_mul (hu : U ≤ X.full) (hv : V ≤ Y.full) :
    len (U * V) = len U * len V := ProductLength.len_mul hu hv

theorem Ob.rk_one : (1 : C.Ob).rk = 1 := by
  rw [← Ob.len_full, full_one, Cut.len_one]

theorem Ob.rk_mul (X Y : C.Ob) : (X * Y).rk = X.rk * Y.rk := by
  rw [← Ob.len_full, full_mul, Cut.len_mul le_rfl le_rfl, Ob.len_full, Ob.len_full]

theorem Arr.len_one : len (1 : C.Arr) = 1 := by
  rw [← Ob.id_one, Ob.len_id, Ob.rk_one]

theorem Arr.len_mul (f g : C.Arr) : len (f * g) = len f * len g := by
  rw [← len_im, im_mul, Cut.len_mul f.im_le_full g.im_le_full, len_im, len_im]
namespace Cut

theorem gap_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    gap (U * W) (V * W) = gap U V * len W := by
  rw [gap_eq_sup, ← sup_mul_cut, Cut.len_mul (sup_le hu hv) hw,
    Cut.len_mul hv hw, gap_eq_sup, sub_mul]

theorem gap_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    gap (U * V) (U * W) = len U * gap V W := by
  rw [gap_eq_sup, ← mul_sup_cut, Cut.len_mul hu (sup_le hv hw),
    Cut.len_mul hu hw, gap_eq_sup, mul_sub]

theorem dist_mul_right (hu : U ≤ X.full) (hv : V ≤ X.full) (hw : W ≤ Y.full) :
    dist (U * W) (V * W) = dist U V * len W := by
  rw [dist_eq, d1_eq, gap_mul_right hu hv hw, gap_mul_right hv hu hw,
    dist_eq, d1_eq, add_mul]

theorem dist_mul_left (hu : U ≤ X.full) (hv : V ≤ Y.full) (hw : W ≤ Y.full) :
    dist (U * V) (U * W) = len U * dist V W := by
  rw [dist_eq, d1_eq, gap_mul_left hu hv hw, gap_mul_left hu hw hv,
    dist_eq, d1_eq, mul_add]
end Cut
variable [C.Ranked]

theorem ProductLength.biexact : C.Biexact :=
  biexact_of_len_mul Arr.len_mul

theorem ProductLength.flatRects : C.FlatRects where
  inf_mul hu hv hw := by
    apply eq_of_len_eq
    · exact le_inf (mul_le_mul' inf_le_left le_rfl) (mul_le_mul' inf_le_right le_rfl)
    · have h := gap_mul_right hu hv hw
      rw [gap_eq, gap_eq, sub_mul, ← Cut.len_mul hu hw] at h
      rw [Cut.len_mul (inf_le_left.trans hu) hw]
      exact (sub_right_inj.mp h).symm
  comap_mul {f Y U V} hu hv := by
    apply eq_of_len_eq
    · refine le_inf (mul_le_mul' (f.comap_le_full _) le_rfl) ?_
      simpa [Ob.comap_id, inf_of_le_left hv] using mul_le_comap_mul f Y.id U V
    · have hs : f.src.full * V ≤ (f * Y.id).src.full := by
        rw [src_mul, Ob.src_id]; exact mul_le_full le_rfl hv
      have h := (f * Y.id).gap_map hs (U * V)
      rw [map_mul_id le_rfl hv, gap_mul_right (map_le_full ..) hu hv,
        f.gap_map le_rfl, gap_eq, gap_eq, inf_of_le_right (f.comap_le_full _),
        sub_mul, ← Cut.len_mul le_rfl hv] at h
      rw [Cut.len_mul (f.comap_le_full _) hv]
      exact sub_right_inj.mp h
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end

-- Cat.Structural.Defs.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
variable {C : Sheet}

def plusSwap (X Y : C.Ob) : C.Arr :=
  (X.snd Y).pair (X.fst Y)

def plusAssoc (X Y Z : C.Ob) : C.Arr :=
  ((Sheet.Arr.comp (X.fst Y) (((Sheet.HasPlus.plus X Y)).fst Z))).pair
    (((Sheet.Arr.comp (X.snd Y) (((Sheet.HasPlus.plus X Y)).fst Z))).pair (((Sheet.HasPlus.plus X Y)).snd Z))
variable [C.Tensor]

def plusMul (X Y Z : C.Ob) : C.Arr :=
  (X.fst Y * Z.id).pair (X.snd Y * Z.id)

def mulPlus (X Y Z : C.Ob) : C.Arr :=
  (X.id * Y.fst Z).pair (X.id * Y.snd Z)
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- Cat.Tensor.Plus.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
open Arr Cut
variable {C : Sheet} [C.Tensor]
  {X Y Z : C.Ob} {f g : C.Arr}
  {U V W : C.Cut}
section
variable (X Y Z : C.Ob)

@[simp] theorem src_plusMul : (plusMul X Y Z).src = ((Sheet.HasPlus.plus X Y)) * Z := by simp [plusMul]

@[simp] theorem tgt_plusMul : (plusMul X Y Z).tgt = (Sheet.HasPlus.plus (X * Z) (Y * Z)) := by simp [plusMul] <;> rfl

theorem plusMul_on : (Sheet.Arr.On (plusMul X Y Z) (((Sheet.HasPlus.plus X Y)) * Z) ((Sheet.HasPlus.plus (X * Z) (Y * Z)))) := by exact on_iff.mpr ⟨src_plusMul X Y Z, tgt_plusMul X Y Z⟩

@[simp] theorem fst_plusMul :
    (Sheet.Arr.comp ((X * Z).fst (Y * Z)) (plusMul X Y Z)) = X.fst Y * Z.id := by
  (focus (rewrite [plusMul, fst_comp_pairP]; rotate_left; exact Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))); exact Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))); try with_reducible rfl))

@[simp] theorem snd_plusMul :
    (Sheet.Arr.comp ((X * Z).snd (Y * Z)) (plusMul X Y Z)) = X.snd Y * Z.id := by
  (focus (rewrite [plusMul, snd_comp_pair]; rotate_left; exact Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))); exact Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))

@[simp] theorem plusMul_inl :
    (Sheet.Arr.comp (plusMul X Y Z) (X.inl Y * Z.id)) = (X * Z).inl (Y * Z) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inl, snd_inl, zero_mul_arr, ← id_mul, pair_zero_right]; rotate_left; exact Eq.trans (tgt_inlP X Y) (Eq.symm (src_sndP X Y)); exact Eq.trans (tgt_inlP X Y) (Eq.symm (src_fstP X Y)); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))
  simp

@[simp] theorem plusMul_inr :
    (Sheet.Arr.comp (plusMul X Y Z) (X.inr Y * Z.id)) = (X * Z).inr (Y * Z) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_id, ← comp_mul_id,
       fst_inr, snd_inr, zero_mul_arr, ← id_mul, pair_zero_left]; rotate_left; exact Eq.trans (src_id (Y * Z)) (Eq.symm (congrArg (fun x => Y * x) (src_id Z))); exact Eq.trans (tgt_inrP X Y) (Eq.symm (src_sndP X Y)); exact Eq.trans (tgt_inrP X Y) (Eq.symm (src_fstP X Y)); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))
  simp
end
section
variable (Z X Y : C.Ob)

@[simp] theorem src_mulPlus : (mulPlus Z X Y).src = Z * ((Sheet.HasPlus.plus X Y)) := by simp [mulPlus]

@[simp] theorem tgt_mulPlus : (mulPlus Z X Y).tgt = (Sheet.HasPlus.plus (Z * X) (Z * Y)) := by simp [mulPlus] <;> rfl

theorem mulPlus_on : (Sheet.Arr.On (mulPlus Z X Y) (Z * ((Sheet.HasPlus.plus X Y))) ((Sheet.HasPlus.plus (Z * X) (Z * Y)))) := by exact on_iff.mpr ⟨src_mulPlus Z X Y, tgt_mulPlus Z X Y⟩

@[simp] theorem fst_mulPlus :
    (Sheet.Arr.comp ((Z * X).fst (Z * Y)) (mulPlus Z X Y)) = Z.id * X.fst Y := by
  (focus (rewrite [mulPlus, fst_comp_pairP]; rotate_left; exact Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))); exact Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))); try with_reducible rfl))

@[simp] theorem snd_mulPlus :
    (Sheet.Arr.comp ((Z * X).snd (Z * Y)) (mulPlus Z X Y)) = Z.id * X.snd Y := by
  (focus (rewrite [mulPlus, snd_comp_pair]; rotate_left; exact Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))); exact Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))

@[simp] theorem mulPlus_inl :
    (Sheet.Arr.comp (mulPlus Z X Y) (Z.id * X.inl Y)) = (Z * X).inl (Z * Y) := by
  (focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inl, snd_inl, mul_zero_arr, ← id_mul, pair_zero_right]; rotate_left; exact Eq.trans (tgt_inlP X Y) (Eq.symm (src_sndP X Y)); exact Eq.trans (tgt_inlP X Y) (Eq.symm (src_fstP X Y)); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))
  simp

@[simp] theorem mulPlus_inr :
    (Sheet.Arr.comp (mulPlus Z X Y) (Z.id * X.inr Y)) = (Z * X).inr (Z * Y) := by
  (focus (rewrite [mulPlus, pair_comp, ← id_mul_comp, ← id_mul_comp,
       fst_inr, snd_inr, mul_zero_arr, ← id_mul, pair_zero_left]; rotate_left; exact Eq.trans (src_id (Z * Y)) (Eq.symm (congrArg (fun x => x * Y) (src_id Z))); exact Eq.trans (tgt_inrP X Y) (Eq.symm (src_sndP X Y)); exact Eq.trans (tgt_inrP X Y) (Eq.symm (src_fstP X Y)); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))
  simp
end
section
variable (X Y Z : C.Ob)

theorem plusMul_copair :
    (Sheet.Arr.comp (plusMul X Y Z) ((X.inl Y * Z.id).copair (X.inr Y * Z.id))) =
      ((Sheet.HasPlus.plus (X * Z) (Y * Z))).id := by
  (focus (rewrite [comp_copair, plusMul_inl, plusMul_inr, copair_inl_inr]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (X.inl Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inlP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (X.inr Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inrP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))); try with_reducible rfl))

theorem copair_plusMul :
    (Sheet.Arr.comp ((X.inl Y * Z.id).copair (X.inr Y * Z.id)) (plusMul X Y Z)) =
      (((Sheet.HasPlus.plus X Y)) * Z).id := by
  (focus (rewrite [plusMul, copair_pair, ← comp_mul_id, ← comp_mul_id,
       ← add_mul_arr, inl_fst_add_inr_snd, ← id_mul]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (X.inl Y) (X.fst Y)) (src_fstP X Y)) (Eq.symm (Eq.trans (src_comp (X.inr Y) (X.snd Y)) (src_sndP X Y))), Eq.trans (Eq.trans (tgt_comp (X.inl Y) (X.fst Y)) (tgt_inlP X Y)) (Eq.symm (Eq.trans (tgt_comp (X.inr Y) (X.snd Y)) (tgt_inrP X Y)))⟩; exact Eq.trans (tgt_snd X Y) (Eq.symm (src_inr X Y)); exact Eq.trans (tgt_fst X Y) (Eq.symm (src_inl X Y)); exact Eq.trans (Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul (X.inl Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_inl X Y)) (congrArg (fun x => X * x) (src_id Z))))); exact Eq.trans (Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul (X.inr Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_inr X Y)) (congrArg (fun x => Y * x) (src_id Z))))); try with_reducible rfl))

@[simp] theorem mono_plusMul : (plusMul X Y Z).Mono :=
  mono_of_left_inv ((copair_plusMul ..).trans (by rw [src_plusMul]))

@[simp] theorem epi_plusMul : (plusMul X Y Z).Epi :=
  epi_of_right_inv ((plusMul_copair ..).trans (by rw [tgt_plusMul]))

@[simp] theorem iso_plusMul : (plusMul X Y Z).Iso :=
  ⟨mono_plusMul .., epi_plusMul ..⟩

theorem inv_plusMul :
    (plusMul X Y Z).inv = (X.inl Y * Z.id).copair (X.inr Y * Z.id) :=
  (iso_plusMul ..).inv_eq_of_right (by exact Eq.trans (Eq.trans (tgt_copair (X.inl Y * Z.id) (X.inr Y * Z.id)) (Eq.trans (tgt_mul (X.inl Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inlP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))) (Eq.symm (src_plusMul X Y Z))) (by rw [plusMul_copair, tgt_plusMul])
end
section
variable (Z X Y : C.Ob)

theorem mulPlus_copair :
    (Sheet.Arr.comp (mulPlus Z X Y) ((Z.id * X.inl Y).copair (Z.id * X.inr Y))) =
      ((Sheet.HasPlus.plus (Z * X) (Z * Y))).id := by
  (focus (rewrite [comp_copair, mulPlus_inl, mulPlus_inr, copair_inl_inr]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul Z.id (X.inl Y)) (Eq.trans (congrArg (fun x => x * (X.inl Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inlP X Y)))) (Eq.symm (Eq.trans (tgt_mul Z.id (X.inr Y)) (Eq.trans (congrArg (fun x => x * (X.inr Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inrP X Y))))); try with_reducible rfl))

theorem copair_mulPlus :
    (Sheet.Arr.comp ((Z.id * X.inl Y).copair (Z.id * X.inr Y)) (mulPlus Z X Y)) =
      (Z * ((Sheet.HasPlus.plus X Y))).id := by
  (focus (rewrite [mulPlus, copair_pair, ← id_mul_comp, ← id_mul_comp,
       ← mul_add_arr, inl_fst_add_inr_snd, ← id_mul]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp (X.inl Y) (X.fst Y)) (src_fstP X Y)) (Eq.symm (Eq.trans (src_comp (X.inr Y) (X.snd Y)) (src_sndP X Y))), Eq.trans (Eq.trans (tgt_comp (X.inl Y) (X.fst Y)) (tgt_inlP X Y)) (Eq.symm (Eq.trans (tgt_comp (X.inr Y) (X.snd Y)) (tgt_inrP X Y)))⟩; exact Eq.trans (tgt_snd X Y) (Eq.symm (src_inr X Y)); exact Eq.trans (tgt_fst X Y) (Eq.symm (src_inl X Y)); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.inl Y)) (Eq.trans (congrArg (fun x => x * (X.inl Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_inl X Y))))); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.inr Y)) (Eq.trans (congrArg (fun x => x * (X.inr Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_inr X Y))))); try with_reducible rfl))

@[simp] theorem mono_mulPlus : (mulPlus Z X Y).Mono :=
  mono_of_left_inv ((copair_mulPlus ..).trans (by rw [src_mulPlus]))

@[simp] theorem epi_mulPlus : (mulPlus Z X Y).Epi :=
  epi_of_right_inv ((mulPlus_copair ..).trans (by rw [tgt_mulPlus]))

@[simp] theorem iso_mulPlus : (mulPlus Z X Y).Iso :=
  ⟨mono_mulPlus .., epi_mulPlus ..⟩

theorem inv_mulPlus :
    (mulPlus Z X Y).inv = (Z.id * X.inl Y).copair (Z.id * X.inr Y) :=
  (iso_mulPlus ..).inv_eq_of_right (by exact Eq.trans (Eq.trans (tgt_copair (Z.id * X.inl Y) (Z.id * X.inr Y)) (Eq.trans (tgt_mul Z.id (X.inl Y)) (Eq.trans (congrArg (fun x => x * (X.inl Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inlP X Y))))) (Eq.symm (src_mulPlus Z X Y))) (by rw [mulPlus_copair, tgt_mulPlus])
end

theorem plusMul_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Sheet.Arr.comp (plusMul X Y Z) ((f.pair g) * h)) = (f * h).pair (g * h) := by
  (focus (rewrite [plusMul, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pairP, snd_comp_pair, id_comp]; rotate_left; exact nh; exact nf; exact ng; exact s; exact nf; exact ng; exact Eq.trans (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_sndP X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_fstP X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))

theorem copair_mul (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    (f.copair g) * h = (Sheet.Arr.comp ((f * h).copair (g * h)) (plusMul X Y Z)) := by
  (focus (rewrite [plusMul, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← add_mul_arr, ← nf, ← ng]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f (X.fst Y)) (src_fstP X Y)) (Eq.symm (Eq.trans (src_comp g (X.snd Y)) (src_sndP X Y))), Eq.trans (Eq.trans (tgt_comp f (X.fst Y)) t) (Eq.symm (tgt_comp g (X.snd Y)))⟩; exact nh; exact Eq.trans (tgt_snd X Y) (Eq.symm ng); exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_fst X Y) (Eq.symm nf); exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul f h) (Eq.trans (congrArg (fun x => x * h.src) nf) (congrArg (fun x => X * x) nh)))); exact Eq.trans (Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (src_mul g h) (Eq.trans (congrArg (fun x => x * h.src) ng) (congrArg (fun x => Y * x) nh)))); try with_reducible rfl))
  rfl

theorem plusMul_nat (f g h : C.Arr) :
    (Sheet.Arr.comp (plusMul f.tgt g.tgt h.tgt) (((Sheet.HasPlus.plus f g)) * h)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (f * h) (g * h)))) (plusMul f.src g.src h.src)) := by
  (focus (rewrite [plus_eq_pair f g, plusMul_pair, plusMul, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; rotate_left; exact Eq.refl h.src; exact tgt_snd f.src g.src; exact tgt_id h.src; exact tgt_fst f.src g.src; exact tgt_id h.src; exact Eq.trans (Eq.trans (tgt_mul (f.src.fst g.src) h.src.id) (Eq.trans (congrArg (fun x => x * h.src.id.tgt) (tgt_fst f.src g.src)) (congrArg (fun x => f.src * x) (tgt_id h.src)))) (Eq.symm (src_mul f h)); exact Eq.trans (Eq.trans (tgt_mul (f.src.snd g.src) h.src.id) (Eq.trans (congrArg (fun x => x * h.src.id.tgt) (tgt_snd f.src g.src)) (congrArg (fun x => g.src * x) (tgt_id h.src)))) (Eq.symm (src_mul g h)); exact tgt_comp f (f.src.fst g.src); exact tgt_comp g (f.src.snd g.src); exact Eq.refl h.tgt; exact Eq.trans (Eq.trans (src_comp f (f.src.fst g.src)) (src_fstP f.src g.src)) (Eq.symm (Eq.trans (src_comp g (f.src.snd g.src)) (src_sndP f.src g.src))); try with_reducible rfl))

theorem mulPlus_pair (nf : f.tgt = X) (ng : g.tgt = Y) {h : C.Arr}
    (nh : h.tgt = Z) (s : f.src = g.src) :
    (Sheet.Arr.comp (mulPlus Z X Y) (h * (f.pair g))) = (h * f).pair (h * g) := by
  (focus (rewrite [mulPlus, pair_comp, ← comp_mul_comp, ← comp_mul_comp,
       fst_comp_pairP, snd_comp_pair, id_comp]; rotate_left; exact nh; exact nf; exact ng; exact s; exact nf; exact ng; exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_sndP X Y)); exact Eq.trans nh (Eq.symm (src_id Z)); exact Eq.trans (Eq.trans (tgt_pairP f g) (Eq.trans (congrArg (fun x => HasPlus.plus x g.tgt) nf) (congrArg (fun x => HasPlus.plus X x) ng))) (Eq.symm (src_fstP X Y)); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))

theorem mul_copair (nf : f.src = X) (ng : g.src = Y) {h : C.Arr}
    (nh : h.src = Z) (t : f.tgt = g.tgt) :
    h * (f.copair g) = (Sheet.Arr.comp ((h * f).copair (h * g)) (mulPlus Z X Y)) := by
  (focus (rewrite [mulPlus, copair_pair, ← comp_mul_comp, ← comp_mul_comp, comp_id,
       ← mul_add_arr, ← nf, ← ng]; rotate_left; exact par_iff.mpr ⟨Eq.trans (Eq.trans (src_comp f (X.fst Y)) (src_fstP X Y)) (Eq.symm (Eq.trans (src_comp g (X.snd Y)) (src_sndP X Y))), Eq.trans (Eq.trans (tgt_comp f (X.fst Y)) t) (Eq.symm (tgt_comp g (X.snd Y)))⟩; exact nh; exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_snd X Y) (Eq.symm ng); exact Eq.trans (tgt_id Z) (Eq.symm nh); exact Eq.trans (tgt_fst X Y) (Eq.symm nf); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (Eq.trans (src_mul h f) (Eq.trans (congrArg (fun x => x * f.src) nh) (congrArg (fun x => Z * x) nf)))); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (Eq.trans (src_mul h g) (Eq.trans (congrArg (fun x => x * g.src) nh) (congrArg (fun x => Z * x) ng)))); try with_reducible rfl))
  rfl

theorem mulPlus_nat (h f g : C.Arr) :
    (Sheet.Arr.comp (mulPlus h.tgt f.tgt g.tgt) (h * ((Sheet.HasPlus.plus f g)))) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (h * f) (h * g)))) (mulPlus h.src f.src g.src)) := by
  (focus (rewrite [plus_eq_pair f g, mulPlus_pair, mulPlus, plus_pair, ← comp_mul_comp,
       ← comp_mul_comp, comp_id]; rotate_left; exact Eq.refl h.src; exact tgt_id h.src; exact tgt_snd f.src g.src; exact tgt_id h.src; exact tgt_fst f.src g.src; exact Eq.trans (Eq.trans (tgt_mul h.src.id (f.src.fst g.src)) (Eq.trans (congrArg (fun x => x * (f.src.fst g.src).tgt) (tgt_id h.src)) (congrArg (fun x => h.src * x) (tgt_fst f.src g.src)))) (Eq.symm (src_mul h f)); exact Eq.trans (Eq.trans (tgt_mul h.src.id (f.src.snd g.src)) (Eq.trans (congrArg (fun x => x * (f.src.snd g.src).tgt) (tgt_id h.src)) (congrArg (fun x => h.src * x) (tgt_snd f.src g.src)))) (Eq.symm (src_mul h g)); exact tgt_comp f (f.src.fst g.src); exact tgt_comp g (f.src.snd g.src); exact Eq.refl h.tgt; exact Eq.trans (Eq.trans (src_comp f (f.src.fst g.src)) (src_fstP f.src g.src)) (Eq.symm (Eq.trans (src_comp g (f.src.snd g.src)) (src_sndP f.src g.src))); try with_reducible rfl))

theorem plusMul_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Sheet.Arr.On f X X')) (ng : (Sheet.Arr.On g Y Y')) (nh : (Sheet.Arr.On h Z Z')) :
    (Sheet.Arr.comp (plusMul X' Y' Z') (((Sheet.HasPlus.plus f g)) * h)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (f * h) (g * h)))) (plusMul X Y Z)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, plusMul_nat, nf.src, ng.src, nh.src]

theorem tgt_plusMul_ext (nf : f.tgt = ((Sheet.HasPlus.plus X Y)) * Z) (ng : g.tgt = ((Sheet.HasPlus.plus X Y)) * Z)
    (hl : (Sheet.Arr.comp (X.fst Y * Z.id) f) = (Sheet.Arr.comp (X.fst Y * Z.id) g))
    (hr : (Sheet.Arr.comp (X.snd Y * Z.id) f) = (Sheet.Arr.comp (X.snd Y * Z.id) g)) : f = g := by
  apply (mono_plusMul X Y Z).cancel (by exact Eq.trans nf (Eq.symm (src_plusMul X Y Z))) (by exact Eq.trans ng (Eq.symm (src_plusMul X Y Z)))
  (focus (rewrite [plusMul, pair_comp, pair_comp, hl, hr]; rotate_left; exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))

theorem src_plusMul_ext (nf : f.src = ((Sheet.HasPlus.plus X Y)) * Z) (ng : g.src = ((Sheet.HasPlus.plus X Y)) * Z)
    (hl : (Sheet.Arr.comp f (X.inl Y * Z.id)) = (Sheet.Arr.comp g (X.inl Y * Z.id)))
    (hr : (Sheet.Arr.comp f (X.inr Y * Z.id)) = (Sheet.Arr.comp g (X.inr Y * Z.id))) : f = g := by
  apply (iso_plusMul X Y Z).inv.epi.cancel (by exact Eq.trans (Eq.trans (tgt_inv (plusMul X Y Z)) (src_plusMul X Y Z)) (Eq.symm nf)) (by exact Eq.trans (Eq.trans (tgt_inv (plusMul X Y Z)) (src_plusMul X Y Z)) (Eq.symm ng))
  (focus (rewrite [inv_plusMul, comp_copair, comp_copair, hl, hr]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul (X.inl Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inlP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (X.inr Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inrP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))); exact Eq.trans (Eq.trans (tgt_mul (X.inl Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inlP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z)))) (Eq.symm (Eq.trans (tgt_mul (X.inr Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_inrP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (tgt_id Z))))); try with_reducible rfl))

theorem mulPlus_nat_on {X' Y' Z' : C.Ob} {h : C.Arr}
    (nf : (Sheet.Arr.On f X X')) (ng : (Sheet.Arr.On g Y Y')) (nh : (Sheet.Arr.On h Z Z')) :
    (Sheet.Arr.comp (mulPlus Z' X' Y') (h * ((Sheet.HasPlus.plus f g)))) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (h * f) (h * g)))) (mulPlus Z X Y)) := by
  rw [← nf.tgt, ← ng.tgt, ← nh.tgt, mulPlus_nat, nf.src, ng.src, nh.src]

theorem tgt_mulPlus_ext (nf : f.tgt = Z * ((Sheet.HasPlus.plus X Y))) (ng : g.tgt = Z * ((Sheet.HasPlus.plus X Y)))
    (hl : (Sheet.Arr.comp (Z.id * X.fst Y) f) = (Sheet.Arr.comp (Z.id * X.fst Y) g))
    (hr : (Sheet.Arr.comp (Z.id * X.snd Y) f) = (Sheet.Arr.comp (Z.id * X.snd Y) g)) : f = g := by
  apply (mono_mulPlus Z X Y).cancel (by exact Eq.trans nf (Eq.symm (src_mulPlus Z X Y))) (by exact Eq.trans ng (Eq.symm (src_mulPlus Z X Y)))
  (focus (rewrite [mulPlus, pair_comp, pair_comp, hl, hr]; rotate_left; exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))

theorem src_mulPlus_ext (nf : f.src = Z * ((Sheet.HasPlus.plus X Y))) (ng : g.src = Z * ((Sheet.HasPlus.plus X Y)))
    (hl : (Sheet.Arr.comp f (Z.id * X.inl Y)) = (Sheet.Arr.comp g (Z.id * X.inl Y)))
    (hr : (Sheet.Arr.comp f (Z.id * X.inr Y)) = (Sheet.Arr.comp g (Z.id * X.inr Y))) : f = g := by
  apply (iso_mulPlus Z X Y).inv.epi.cancel (by exact Eq.trans (Eq.trans (tgt_inv (mulPlus Z X Y)) (src_mulPlus Z X Y)) (Eq.symm nf)) (by exact Eq.trans (Eq.trans (tgt_inv (mulPlus Z X Y)) (src_mulPlus Z X Y)) (Eq.symm ng))
  (focus (rewrite [inv_mulPlus, comp_copair, comp_copair, hl, hr]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul Z.id (X.inl Y)) (Eq.trans (congrArg (fun x => x * (X.inl Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inlP X Y)))) (Eq.symm (Eq.trans (tgt_mul Z.id (X.inr Y)) (Eq.trans (congrArg (fun x => x * (X.inr Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inrP X Y))))); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.inl Y)) (Eq.trans (congrArg (fun x => x * (X.inl Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inlP X Y)))) (Eq.symm (Eq.trans (tgt_mul Z.id (X.inr Y)) (Eq.trans (congrArg (fun x => x * (X.inr Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_inrP X Y))))); try with_reducible rfl))

theorem im_copair_mul (t : f.tgt = g.tgt) (h : C.Arr) :
    ((f.copair g) * h).im = (f * h).im ⊔ (g * h).im := by
  (focus (rewrite [copair_mul rfl rfl rfl t, (epi_plusMul ..).im_comp, im_copair]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul f h) (congrArg (fun x => x * h.tgt) t)) (Eq.symm (tgt_mul g h)); exact Eq.trans (tgt_plusMul f.src g.src h.src) (Eq.symm (Eq.trans (src_copairP (f * h) (g * h)) (Eq.trans (congrArg (fun x => HasPlus.plus x (g * h).src) (src_mul f h)) (congrArg (fun x => HasPlus.plus (f.src * h.src) x) (src_mul g h))))); try with_reducible rfl))

theorem ker_pair_mul (s : f.src = g.src) (h : C.Arr) :
    ((f.pair g) * h).ker = (f * h).ker ⊓ (g * h).ker := by
  (focus (rewrite [← (mono_plusMul f.tgt g.tgt h.tgt).ker_comp,
       plusMul_pair, ker_pair]; rotate_left; exact Eq.trans (Eq.trans (src_mul f h) (congrArg (fun x => x * h.src) s)) (Eq.symm (src_mul g h)); exact Eq.refl f.tgt; exact Eq.refl g.tgt; exact Eq.refl h.tgt; exact s; exact Eq.trans (Eq.trans (tgt_mul (f.pair g) h) (congrArg (fun x => x * h.tgt) (tgt_pairP f g))) (Eq.symm (src_plusMul f.tgt g.tgt h.tgt)); try with_reducible rfl))

theorem map_plusMul_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (plusMul X Y Z).map ((X.box Y U V) * W) =
      (X * Z).box (Y * Z) (U * W) (V * W) := by
  rw [box, sup_mul_cut, map_sup,
      ← map_mul_id hu hw,
      ← map_mul_id hv hw,
      ← map_comp, ← map_comp, plusMul_inl, plusMul_inr]
  rfl

theorem im_mul_copair (t : f.tgt = g.tgt) (h : C.Arr) :
    (h * (f.copair g)).im = (h * f).im ⊔ (h * g).im := by
  (focus (rewrite [mul_copair rfl rfl rfl t, (epi_mulPlus ..).im_comp, im_copair]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul h f) (congrArg (fun x => h.tgt * x) t)) (Eq.symm (tgt_mul h g)); exact Eq.trans (tgt_mulPlus h.src f.src g.src) (Eq.symm (Eq.trans (src_copairP (h * f) (h * g)) (Eq.trans (congrArg (fun x => HasPlus.plus x (h * g).src) (src_mul h f)) (congrArg (fun x => HasPlus.plus (h.src * f.src) x) (src_mul h g))))); try with_reducible rfl))

theorem ker_mul_pair (s : f.src = g.src) (h : C.Arr) :
    (h * (f.pair g)).ker = (h * f).ker ⊓ (h * g).ker := by
  (focus (rewrite [← (mono_mulPlus h.tgt f.tgt g.tgt).ker_comp,
       mulPlus_pair, ker_pair]; rotate_left; exact Eq.trans (Eq.trans (src_mul h f) (congrArg (fun x => h.src * x) s)) (Eq.symm (src_mul h g)); exact Eq.refl f.tgt; exact Eq.refl g.tgt; exact Eq.refl h.tgt; exact s; exact Eq.trans (Eq.trans (tgt_mul h (f.pair g)) (congrArg (fun x => h.tgt * x) (tgt_pairP f g))) (Eq.symm (src_mulPlus h.tgt f.tgt g.tgt)); try with_reducible rfl))

theorem map_mulPlus_box [C.Rectangle] (hu : U ≤ X.full) (hv : V ≤ Y.full)
    (hw : W ≤ Z.full) :
    (mulPlus Z X Y).map (W * (X.box Y U V)) =
      (Z * X).box (Z * Y) (W * U) (W * V) := by
  rw [box, mul_sup_cut, map_sup,
      ← map_id_mul hw hu,
      ← map_id_mul hw hv,
      ← map_comp, ← map_comp, mulPlus_inl, mulPlus_inr]
  rfl

theorem mulPlus_swap (X Y Z : C.Ob) :
    (Sheet.Arr.comp (mulPlus Z X Y) (((Sheet.HasPlus.plus X Y)).swap Z)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (X.swap Z) (Y.swap Z)))) (plusMul X Y Z)) := by
  (focus (rewrite [mulPlus, pair_comp, plusMul, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_fstP, src_id, src_sndP]; rotate_left; exact tgt_snd X Y; exact tgt_id Z; exact tgt_fst X Y; exact tgt_id Z; exact Eq.trans (Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z)))) (Eq.symm (src_swap X Z)); exact Eq.trans (Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z)))) (Eq.symm (src_swap Y Z)); exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))

theorem plusMul_swap (Z X Y : C.Ob) :
    (Sheet.Arr.comp (plusMul X Y Z) (Z.swap ((Sheet.HasPlus.plus X Y)))) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (Z.swap X) (Z.swap Y)))) (mulPlus Z X Y)) := by
  (focus (rewrite [plusMul, pair_comp, mulPlus, plus_pair,
       swap_nat_of_tgt, swap_nat_of_tgt, src_id, src_fstP, src_sndP]; rotate_left; exact tgt_id Z; exact tgt_snd X Y; exact tgt_id Z; exact tgt_fst X Y; exact Eq.trans (Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y)))) (Eq.symm (src_swap Z X)); exact Eq.trans (Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y)))) (Eq.symm (src_swap Z Y)); exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))

@[simp] theorem plusMul_one (X Y : C.Ob) :
    plusMul X Y 1 = ((Sheet.HasPlus.plus X Y)).id := by simp [plusMul,id_one]

@[simp] theorem one_mulPlus (X Y : C.Ob) :
    mulPlus 1 X Y = ((Sheet.HasPlus.plus X Y)).id := by simp [mulPlus,id_one]

theorem plusMul_mul (X Y Z T : C.Ob) :
    plusMul X Y (Z*T) =
      (Sheet.Arr.comp (plusMul (X*Z) (Y*Z) T) (plusMul X Y Z * T.id)) := by
  (focus (rewrite [plusMul.eq_def X Y Z, plusMul_pair, plusMul, id_mul,
       mul_assoc, mul_assoc]; rotate_left; exact Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))); exact Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))); exact tgt_id T; exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); try with_reducible rfl))

theorem mul_mulPlus (T Z X Y : C.Ob) :
    mulPlus (T*Z) X Y =
      (Sheet.Arr.comp (mulPlus T (Z*X) (Z*Y)) (T.id * mulPlus Z X Y)) := by
  (focus (rewrite [mulPlus.eq_def Z X Y, mulPlus_pair, mulPlus, id_mul,
       mul_assoc, mul_assoc]; rotate_left; exact Eq.trans (tgt_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_fst X Y))); exact Eq.trans (tgt_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id Z)) (congrArg (fun x => Z * x) (tgt_snd X Y))); exact tgt_id T; exact Eq.trans (Eq.trans (src_mul Z.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul Z.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id Z)) (congrArg (fun x => Z * x) (src_sndP X Y))))); try with_reducible rfl))

theorem plusMul_mulPlus (T X Y Z : C.Ob) :
    (Sheet.Arr.comp (plusMul (T*X) (T*Y) Z) (mulPlus T X Y * Z.id)) =
      (Sheet.Arr.comp (mulPlus T (X*Z) (Y*Z)) (T.id * plusMul X Y Z)) := by
  (focus (rewrite [mulPlus.eq_def T X Y, plusMul_pair, plusMul, mulPlus_pair,
       mul_assoc, mul_assoc]; rotate_left; exact Eq.trans (tgt_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_fst X Y)) (congrArg (fun x => X * x) (tgt_id Z))); exact Eq.trans (tgt_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.tgt) (tgt_snd X Y)) (congrArg (fun x => Y * x) (tgt_id Z))); exact tgt_id T; exact Eq.trans (Eq.trans (src_mul (X.fst Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_fstP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z)))) (Eq.symm (Eq.trans (src_mul (X.snd Y) Z.id) (Eq.trans (congrArg (fun x => x * Z.id.src) (src_sndP X Y)) (congrArg (fun x => HasPlus.plus X Y * x) (src_id Z))))); exact Eq.trans (tgt_mul T.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).tgt) (tgt_id T)) (congrArg (fun x => T * x) (tgt_fst X Y))); exact Eq.trans (tgt_mul T.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).tgt) (tgt_id T)) (congrArg (fun x => T * x) (tgt_snd X Y))); exact tgt_id Z; exact Eq.trans (Eq.trans (src_mul T.id (X.fst Y)) (Eq.trans (congrArg (fun x => x * (X.fst Y).src) (src_id T)) (congrArg (fun x => T * x) (src_fstP X Y)))) (Eq.symm (Eq.trans (src_mul T.id (X.snd Y)) (Eq.trans (congrArg (fun x => x * (X.snd Y).src) (src_id T)) (congrArg (fun x => T * x) (src_sndP X Y))))); try with_reducible rfl))
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet.Ob
end
end
end

-- Cat.Tensor.Exact.lean
section
section
noncomputable section
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Cut
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
open Arr Ob Cut
variable {C : Sheet}
  {f g f' g' u v w : C.Arr} {X Y Z : C.Ob}

theorem Exact.of_epi_epi_mono (p : Exact f g)
    (eu : u.Epi) (ev : v.Epi) (mw : w.Mono)
    (sf : (Sheet.Arr.comp v f) = (Sheet.Arr.comp f' u)) (sg : (Sheet.Arr.comp w g) = (Sheet.Arr.comp g' v))
    (hu : u.tgt = f'.src)
    (hv : v.tgt = g'.src)
    (hw : g.tgt = w.src) :
    Exact f' g' := by
  refine ⟨?_, ?_⟩
  · simpa only [tgt_comp,hv] using congrArg Arr.tgt sf.symm
  rw [← eu.im_comp hu, ← sf, im_comp, p.eq, ← mw.ker_comp hw, sg,
      ker_comp hv, ev.map_comap (by exact le_trans (ker_le_full g') (Eq.mpr (congrArg (fun x => g'.src.full ≤ x.full) hv) (le_refl g'.src.full)))]
variable [C.Tensor]
namespace Arr

theorem Epi.mul_flip (e : (f*g).Epi) : (g*f).Epi := by
  rw [← swap_conj]
  exact (epi_swap ..).comp (e.comp (epi_swap ..) (by exact Eq.trans (tgt_swap g.src f.src) (Eq.symm (src_mul f g)))) (by exact Eq.trans (Eq.trans (tgt_comp (f * g) (g.src.swap f.src)) (tgt_mul f g)) (Eq.symm (src_swap f.tgt g.tgt)))

theorem Mono.mul_flip (m : (f*g).Mono) : (g*f).Mono := by
  rw [← swap_conj]
  exact (mono_swap ..).comp (m.comp (mono_swap ..) (by exact Eq.trans (tgt_swap g.src f.src) (Eq.symm (src_mul f g)))) (by exact Eq.trans (Eq.trans (tgt_comp (f * g) (g.src.swap f.src)) (tgt_mul f g)) (Eq.symm (src_swap f.tgt g.tgt)))
end Arr

theorem Exact.mul_flip (p : Exact (f*f') (g*g'))
    (e : f.tgt = g.src) (e' : f'.tgt = g'.src) :
    Exact (f'*f) (g'*g) :=
  p.of_epi_epi_mono (epi_swap ..) (epi_swap ..) (mono_swap ..)
    (swap_nat ..) (swap_nat_of_src e.symm e'.symm)
    (by exact Eq.trans (tgt_swap f.src f'.src) (Eq.symm (src_mul f' f))) (by exact Eq.trans (Eq.trans (tgt_swap f.tgt f'.tgt) (Eq.trans (congrArg (fun x => x * f.tgt) e') (congrArg (fun x => g'.src * x) e))) (Eq.symm (src_mul g' g))) (by exact Eq.trans (tgt_mul g g') (Eq.symm (src_swap g.tgt g'.tgt)))
namespace Ob.Flat

theorem exact_mul_id (h : X.Flat) (p : Exact f g) :
    Exact (f * X.id) (g * X.id) :=
  h p

theorem exact_id_mul (h : X.Flat) (p : Exact f g) :
    Exact (X.id * f) (X.id * g) :=
  (h p).mul_flip p.mid rfl

theorem mono_mul_id (h : X.Flat) (m : f.Mono) : (f * X.id).Mono := by
  have p : Exact ((0 : C.Ob).zero f.src) f := ⟨rfl,by rw [im_zero,m.ker]⟩
  rw [Mono, ← (h p).eq, zero_mul_arr, im_zero]

theorem epi_mul_id (h : X.Flat) (e : f.Epi) : (f * X.id).Epi := by
  have p : Exact f (f.tgt.zero 0) := ⟨rfl,by rw [ker_zero,e.im]⟩
  rw [Epi, (h p).eq, zero_mul_arr, ker_zero, src_id, tgt_mul, tgt_id]

theorem mono_id_mul (h : X.Flat) (m : f.Mono) : (X.id * f).Mono :=
  (h.mono_mul_id m).mul_flip

theorem epi_id_mul (h : X.Flat) (e : f.Epi) : (X.id * f).Epi :=
  (h.epi_mul_id e).mul_flip

theorem shortExact_mul_id (h : X.Flat) (p : ShortExact f g) :
    ShortExact (f * X.id) (g * X.id) :=
  ⟨h p.toExact, h.mono_mul_id p.mono, h.epi_mul_id p.epi⟩

theorem shortExact_id_mul (h : X.Flat) (p : ShortExact f g) :
    ShortExact (X.id * f) (X.id * g) :=
  ⟨h.exact_id_mul p.toExact, h.mono_id_mul p.mono, h.epi_id_mul p.epi⟩
end Ob.Flat
section
variable [C.Biexact]

theorem Ob.flat (X : C.Ob) : X.Flat := Biexact.flat X

instance : C.RightExact where
  epi X _ e := X.flat.epi_mul_id e
  exact X _ _ p _ := X.flat p

theorem Exact.mul_id (p : Exact f g) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  X.flat p

theorem Exact.id_mul (p : Exact f g) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  X.flat.exact_id_mul p

theorem ShortExact.mul_id (p : ShortExact f g) (X : C.Ob) :
    ShortExact (f * X.id) (g * X.id) :=
  X.flat.shortExact_mul_id p

theorem ShortExact.id_mul (p : ShortExact f g) (X : C.Ob) :
    ShortExact (X.id * f) (X.id * g) :=
  X.flat.shortExact_id_mul p

theorem Arr.Mono.mul (mf : f.Mono) (mg : g.Mono) : (f*g).Mono := by
  rw [mul_eq_comp]
  exact (g.tgt.flat.mono_mul_id mf).comp (f.src.flat.mono_id_mul mg) (by exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))))
end
section
variable [C.RightExact]

theorem Arr.Epi.mul_id (e : f.Epi) (X : C.Ob) : (f * X.id).Epi :=
  RightExact.epi X e

theorem Arr.Epi.id_mul (e : f.Epi) (X : C.Ob) : (X.id * f).Epi :=
  (e.mul_id X).mul_flip

theorem Arr.Epi.mul (ef : f.Epi) (eg : g.Epi) : (f*g).Epi := by
  rw [mul_eq_comp]
  exact (ef.mul_id _).comp (eg.id_mul _) (by exact Eq.trans (Eq.trans (tgt_mul f.src.id g) (congrArg (fun x => x * g.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f g.tgt.id) (congrArg (fun x => f.src * x) (src_id g.tgt)))))

theorem Exact.mul_id_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (f * X.id) (g * X.id) :=
  RightExact.exact X p e

theorem Exact.id_mul_of_epi (p : Exact f g) (e : g.Epi) (X : C.Ob) :
    Exact (X.id * f) (X.id * g) :=
  (p.mul_id_of_epi e X).mul_flip p.mid rfl
end
namespace Ob

@[simp] theorem flat_one : (1 : C.Ob).Flat := by
  intro f g p
  rw [id_one, mul_one, mul_one]
  exact p

theorem Flat.mul (h : X.Flat) (k : Y.Flat) : (X*Y).Flat := by
  intro f g p
  rw [id_mul, ← mul_assoc, ← mul_assoc]
  exact k (h p)
end Ob

theorem Exact.im_le_ker_mul_id (p : Exact f g) (X : C.Ob) :
    (f * X.id).im ≤ (g * X.id).ker := by
  have m : (f * X.id).tgt = (g * X.id).src := by simp [p.mid]
  rw [← comp_eq_zero_iff m, ← comp_mul_id p.mid, p.comp, zero_mul_arr]
  simp

theorem Arr.cylinder_comm (f u : C.Arr) :
    (Sheet.Arr.comp (f * u.tgt.id) (f.src.id * u)) = (Sheet.Arr.comp (f.tgt.id * u) (f * u.src.id)) :=
  (mul_eq_comp ..).symm.trans (mul_eq_comp' ..)

theorem Arr.cylinder_comm_on (hf : (Sheet.Arr.On f X Y)) {W : C.Ob} (hu : (Sheet.Arr.On u Z W)) :
    (Sheet.Arr.comp (f * W.id) (X.id * u)) = (Sheet.Arr.comp (Y.id * u) (f * Z.id)) := by
  rw [← hu.tgt, ← hu.src, ← hf.src, ← hf.tgt, cylinder_comm]

theorem Arr.map_cylinder_ker_le (f u : C.Arr) :
    (f.src.id * u).map (f * u.src.id).ker ≤ (f * u.tgt.id).ker := by
  (focus (rewrite [map_le_iff_le_comap, ← ker_comp, cylinder_comm]; rotate_left; exact Eq.trans (Eq.trans (tgt_mul f.src.id u) (congrArg (fun x => x * u.tgt) (tgt_id f.src))) (Eq.symm (Eq.trans (src_mul f u.tgt.id) (congrArg (fun x => f.src * x) (src_id u.tgt)))); exact le_trans (ker_le_full (f * u.src.id)) (Eq.mpr (Eq.trans (congrArg (fun x => x.full ≤ (f.src.id * u).src.full) (Eq.trans (src_mul f u.src.id) (congrArg (fun x => f.src * x) (src_id u.src)))) (congrArg (fun x => (f.src * u.src).full ≤ x.full) (Eq.trans (src_mul f.src.id u) (congrArg (fun x => x * u.src) (src_id f.src))))) (le_refl (f.src * u.src).full)); try with_reducible rfl))
  exact ker_le_ker_comp ..

theorem Arr.map_cylinder_im_le (f u : C.Arr) :
    (f.tgt.id * u).map (f * u.src.id).im ≤ (f * u.tgt.id).im := by
  rw [← im_comp, ← cylinder_comm]
  exact im_comp_le_im ..
namespace Ob

theorem Flat.retract (h : Y.Flat)
    (hu : (Sheet.Arr.On u X Y)) (hv : (Sheet.Arr.On v Y X)) (e : (Sheet.Arr.comp v u) = X.id) :
    X.Flat := by
  intro f g p
  refine ⟨by simp [p.mid], le_antisymm (p.im_le_ker_mul_id X) ?_⟩
  have hk := map_cylinder_ker_le g u
  rw [hu.src, hu.tgt, ← (h p).eq] at hk
  have hi := map_cylinder_im_le f v
  rw [hv.src, hv.tgt, p.mid] at hi
  refine le_trans ?_ (((g.src.id * v).map_mono hk).trans hi)
  (focus (rewrite [← map_comp, ← id_mul_comp, e, ← id_mul, map_id]; rotate_left; exact Eq.trans (on_iff.mp hu).right (Eq.symm (on_iff.mp hv).left); try with_reducible rfl))
  exact le_inf le_rfl (by exact le_trans (ker_le_full (g * X.id)) (Eq.mpr (congrArg (fun x => x.full ≤ (g.src * X).full) (Eq.trans (src_mul g X.id) (congrArg (fun x => g.src * x) (src_id X)))) (le_refl (g.src * X).full)))

theorem Flat.iso (h : X.Flat) (hf : (Sheet.Arr.On f X Y)) (i : f.Iso) : Y.Flat :=
  h.retract (u := f.inv) (by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp hf).right, Eq.trans (tgt_inv f) (on_iff.mp hf).left⟩) hf (by rw [i.comp_inv, hf.tgt])

theorem flat_iff_of_iso (hf : (Sheet.Arr.On f X Y)) (i : f.Iso) : X.Flat ↔ Y.Flat :=
  ⟨fun h => h.iso hf i, fun k => k.iso (by exact on_iff.mpr ⟨Eq.trans (src_inv f) (on_iff.mp hf).right, Eq.trans (tgt_inv f) (on_iff.mp hf).left⟩) i.inv⟩

theorem Flat.mul_flip (h : (X*Y).Flat) : (Y*X).Flat :=
  h.iso (swap_on ..) (iso_swap ..)

theorem flat_of_full_bot (h : X.full = ⊥) : X.Flat := by
  refine flat_one.retract (u := X.zero 1) (v := (1 : C.Ob).zero X) (by exact on_iff.mpr ⟨src_zero X 1, tgt_zero X 1⟩) (by exact on_iff.mpr ⟨src_zero 1 X, tgt_zero 1 X⟩) ?_
  rw [zero_comp, src_zero]
  exact ((eq_zero_iff_im (by exact on_iff.mpr ⟨src_id X, tgt_id X⟩)).mpr (by rw [im_id,h])).symm

@[simp] theorem flat_zero : (0 : C.Ob).Flat := flat_of_full_bot full_zero

@[simp] theorem flat_tag [C.Tag] (X : C.Ob) (r : ℝ) :
    (X.tag r).Flat ↔ X.Flat :=
  (flat_iff_of_iso (enter_on ..) (iso_enter ..)).symm
end Ob

omit [C.Tensor] in
theorem Exact.of_epi_mono_mono (p : Exact f' g')
    (eu : u.Epi) (mv : v.Mono) (mw : w.Mono)
    (sf : (Sheet.Arr.comp v f) = (Sheet.Arr.comp f' u)) (sg : (Sheet.Arr.comp w g) = (Sheet.Arr.comp g' v))
    (hu : u.tgt = f'.src)
    (hv : f.tgt = v.src)
    (hw : g.tgt = w.src) :
    Exact f g := by
  have mid : v.tgt = g'.src := by
    simpa only [tgt_comp,p.mid] using congrArg Arr.tgt sf
  refine ⟨?_, ?_⟩
  · simpa only [src_comp, ← hv] using congrArg Arr.src sg.symm
  rw [← mw.ker_comp hw, sg, ker_comp mid, ← p.eq, ← eu.im_comp hu, ← sf,
      im_comp, mv.comap_map (by exact le_trans (im_le_full f) (Eq.mpr (congrArg (fun x => x.full ≤ v.src.full) hv) (le_refl v.src.full)))]

theorem Ob.mulPlus_nat_id (f : C.Arr) (X Y : C.Ob) :
    (Sheet.Arr.comp (mulPlus f.tgt X Y) (f * ((Sheet.HasPlus.plus X Y)).id)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (f * X.id) (f * Y.id)))) (mulPlus f.src X Y)) := by
  simpa only [src_id,tgt_id,id_plus_id] using mulPlus_nat f X.id Y.id

theorem Ob.plusMul_nat_id (X Y : C.Ob) (f : C.Arr) :
    (Sheet.Arr.comp (plusMul X Y f.tgt) (((Sheet.HasPlus.plus X Y)).id * f)) =
      (Sheet.Arr.comp (((Sheet.HasPlus.plus (X.id * f) (Y.id * f)))) (plusMul X Y f.src)) := by
  simpa only [src_id,tgt_id,id_plus_id] using plusMul_nat X.id Y.id f

theorem Ob.Flat.plus (h : X.Flat) (k : Y.Flat) : ((Sheet.HasPlus.plus X Y)).Flat := by
  intro f g p
  apply ((h p).plus (k p)).of_epi_mono_mono
    (epi_mulPlus ..) (mono_mulPlus ..) (mono_mulPlus g.tgt X Y)
    (mulPlus_nat_id ..) _ (by exact Eq.trans (tgt_mulPlus f.src X Y) (Eq.symm (Eq.trans (src_plusP (f * X.id) (f * Y.id)) (Eq.trans (congrArg (fun x => HasPlus.plus x (f * Y.id).src) (Eq.trans (src_mul f X.id) (congrArg (fun x => f.src * x) (src_id X)))) (congrArg (fun x => HasPlus.plus (f.src * X) x) (Eq.trans (src_mul f Y.id) (congrArg (fun x => f.src * x) (src_id Y)))))))) (by exact Eq.trans (Eq.trans (tgt_mul f (HasPlus.plus X Y).id) (congrArg (fun x => f.tgt * x) (tgt_id (HasPlus.plus X Y)))) (Eq.symm (src_mulPlus f.tgt X Y))) (by exact Eq.trans (Eq.trans (tgt_mul g (HasPlus.plus X Y).id) (congrArg (fun x => g.tgt * x) (tgt_id (HasPlus.plus X Y)))) (Eq.symm (src_mulPlus g.tgt X Y)))
  rw [p.mid, mulPlus_nat_id]

@[simp] theorem Ob.flat_plus :
    ((Sheet.HasPlus.plus X Y)).Flat ↔ X.Flat ∧ Y.Flat := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => h.1.plus h.2⟩
  · exact h.retract (by exact on_iff.mpr ⟨src_inl X Y, tgt_inlP X Y⟩) (by exact on_iff.mpr ⟨src_fstP X Y, tgt_fst X Y⟩) (fst_inl (X := X) (Y := Y))
  · exact h.retract (by exact on_iff.mpr ⟨src_inr X Y, tgt_inrP X Y⟩) (by exact on_iff.mpr ⟨src_sndP X Y, tgt_snd X Y⟩) (snd_inr (X := X) (Y := Y))

class EnoughFlat (C : Sheet) [C.Tensor] : Prop where
  cover (X : C.Ob) : ∃ p : C.Arr, p.tgt = X ∧ p.Epi ∧ p.src.Flat

instance [C.Biexact] : C.EnoughFlat where
  cover X := ⟨X.id, rfl, epi_id _, X.flat⟩

omit [C.Tensor] in
theorem Arr.Mono.exists_epi_over (m : g.Mono) (t : f.tgt = g.tgt) (e : f.im = g.im) :
    ∃ u : C.Arr, u.tgt = g.src ∧ u.Epi ∧ (Sheet.Arr.comp g u) = f := by
  obtain ⟨u,h,rfl⟩ := (exists_comp_eq_iff m t).mpr e.le
  refine ⟨u,h.tgt,?_,rfl⟩
  rw [Epi,h.tgt]
  apply (m.map_inj (by exact le_trans (im_le_full u) (Eq.mpr (congrArg (fun x => x.full ≤ g.src.full) (on_iff.mp h).right) (le_refl g.src.full))) le_rfl).mp
  rw [map_full rfl, ← im_comp, e]

omit [C.Tensor] in
theorem Arr.exists_epi_mono_fact [C.Reg] (f : C.Arr) :
    ∃ u v : C.Arr, u.tgt = v.src ∧ u.Epi ∧ v.Mono ∧ (Sheet.Arr.comp v u) = f := by
  obtain ⟨u,tu,e,c⟩ := (mono_incl f.tgt f.im).exists_epi_over (f := f) (by exact Eq.symm (tgt_incl f.tgt f.im))
    (im_incl f.im_le_full).symm
  exact ⟨u, _, tu, e, mono_incl .., c⟩

theorem Ob.flat_iff_mono [C.Reg] [C.RightExact] :
    X.Flat ↔ ∀ f : C.Arr, f.Mono → (f * X.id).Mono := by
  refine ⟨fun h _ => h.mono_mul_id, ?_⟩
  intro h f g p
  obtain ⟨u,v,t,e,m,rfl⟩ := g.exists_epi_mono_fact
  have q : Exact f u := ⟨p.mid, p.eq.trans (m.ker_comp t)⟩
  rw [comp_mul_id t]
  exact (q.mul_id_of_epi e X).post (h v m) (by exact Eq.trans (Eq.trans (tgt_mul u X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) t) (congrArg (fun x => v.src * x) (tgt_id X)))) (Eq.symm (Eq.trans (src_mul v X.id) (congrArg (fun x => v.src * x) (src_id X)))))

theorem rightExact_of_kernels
    (epi : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, (g * X.id).Epi)
    (test : ∀ g : C.Arr, g.Epi → ∀ X : C.Ob, ∃ f : C.Arr, Exact f g ∧ f.Mono ∧
      Exact (f * X.id) (g * X.id)) :
    C.RightExact where
  epi X g e := epi g e X
  exact X f g p e := by
    obtain ⟨v,q,m,h⟩ := test g e X
    obtain ⟨u,t,d,rfl⟩ :=
      m.exists_epi_over (p.mid.trans q.mid.symm) (p.eq.trans q.eq.symm)
    rw [comp_mul_id t]
    exact h.pre (epi _ d _) (by exact Eq.trans (Eq.trans (tgt_mul u X.id) (Eq.trans (congrArg (fun x => x * X.id.tgt) t) (congrArg (fun x => v.src * x) (tgt_id X)))) (Eq.symm (Eq.trans (src_mul v X.id) (congrArg (fun x => v.src * x) (src_id X)))))

theorem Cut.wt_mul_rotation [C.Rectangle] {U V : C.Cut}
    (h : U*V ≤ (X*Y*Z).full) :
    U*V ≤ (X*(Y*Z)).full := by rwa [← mul_assoc]
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Sheet
end
end
end

-- C03.Coh.Mul.lean
section
section
open Conjectures.Bsd.SeedC03.Coh
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.Sheet.Ob
open Conjectures.Bsd.SeedC03.Sheet.Arr
open Conjectures.Bsd.SeedC03.Coh.Bundle
namespace PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
open Sheet Sheet.Ob Sheet.Arr Conjectures.Bsd.SeedC03.HeckeWeil.AR
variable (W : Coh) {A B : W.C.Ob} {U V : W.C.Cut}

@[simp] theorem r_one : W.r 1 = 1 := by
  simpa only [W.η.splits.unit_on.src,W.η.splits.unit_on.tgt,rk_eta,rk_one]
    using W.η.splits.unit_iso.rk_eq

@[simp] theorem r_mul (A B) : W.r (A * B) = W.r A * W.r B := by
  have t := W.η.splits.split_on A B
  simpa only [t.src,t.tgt,rk_mul,rk_eta] using
    (W.η.splits.split_iso A B (by exact Map.dom_all W.η A) (by exact Map.dom_all W.η B)).rk_eq

@[simp] theorem tor_mul : W.Tor (A * B) ↔ W.Tor A ∨ W.Tor B := by
  rw [Tor,r_mul,mul_eq_zero]
  rfl

theorem Tor.mul_right {W : Coh} {A} (a : W.Tor A) (B) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inl a)

theorem Tor.mul_left {W : Coh} {B} (b : W.Tor B) (A) : W.Tor (A * B) :=
  W.tor_mul.mpr (Or.inr b)

@[simp] theorem d_one : W.d 1 = 0 := by
  have h := W.d_mul W.bundle_one 1
  rw [r_one,one_mul,one_mul,mul_one] at h
  exact (add_eq_left.mp h.symm)

theorem d_mul_comm (A B) : W.d (A * B) = W.d (B * A) :=
  W.d_iso (swap_on ..) (iso_swap ..)

theorem d_mul' (A) (b : W.Bundle B) :
    W.d (A * B) = W.r A * W.d B + W.d A * W.r B := by
  rw [d_mul_comm, W.d_mul b,add_comm,mul_comm (W.r B),mul_comm (W.d B)]

theorem charge_mul_full (hu : U ≤ A.full) (b : W.Bundle B) :
    W.charge (U * B.full) =
      len (W.η.cut U) * W.d B + W.charge U * W.r B := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_incl, src_id,
    W.d_mul' _ b, W.r_sub hu, W.d_sub hu] at h

theorem charge_full_mul (a : W.Bundle A) (hu : U ≤ B.full) :
    W.charge (A.full * U) =
      W.r A * W.charge U + W.d A * len (W.η.cut U) := by
  have m := a.flat.mono_id_mul (mono_incl B U)
  have h := W.d_im (src_mul _ _) m
  rwa [im_mul, im_id, im_incl hu, src_id, src_incl,
    W.d_mul a, W.r_sub hu, W.d_sub hu] at h

private theorem refl_bundle (b : W.Bundle B) (p : 0 < W.r B)
    (h : (A * B).full = ⊥) : A.full = ⊥ := by
  have t : W.Tor (A * B) := W.tor_iff.mpr (by rw [← W.η.cut_fullT,h,W.η.cut_bot])
  have a := (W.tor_mul.mp t).resolve_right p.ne'
  have d : W.d (A * B) = 0 := by rw [d,h,W.charge.zero]
  rw [W.d_mul' _ b,a.r_eq,zero_mul,zero_add] at d
  exact a.full_eq_bot ((mul_eq_zero.mp d).resolve_right p.ne').le

private theorem refl_cut_bundle (hu : U ≤ A.full) (b : W.Bundle B) (p : 0 < W.r B)
    (h : U * B.full = ⊥) : U = ⊥ := by
  have m := b.flat.mono_mul_id (mono_incl A U)
  have e : ((A.sub U) * B).full = ⊥ := by
    apply (m.map_inj (by exact Eq.mpr (congrArg (fun x => (A.sub U * B).full ≤ x.full) (Eq.trans (src_mul (A.incl U) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (src_incl A U)) (congrArg (fun x => A.sub U * x) (src_id B))))) (le_refl (A.sub U * B).full)) bot_le).mp
    (focus (rewrite [map_full, map_bot, im_mul, im_id, im_incl hu,h]; rotate_left; exact Eq.trans (src_mul (A.incl U) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (src_incl A U)) (congrArg (fun x => A.sub U * x) (src_id B))); try with_reducible rfl))
  rw [← im_incl hu, ← map_full (src_incl A U),
    W.refl_bundle b p e,map_bot]

theorem mul_full_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    U * B.full = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨V,hv,t,b⟩ := W.exists_torsion B
  apply W.refl_cut_bundle hu b
  · simpa [W.r_quot hv,t]
  · (focus (rewrite [← tgt_proj B V, ← (epi_proj B V).im, ← map_full (src_proj B V),
      ← map_id_mul hu, h, map_bot]; rotate_left; exact Eq.mpr (congrArg (fun x => B.full ≤ x.full) (src_proj B V)) (le_refl B.full); try with_reducible rfl))

theorem mul_full_le_mul_full (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    U * B.full ≤ V * B.full ↔ U ≤ V := by
  constructor
  · intro h
    have e := (A.proj V * B.id).map_mono h
    (focus (rewrite [map_mul_id,map_mul_id,map_proj_selfP,Cut.bot_mul_cut,le_bot_iff,
      W.mul_full_eq_bot (A := A.quot V) _ p,map_eq_bot_iff,ker_proj hv] at e; rotate_left; exact le_trans hu (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_proj A V)) (le_refl A.full)); exact le_trans (map_le_full (A.proj V) U) (Eq.mpr (congrArg (fun x => x.full ≤ (A.quot V).full) (tgt_proj A V)) (le_refl (A.quot V).full)); exact le_trans hv (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_proj A V)) (le_refl A.full)); exact le_refl B.full; exact le_trans hu (Eq.mpr (congrArg (fun x => A.full ≤ x.full) (src_proj A V)) (le_refl A.full)); exact le_refl B.full; try with_reducible rfl))
    exact e
  · exact fun h => mul_le_mul_left h _

theorem full_mul_le_full_mul (hu : U ≤ A.full) (hv : V ≤ A.full) (p : 0 < W.r B) :
    B.full * U ≤ B.full * V ↔ U ≤ V := by
  (focus (rewrite [← (mono_swap B A).map_le_map_iff,map_swap_mul,map_swap_mul]; rotate_left; exact le_refl B.full; exact hv; exact le_refl B.full; exact hu; exact Eq.mpr (congrArg (fun x => B.full * U ≤ x.full) (src_swap B A)) (Cut.mul_le_full (le_refl B.full) hu); try with_reducible rfl))
  exact W.mul_full_le_mul_full hu hv p

theorem full_mul_eq_bot (hu : U ≤ A.full) (p : 0 < W.r B) :
    B.full * U = ⊥ ↔ U = ⊥ := by
  simpa using W.full_mul_le_full_mul hu bot_le p
namespace Bundle
variable {W}

theorem mul_flip (h : W.Bundle (A * B)) : W.Bundle (B * A) :=
  h.of_iso (swap_on ..) (iso_swap ..)

theorem of_mul_left (h : W.Bundle (A * B)) (p : 0 < W.r B) : W.Bundle A := by
  rw [W.bundle_iff]
  intro U hu e
  have t := (W.tor_sub hu).mpr e
  have z := h.eq_zero_of_tor (f := A.incl U * B.id) (by exact on_iff.mpr ⟨Eq.trans (src_mul (A.incl U) B.id) (Eq.trans (congrArg (fun x => x * B.id.src) (src_incl A U)) (congrArg (fun x => A.sub U * x) (src_id B))), Eq.trans (tgt_mul (A.incl U) B.id) (Eq.trans (congrArg (fun x => x * B.id.tgt) (tgt_incl A U)) (congrArg (fun x => A * x) (tgt_id B)))⟩) (t.mul_right B)
  apply (W.mul_full_eq_bot hu p).mp
  rw [← im_incl hu, ← im_id B, ← im_mul,z,im_zero]

theorem of_mul_right (h : W.Bundle (A * B)) (p : 0 < W.r A) : W.Bundle B :=
  h.mul_flip.of_mul_left p

theorem of_mul (h : W.Bundle (A * B)) (ne : (A * B).full ≠ ⊥) : W.Bundle A ∧ W.Bundle B := by
  have p := h.r_pos' ne
  rw [W.r_mul] at p
  exact ⟨h.of_mul_left (pos_of_mul_pos_right p (W.r_nonneg _)),
    h.of_mul_right (pos_of_mul_pos_left p (W.r_nonneg _))⟩
end Bundle

instance : W.C.EnoughFlat where
  cover X := by
    obtain ⟨p,t,b,e⟩ := W.exists_cover X
    exact ⟨p,t,e,b.flat⟩
end PortAuxPortNeutralUnitary.Conjectures.Bsd.SeedC03.Coh
end
end
