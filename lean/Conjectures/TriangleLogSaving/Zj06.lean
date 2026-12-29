import Mathlib
import Conjectures.TriangleLogSaving.Zj02
import Conjectures.TriangleLogSaving.Zj03
import Conjectures.TriangleLogSaving.Zj04
import Conjectures.TriangleLogSaving.Zj05

/- Sources in Conjectures.TriangleLogSaving, verified modules.
Zj04 by allezgavin gives control of a single frequency.
Zj05 by carl-joseph-lee gives the bounded mixed difference estimate.
Zi04, Zj02, Zj03 by jinyouzhi supply the trace formula, upper prime
localization argument and logarithmic moment estimate, respectively.
The support restriction and measurability proof follow ZJ3.diff. -/

namespace KingOrbitWindow
open MeasureTheory Set Filter Topology
open scoped BigOperators
noncomputable section
abbrev Ix := Fin 4
abbrev Sides := Finset Ix
def sign (s : Sides) : ℝ := (-1 : ℝ) ^ s.card

lemma sg (s : Sides) : |sign s| = 1 := by simp [sign]


open scoped ComplexConjugate
variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
def pair (μ : Measure Ω) (P Q : Sides → Ω → ℂ) : ℂ :=
  ∑ s, (sign s : ℂ) * ∫ x, P s x * Q s x ∂μ

variable {μ : Measure Ω} {ν : Measure Z}

lemma pair_flip (P Q : Sides → Ω → ℂ) :
    ‖pair μ P (fun s x => conj (Q s x))‖ =
      ‖pair μ Q (fun s x => conj (P s x))‖ := by
  rw [← Complex.norm_conj (pair μ P _)]
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, ← integral_conj,
    starRingEnd_self_apply]
  simp_rw [mul_comm (conj _) (Q _ _)]

lemma pair_sq (P : Sides → Ω → ℂ)
    (h : ∀ s, Integrable (fun x => ‖P s x‖^2) μ) :
    ((∫ x, ∑ s, sign s * ‖P s x‖^2 ∂μ : ℝ) : ℂ) =
      pair μ P (fun s x => conj (P s x)) := by
  rw [integral_finsetSum _ (fun s _ => (h s).const_mul _)]
  simp only [pair, integral_const_mul, Complex.ofReal_sum, Complex.ofReal_mul,
    ← integral_complex_ofReal, Complex.mul_conj, Complex.sq_norm]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
def mixed (X : Ω → Z → ℂ) (Q : Ω → ℂ) (k : Z → ℂ) (p : Ω × Z) :=
  X p.1 p.2 * k p.2 * Q p.1

lemma mixed_bound {A M : ℝ} (hA : 0 ≤ A) {X k : Z → ℂ}
    (hX : Integrable X ν) (hM : (∫ z, ‖X z‖ ∂ν) ≤ M)
    (hk : AEStronglyMeasurable k ν) (hka : ∀ z, ‖k z‖ ≤ A) (q : ℂ) :
    Integrable (fun z => X z * k z * q) ν ∧
    (∫ z, ‖X z * k z * q‖ ∂ν) ≤ M * A * ‖q‖ := by
  have hi := (hX.norm.mul_const A).mul_const ‖q‖
  have hu : ∀ᵐ z ∂ν, ‖X z * k z * q‖ ≤ ‖X z‖ * A * ‖q‖ := by
    filter_upwards with z
    rw [norm_mul, norm_mul]
    gcongr
    exact hka z
  have hm := hi.mono' ((hX.aestronglyMeasurable.mul hk).mul_const q) hu
  refine ⟨hm, (integral_mono_ae hm.norm hi hu).trans ?_⟩
  rw [integral_mul_const, integral_mul_const]
  gcongr


lemma mixed_int {A M : ℝ} (hA : 0 ≤ A) {X : Ω → Z → ℂ} {k : Z → ℂ}
    {Q : Ω → ℂ}
    (hx : AEStronglyMeasurable (Function.uncurry X) (μ.prod ν))
    (hM : ∀ x, Integrable (X x) ν ∧ (∫ z, ‖X x z‖ ∂ν) ≤ M)
    (hQ : Integrable Q μ)
    (hk : AEStronglyMeasurable k ν) (hka : ∀ z, ‖k z‖ ≤ A) :
    Integrable (mixed X Q k) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (mixed X Q k) (μ.prod ν) :=
    (hx.mul (hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).mul
      (hQ.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  have u := fun x => mixed_bound hA (hM x).1 (hM x).2 hk hka (Q x)
  refine (integrable_prod_iff hm).mpr ⟨ae_of_all _ fun x => (u x).1, ?_⟩
  refine (hQ.norm.const_mul (M*A)).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact (u x).2

def step (ν : Measure Z) (X : Sides → Ω → Z → ℂ) (k : Z → ℂ)
    (s : Sides) (x : Ω) := ∫ z, X s x z * k z ∂ν

lemma swap_pair {X : Sides → Ω → Z → ℂ} {k : Z → ℂ} {Q : Sides → Ω → ℂ}
    (hi : ∀ s, Integrable (mixed (X s) (Q s) k) (μ.prod ν)) :
    pair μ (step ν X k) Q =
      ∫ z, pair μ (fun s x => X s x z) Q * k z ∂ν := by
  have exch (s : Sides) :
      (∫ x, step ν X k s x * Q s x ∂μ) =
        ∫ z, ∫ x, mixed (X s) (Q s) k (x,z) ∂μ ∂ν := by
    rw [← integral_integral_swap (f := fun x z => mixed (X s) (Q s) k (x,z)) (hi s)]
    simp_rw [mixed, integral_mul_const, step]
  simp only [pair, exch]
  simp_rw [← integral_const_mul (μ := ν)]
  rw [← integral_finsetSum _ (fun s _ => (hi s).integral_prod_right.const_mul (sign s : ℂ))]
  apply integral_congr_ae
  filter_upwards with z
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  unfold mixed
  ring


structure Passage (μ : Measure Ω) (ν : Measure Z) (X : Sides → Ω → Z → ℂ)
    (W : Sides → Ω → ℂ) (k : ℝ → Z → ℂ) (A M : ℝ) : Prop where
  nonneg : 0 ≤ A
  joint : ∀ s, AEStronglyMeasurable (Function.uncurry (X s)) (μ.prod ν)
  bound : ∀ s x, Integrable (X s x) ν ∧ (∫ z, ‖X s x z‖ ∂ν) ≤ M
  control : ∀ᶠ r in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (k r) ν ∧ ∀ z, ‖k r z‖ ≤ A
  lim : ∀ s x, Tendsto (fun r => step ν X (k r) s x) (𝓝[>] 0) (𝓝 (W s x))

variable {X : Sides → Ω → Z → ℂ} {W : Sides → Ω → ℂ} {k : ℝ → Z → ℂ}
  {A M : ℝ}

lemma Passage.lift (h : Passage μ ν X W k A M) {Q : Sides → Ω → ℂ}
    (hQ : ∀ s, Integrable (Q s) μ) {B : ℝ}
    (hb : ∀ᵐ z ∂ν, ‖pair μ (fun s x => X s x z) Q‖ ≤ B) :
    ‖pair μ W Q‖ ≤ (A * ν.real univ) * B := by
  have hi := fun r (hr : AEStronglyMeasurable (k r) ν ∧ ∀ z, ‖k r z‖ ≤ A) s =>
    mixed_int h.nonneg (h.joint s) (h.bound s) (hQ s) hr.1 hr.2
  have ht : Tendsto (fun r => pair μ (step ν X (k r)) Q) (𝓝[>] 0)
      (𝓝 (pair μ W Q)) := by
    unfold pair
    apply tendsto_finsetSum
    intro s _
    apply tendsto_const_nhds.mul
    refine tendsto_integral_filter_of_dominated_convergence (fun x => M*A*‖Q s x‖)
      ?_ ?_ ((hQ s).norm.const_mul (M*A)) ?_
    · filter_upwards [h.control] with r hr
      have u := (hi r hr s).integral_prod_left.aestronglyMeasurable
      simpa only [mixed, integral_mul_const, step] using u
    · filter_upwards [h.control] with r hr
      filter_upwards with x
      simp only [step, ← integral_mul_const]
      exact (norm_integral_le_integral_norm _).trans
        (mixed_bound h.nonneg (h.bound s x).1 (h.bound s x).2 hr.1 hr.2 (Q s x)).2
    · filter_upwards with x
      exact (h.lim s x).mul tendsto_const_nhds
  apply le_of_tendsto ht.norm
  filter_upwards [h.control] with r hr
  rw [swap_pair (hi r hr)]
  refine (norm_integral_le_of_norm_le_const (C := B*A) ?_).trans (le_of_eq (by ring))
  filter_upwards [hb] with z hz
  rw [norm_mul]
  exact mul_le_mul hz (hr.2 z) (norm_nonneg _) ((norm_nonneg _).trans hz)


lemma Passage.twice (h : Passage μ ν X W k A M)
    (hW : ∀ s, Integrable (W s) μ)
    (hr : ∀ s x z, conj (X s x z) = X s x z)
    {B : ℝ} (hb : ∀ᵐ z ∂ν,
      (∀ s, Integrable (fun x => X s x z) μ) ∧
        ∀ᵐ z' ∂ν, ‖pair μ (fun s x => X s x z') (fun s x => X s x z)‖ ≤ B) :
    ‖pair μ W (fun s x => conj (W s x))‖ ≤ (A * ν.real univ)^2 * B := by
  rw [sq, mul_assoc]
  apply h.lift (Q := fun s x => conj (W s x)) (fun s => Complex.conjCLE.toContinuousLinearMap.integrable_comp (hW s))
  filter_upwards [hb] with z hz
  rw [pair_flip]
  simp only [hr]
  exact h.lift hz.1 hz.2


open Mesh12 Mesh12.Jensen ZIWindow Metric
open scoped ENNReal

/- Localize the kernels of Zi04 as in ZJ3.diff. The horizontal restriction
is needed because all four frequencies must be in one short interval. -/
def strip (D : Set ℂ) (c : ℝ) :=
  {z : ℂ | z ∈ D ∧ |z.re-c| ≤ 11 ∧ |z.im| ≤ 1}

lemma ker_local {a c L : ℝ} (ha : 1 ≤ a) (hb : a ≤ 10) (hL : 100 ≤ L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ z : ℂ, 11 < |z.re-c| →
      ZIFlow.ker (w a c L) r z = 0 := by
  obtain ⟨_,hout,_⟩ := weight a c L (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
  intro z hz
  have van (u : ℂ) (hu : dist u z ≤ r) : w a c L u = 0 := by
    apply hout
    left
    have h1 : |u.re-z.re| ≤ r := (Complex.abs_re_le_norm (u-z)).trans
      (by rwa [← dist_eq_norm])
    linarith [abs_sub_le z.re u.re c, abs_sub_comm u.re z.re, hr.2]
  have h2 : Real.circleAverage (w a c L) z r = 0 := by
    apply Real.circleAverage_const_on_circle
    intro u hu
    rw [abs_of_pos hr.1] at hu
    exact van u (mem_sphere.mp hu).le
  rw [ZIFlow.ker, h2, van z (by simpa using hr.1.le), sub_zero, zero_div]

variable {K : ℕ} {D V : Set ℂ} {G : ℂ → ℂ} {a c L : ℝ}
abbrev sample (K : ℕ) : Measure (Angle K) := volume.restrict (cube (Fin (K+1)))
abbrev logAt (G : ℂ → ℂ) (K : ℕ) (u : Sides → Angle K → Angle K)
    (s : Sides) (x : Angle K) (z : ℂ) : ℂ :=
  (Real.log ‖Y G K (u s x) z‖ : ℂ)
abbrev windowAt (D : Set ℂ) (a c L : ℝ) (G : ℂ → ℂ) (K : ℕ)
    (u : Sides → Angle K → Angle K) (s : Sides) (x : Angle K) :=
  trace D (w a c L) (Y G K (u s x))

lemma kernel_support (ha : 1 ≤ a) (hb : a ≤ 10) (hL : 100 ≤ L)
    {J : ℝ} (hk : Kern L (w a c L) J) :
    ∃ S : Set ℂ, ∃ A : ℝ, MeasurableSet S ∧ volume S < ⊤ ∧
      (∀ z ∈ S, |z.re-c| ≤ 11 ∧ |z.im| ≤ 1) ∧ 0 ≤ A ∧ A * volume.real S ≤ J ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ z, ‖ZIFlow.ker (w a c L) r z‖ ≤ A) ∧
        (∀ z, z ∉ S → ZIFlow.ker (w a c L) r z = 0) := by
  obtain ⟨R,A,v,hR,hfin,hsmall,_,hvol,hA,hJ,he⟩ := hk
  let S := R ∩ {z : ℂ | |z.re-c| ≤ 11}
  have hsub : S ⊆ R := inter_subset_left
  refine ⟨S,A,hR.inter (measurableSet_le (by fun_prop) measurable_const),
    (measure_mono hsub).trans_lt hfin, ?_, hA.le, ?_, ?_⟩
  · intro z hz
    exact ⟨hz.2,(hsmall z hz.1).trans ((div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith))⟩
  · exact (mul_le_mul_of_nonneg_left ((measureReal_mono hsub hfin.ne).trans hvol) hA.le).trans hJ
  filter_upwards [he, ker_local (c := c) ha hb hL] with r hr h
  refine ⟨hr.1,fun z hz => ?_⟩
  by_cases h' : z ∈ R
  · exact h z (lt_of_not_ge fun hu => hz ⟨h',hu⟩)
  exact hr.2 z h'


lemma localized (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Regular V (Y G K))
    (hw : Test D (w a c L)) {u : Sides → Angle K → Angle K} (hu : ∀ s, Continuous (u s))
    {S : Set ℂ} (hS : MeasurableSet S) (hA : 0 ≤ A)
    (hk : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ z, ‖ZIFlow.ker (w a c L) r z‖ ≤ A) ∧
        (∀ z, z ∉ S → ZIFlow.ker (w a c L) r z = 0)) :
    ∃ M : ℝ, Passage (sample K) (volume.restrict (S ∩ D)) (logAt G K u)
      (windowAt D a c L G K u) (ZIFlow.ker (w a c L)) A M := by
  obtain ⟨C,_,hcost⟩ := ZICost.cost hD hi hy (ZIArc.per K G)
  have hs : S ∩ D ⊆ D := inter_subset_right
  refine ⟨C,hA,?_,?_,?_,?_⟩
  · intro s
    have hc : Continuous (fun p : Angle K × ℂ => (u s p.1, p.2)) :=
      ((hu s).comp continuous_fst).prodMk continuous_snd
    have ht : ContinuousOn (Function.uncurry (fun x => Y G K (u s x)))
        (cube (Fin (K+1)) ×ˢ (S ∩ D)) :=
      ContinuousOn.comp (f := fun p : Angle K × ℂ => (u s p.1, p.2))
        (g := Function.uncurry (Y G K)) hy.1 hc.continuousOn
        (fun _ h => ⟨mem_univ _,interior_subset (hi h.2.2)⟩)
    unfold sample
    rw [Measure.prod_restrict]
    exact (Complex.continuous_ofReal.measurable.comp_aemeasurable
      (ht.aemeasurable (measurableSet_Icc.prod (hS.inter hD.measurableSet))).norm.log).aestronglyMeasurable
  · intro s x
    obtain ⟨hh,hh'⟩ := hcost (u s x)
    refine ⟨Complex.ofRealCLM.integrable_comp (hh.mono_set hs).integrable, ?_⟩
    simp only [logAt, Complex.norm_real, Real.norm_eq_abs]
    exact (setIntegral_mono_set hh.abs (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hs)).trans hh'
  · filter_upwards [hk] with r hr
    exact ⟨(ZIFlow.ker_meas hD hw r).mono_measure (Measure.restrict_mono hs le_rfl),hr.1⟩
  intro s x
  have ht : Tendsto (fun r => ∫ z in D, logAt G K u s x z * ZIFlow.ker (w a c L) r z)
      (𝓝[>] (0 : ℝ)) (𝓝 (windowAt D a c L G K u s x)) := by
    simpa only [logAt, windowAt, mul_one] using ZIFlow.limit hD hw
      (fun z hz => hy.2.1 (u s x) z (interior_subset (hi hz))) (hcost (u s x)).1 1
  refine ht.congr' ?_
  filter_upwards [hk] with r hr
  unfold step
  rw [← Measure.restrict_restrict hS]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
    by rw [hr.2 z hz,mul_zero]).symm


lemma window_bound (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Regular V (Y G K))
    (hw : Test D (w a c L)) {u : Sides → Angle K → Angle K} (hu : ∀ s, Continuous (u s))
    (ha : 1 ≤ a) (hb : a ≤ 10) (hL : 100 ≤ L)
    {J : ℝ} (hk : Kern L (w a c L) J)
    {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ z ∈ strip D c, (∀ s, Integrable (fun x => logAt G K u s x z) (sample K)) ∧
      ∀ z' ∈ strip D c, ‖pair (sample K) (fun s x => logAt G K u s x z')
        (fun s x => logAt G K u s x z)‖ ≤ B) :
    let W := windowAt D a c L G K u
    let F := fun x => ∑ s, sign s * ‖W s x‖^2
    Integrable F (sample K) ∧ |∫ x, F x ∂sample K| ≤ J^2 * B := by
  intro W F
  have hv (s : Sides) : Continuous (W s) := (ZJ3.traceCont hD hi hy hw).comp (hu s)
  have hsq (s : Sides) : Integrable (fun x => ‖W s x‖^2) (sample K) :=
    ((hv s).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  refine ⟨integrable_finsetSum _ fun s _ => (hsq s).const_mul _, ?_⟩
  obtain ⟨S,A,hS,hfin,hstrip,hA,hJ,hk'⟩ := kernel_support ha hb hL hk
  obtain ⟨M,h⟩ := localized hD hi hy hw hu hS hA hk'
  letI : IsProbabilityMeasure (sample K) := ZIMix.probability _
  have hf : volume (S ∩ D) < ⊤ := (measure_mono inter_subset_left).trans_lt hfin
  letI : IsFiniteMeasure (volume.restrict (S ∩ D)) := ⟨by simpa using hf⟩
  have hs : ∀ᵐ z ∂volume.restrict (S ∩ D), z ∈ strip D c := by
    filter_upwards [ae_restrict_mem (hS.inter hD.measurableSet)] with z hz
    exact ⟨hz.2,hstrip z hz.1⟩
  have hJ' : A * (volume.restrict (S ∩ D)).real univ ≤ J := by
    rw [show (volume.restrict (S ∩ D)).real univ = volume.real (S ∩ D) by simp [Measure.real]]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_left hfin.ne) hA).trans hJ
  rw [← Real.norm_eq_abs, ← Complex.norm_real, pair_sq W hsq]
  refine (h.twice (B := B) (fun s => (hv s).continuousOn.integrableOn_compact isCompact_Icc)
    (fun s x z => Complex.conj_ofReal _) ?_).trans ?_
  · filter_upwards [hs] with z hz
    exact ⟨(hc z hz).1,hs.mono fun z' hz' => (hc z hz).2 z' hz'⟩
  gcongr


/- Truncate at a height depending on the steps. The second moment in Zj03
controls the entire discarded product, including two simultaneous tails. -/
open Real (log sqrt)
def clip (m x : ℝ) := max (-m) (min x m)
def lg (z : ℂ) := log ‖z‖
def cut (k : ℝ) (z : ℂ) := clip (10*log k) (lg z)

lemma clip_le {m : ℝ} (hm : 0 ≤ m) (x : ℝ) : |clip m x| ≤ m :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

lemma clip_err {m : ℝ} (hm : 0 ≤ m) (x : ℝ) :
    |x - clip m x| = max (|x|-m) 0 := by
  unfold clip
  rcases le_total m x with h | h
  · rw [min_eq_right h,max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (hm.trans h),max_eq_left (sub_nonneg.mpr h)]
  rw [min_eq_left h]
  rcases le_total x (-m) with g|g
  · rw [max_eq_left g,abs_of_nonpos (sub_nonpos.mpr g),abs_of_nonpos (by linarith : x ≤ 0),
      max_eq_left (by linarith)]
    ring
  rw [max_eq_right g,sub_self,abs_zero,max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨g,h⟩))]

lemma prod_err {m k : ℝ} (hm : 1 ≤ m) (hk : 1 ≤ k) (x y : ℝ) :
    |x*y - clip m x * clip m y| ≤
      m * (1/k + (k+1) * ((max (|x|-m) 0)^2 + (max (|y|-m) 0)^2)) := by
  have hm' : 0 ≤ m := by linarith
  have hk' : 0 < k := by linarith
  rw [← clip_err hm', ← clip_err hm']
  set a := x - clip m x
  set b := y - clip m y
  have h1 (z : ℝ) : |z| ≤ k * |z|^2 + (1/k)/2 := by
    field_simp
    nlinarith [sq_nonneg (k*|z|-1)]
  have h2 : |a| * |b| ≤ m * (|a|^2+|b|^2) := by
    apply le_trans _ (le_mul_of_one_le_left (by positivity) hm)
    nlinarith [sq_nonneg (|a|-|b|)]
  rw [show x*y-clip m x * clip m y = a * clip m y + clip m x * b + a*b by
    unfold a b; ring]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  simp only [abs_mul]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (clip_le hm' y) (abs_nonneg a))
    (mul_le_mul_of_nonneg_right (clip_le hm' x) (abs_nonneg b))) h2).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (h1 a) hm',mul_le_mul_of_nonneg_left (h1 b) hm']

lemma lg_meas : Measurable lg := measurable_id.norm.log
lemma cut_meas (k : ℝ) : Measurable (cut k) := by
  exact measurable_const.sup ((lg_meas).inf measurable_const)


structure Tail (μ : Measure Ω) (k T : ℝ) (F : Ω → ℂ) : Prop where
  meas : Measurable F
  sq : Integrable (fun x => ZJ3.extra k (F x)^2) μ
  le : (∫ x, ZJ3.extra k (F x)^2 ∂μ) ≤ T/k^2

variable {F₁ F₂ : Ω → ℂ} {κ T : ℝ}

lemma Tail.single (h : Tail μ κ T F₁) :
    Integrable (fun x => (lg (F₁ x) : ℂ)) μ := by
  have hi : Integrable (fun x => 10*log κ + 1 + ZJ3.extra κ (F₁ x)^2) μ :=
    (integrable_const _).add h.sq
  refine hi.mono' (Complex.continuous_ofReal.measurable.comp
    (lg_meas.comp h.meas)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Complex.norm_real, Real.norm_eq_abs]
  have hl : |lg (F₁ x)| - 10*log κ ≤ ZJ3.extra κ (F₁ x) := le_max_left _ _
  nlinarith [sq_nonneg (ZJ3.extra κ (F₁ x)-1/2)]

lemma Tail.trunc (h : Tail μ κ T F₁) (h' : Tail μ κ T F₂)
    (hm : 1 ≤ 10*log κ) :
    Integrable (fun x => cut κ (F₁ x) * cut κ (F₂ x)) μ := by
  have hk : 0 ≤ 10*log κ := by linarith
  refine (integrable_const ((10*log κ)^2)).mono'
    (((cut_meas κ).comp h.meas).mul ((cut_meas κ).comp h'.meas)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, pow_two]
  exact mul_le_mul (clip_le hk _) (clip_le hk _) (abs_nonneg _) hk

lemma Tail.product [IsProbabilityMeasure μ] (h : Tail μ κ T F₁) (h' : Tail μ κ T F₂)
    (hm : 1 ≤ 10*log κ) (hk : 1 ≤ κ) (ht : 0 ≤ T) :
    |(∫ x, lg (F₁ x) * lg (F₂ x) ∂μ) -
      (∫ x, cut κ (F₁ x) * cut κ (F₂ x) ∂μ)| ≤ (10*log κ) * (1+4*T) / κ := by
  have hk' : 0 < κ := by linarith
  have hm' : 0 ≤ 10*log κ := by linarith
  let E := fun x => ZJ3.extra κ (F₁ x)^2 + ZJ3.extra κ (F₂ x)^2
  let D := fun x => lg (F₁ x) * lg (F₂ x) - cut κ (F₁ x) * cut κ (F₂ x)
  have he : Integrable E μ := h.sq.add h'.sq
  have hi : Integrable (fun x => 10*log κ * (1/κ + (κ+1) * E x)) μ :=
    ((integrable_const _).add (he.const_mul (κ+1))).const_mul _
  have hdom : ∀ᵐ x ∂μ, ‖D x‖ ≤ 10*log κ * (1/κ + (κ+1) * E x) :=
    ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact prod_err hm hk _ _
  have md : Measurable D := by
    exact ((lg_meas.comp h.meas).mul (lg_meas.comp h'.meas)).sub
      (((cut_meas κ).comp h.meas).mul ((cut_meas κ).comp h'.meas))
  have hD := hi.mono' md.aestronglyMeasurable hdom
  have hi' := h.trunc h' hm
  have hfull : Integrable (fun x => lg (F₁ x)*lg (F₂ x)) μ := by
    simpa only [D, Pi.add_def, sub_add_cancel] using hD.add hi'
  rw [← integral_sub hfull hi', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi hdom).trans ?_
  rw [integral_const_mul,integral_add (integrable_const _) (he.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold E
  rw [integral_add h.sq h'.sq]
  refine (mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (add_le_add h.le h'.le) (by linarith))) hm').trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hm'
  field_simp
  nlinarith


def delta (P : Sides → Ω → ℝ) (x : Ω) := ∑ s, sign s * P s x

lemma sides_card : Fintype.card Sides = 16 := by
  rw [Fintype.card_finset, Fintype.card_fin]
  rfl

lemma trim [IsProbabilityMeasure μ] {F H : Sides → Ω → ℂ}
    (h : ∀ s, Tail μ κ T (F s)) (h' : ∀ s, Tail μ κ T (H s))
    (hm : 1 ≤ 10*log κ) (hk : 1 ≤ κ) (ht : 0 ≤ T)
    {B : ℝ} (hb : |∫ x, delta (fun s y => cut κ (F s y) * cut κ (H s y)) x ∂μ| ≤ B) :
    ‖pair μ (fun s x => (lg (F s x) : ℂ)) (fun s x => (lg (H s x) : ℂ))‖ ≤
      B + 16 * ((10*log κ) * (1+4*T) / κ) := by
  let U := fun s => sign s * ∫ x, lg (F s x) * lg (H s x) ∂μ
  let V := fun s => sign s * ∫ x, cut κ (F s x) * cut κ (H s x) ∂μ
  have huv : |∑ s, U s - ∑ s, V s| ≤ 16 * ((10*log κ) * (1+4*T) / κ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => ((10*log κ) * (1+4*T) / κ)) ?_).trans ?_
    · intro s _
      unfold U V
      rw [← mul_sub, abs_mul, sg, one_mul]
      exact (h s).product (h' s) hm hk ht
    simp [sides_card]
  have hp : pair μ (fun s x => (lg (F s x) : ℂ)) (fun s x => (lg (H s x) : ℂ)) =
      ((∑ s, U s : ℝ) : ℂ) := by
    simp only [pair,U,Complex.ofReal_sum,Complex.ofReal_mul,← integral_complex_ofReal]
  unfold delta at hb
  rw [integral_finsetSum _ (fun s _ => ((h s).trunc (h' s) hm).const_mul (sign s))] at hb
  simp only [integral_const_mul] at hb
  rw [hp, Complex.norm_real, Real.norm_eq_abs]
  change |∑ s, V s| ≤ B at hb
  linarith only [(abs_sub_abs_le_abs_sub (∑ s, U s) (∑ s, V s)).trans huv,hb]


/- For upper primes we use the support argument of jinyouzhi in
Conjectures.TriangleLogSaving.Zj02. We keep both complex coefficients
without taking absolute values, to preserve the covariance in Zj04. -/
abbrev Pr (K : ℕ) := Fin (K+1)
open Complex (I exp)
open Real (cos sin)

def cp (p : ℕ) (z : ℂ) := (p:ℂ)^(-1/2-I*z)
def phase (n : ℕ) (x : Angle K) : ℂ :=
  Mesh12.e (∑ p : Pr K, (n.factorization p.val:ℝ) *
    (if K < p.val^2 then 2*Real.pi*x p else 0))

lemma phase_at (x : Angle K) {p : Pr K} (h : p ∈ top K) :
    phase p.val x = ZI.e (x p) := by
  obtain ⟨hp,ht⟩ := (Finset.mem_filter.mp h).2
  have ha : K < p.val ^ 2 := by nlinarith [hp.two_le]
  unfold phase
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _)]
  · rw [if_pos ha,hp.factorization_self,Nat.cast_one,one_mul]
    rfl
  intro r _ hne
  rw [hp.factorization, Finsupp.single_eq_of_ne (show r.val ≠ p.val from
    fun e => hne (Fin.ext e)),Nat.cast_zero,zero_mul]

lemma support_F (x y : Angle K) (hy : ∀ p, p ∉ top K → y p = x p) (z : ℂ) :
    F K y z - F K x z =
      ∑ p ∈ top K, (ZI.e (y p) * cp p.val z - ZI.e (x p) * cp p.val z) := by
  let T := (top K).image Fin.val
  have ht : T ⊆ Finset.Icc 1 K := by
    intro n hn
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.1.pos,Nat.le_of_lt_succ p.isLt⟩
  have he (n : ℕ) (hn : n ∈ Finset.Icc 1 K) (hn' : n ∉ T) : phase n y = phase n x := by
    unfold phase
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p ∈ top K
    · have hnd : ¬p.val ∣ n := by
        have hne : n ≠ p.val := fun e => hn' (Finset.mem_image.mpr ⟨p,h,e.symm⟩)
        obtain ⟨hn₁,hn₂⟩ := Finset.mem_Icc.mp hn
        obtain ⟨_,hl⟩ := (Finset.mem_filter.mp h).2
        rintro ⟨m,hm⟩
        have hm2 : 2 ≤ m := by
          by_contra! hu
          interval_cases m <;> simp at hm <;> omega
        have := Nat.mul_le_mul_left p.val hm2
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hnd,Nat.cast_zero,zero_mul,zero_mul]
    · rw [hy p h]
  change (∑ n ∈ Finset.Icc 1 K, phase n y * cp n z) -
    (∑ n ∈ Finset.Icc 1 K, phase n x * cp n z) = _
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset ht (by
    intro n hn hn'
    rw [he n hn hn',sub_self])]
  unfold T
  rw [Finset.sum_image Fin.val_injective.injOn]
  exact Finset.sum_congr rfl fun p hp => by rw [phase_at y hp,phase_at x hp]


def posAmp (G : ℂ → ℂ) (z : ℂ) := exp (I * SM23.th G z)
def negAmp (G : ℂ → ℂ) (z : ℂ) := conj (exp (-I * SM23.th G z))
def plus (G : ℂ → ℂ) (z : ℂ) (p : ℕ) := posAmp G z * cp p z
def minus (G : ℂ → ℂ) (z : ℂ) (p : ℕ) := negAmp G z * cp p (conj z)
def sCos (t : ℝ) := cos (2*Real.pi*t)
def sSin (t : ℝ) := sin (2*Real.pi*t)
def osc (G : ℂ → ℂ) (z : ℂ) (p : ℕ) (v : ℝ) :=
  ZI.e v * plus G z p + conj (ZI.e v * minus G z p)

lemma support_Y (x y : Angle K) (hy : ∀ p, p ∉ top K → y p = x p) (z : ℂ) :
    Y G K y z - Y G K x z =
      ∑ p ∈ top K, (osc G z p.val (y p) - osc G z p.val (x p)) := by
  have he : Y G K y z - Y G K x z =
      posAmp G z * (F K y z - F K x z) +
      conj (negAmp G z * (F K y (conj z) - F K x (conj z))) := by
    simp only [Y,posAmp,negAmp,map_mul,map_sub,starRingEnd_self_apply,Complex.star_def]
    ring
  rw [he,support_F x y hy,support_F x y hy,Finset.mul_sum,Finset.mul_sum,
    map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [osc,plus,minus,map_mul,map_sub]
  ring

lemma osc_eq (z : ℂ) (p : ℕ) (v : ℝ) :
    osc G z p v =
      (plus G z p + conj (minus G z p)) * (sCos v : ℂ) +
       I * (plus G z p - conj (minus G z p)) * (sSin v : ℂ) := by
  have he : ZI.e v = (sCos v : ℂ) + (sSin v : ℂ) * I := by
    unfold ZI.e sCos sSin
    rw [mul_comm I,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]
  simp only [osc,he,map_mul,map_add,Complex.conj_ofReal,Complex.conj_I]
  ring


abbrev Four := Ix → ℝ
def vec (z u : ℂ) : Four := ![z.re,z.im,u.re,u.im]
def fstC (v : Four) : ℂ := ⟨v 0,v 1⟩
def sndC (v : Four) : ℂ := ⟨v 2,v 3⟩
def dot (v w : Four) := ∑ i, v i * w i
def quad (a b w : Four) := dot a w ^ 2 + dot b w ^ 2
def mode (a b : Four) (v : ℝ) : Four :=
  fun i => a i * sCos v + b i * sSin v
def col (u v a b : ℂ) := vec (u + conj v) (a + conj b)
def row (u v a b : ℂ) := vec (I * (u - conj v)) (I * (a - conj b))

lemma vec_sub (z w u v : ℂ) : vec (z-u) (w-v) = vec z w - vec u v := by
  funext i
  fin_cases i <;> rfl

lemma vec_sum {α : Type} (s : Finset α) (f g : α → ℂ) :
    vec (∑ i ∈ s, f i) (∑ i ∈ s, g i) = ∑ i ∈ s, vec (f i) (g i) := by
  funext j
  rw [Finset.sum_apply]
  fin_cases j <;> simp [vec,Complex.re_sum,Complex.im_sum]

lemma vec_osc (z z' : ℂ) (p : ℕ) (t : ℝ) :
    vec (osc G z p t) (osc G z' p t) =
      mode (col (plus G z p) (minus G z p) (plus G z' p) (minus G z' p))
        (row (plus G z p) (minus G z p) (plus G z' p) (minus G z' p)) t := by
  rw [osc_eq,osc_eq]
  funext i
  fin_cases i <;> simp [col,row,mode,vec]

structure Block where
  g : ℂ → ℂ
  z : ℂ
  w : ℂ

def Block.ca (d : Block) (p : Pr K) :=
  col (plus d.g d.z p.val) (minus d.g d.z p.val) (plus d.g d.w p.val) (minus d.g d.w p.val)
def Block.cb (d : Block) (p : Pr K) :=
  row (plus d.g d.z p.val) (minus d.g d.z p.val) (plus d.g d.w p.val) (minus d.g d.w p.val)
def Block.value (d : Block) (x : Angle K) :=
  vec (Y d.g K x d.z) (Y d.g K x d.w)
def Block.wave (d : Block) (p : Pr K) (t : ℝ) := mode (d.ca p) (d.cb p) t

lemma Block.change (d : Block) (x y : Angle K) (hy : ∀ p, p ∉ top K → y p = x p) :
    d.value y - d.value x = ∑ p ∈ top K, (d.wave p (y p) - d.wave p (x p)) := by
  unfold value
  rw [← vec_sub,support_Y x y hy,support_Y x y hy,vec_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [vec_sub,vec_osc,vec_osc]
  rfl


def combine (w : Four) (u v a b : ℂ) :=
  conj (fstC w) * u + fstC w * v + conj (sndC w) * a + sndC w * b

lemma quad_eval (w : Four) (u v a b : ℂ) :
    quad (col u v a b) (row u v a b) w = ‖combine w u v a b‖ ^ 2 := by
  have hr : dot (col u v a b) w = (combine w u v a b).re := by
    simp [dot,col,vec,combine,fstC,sndC,Fin.sum_univ_four]
    ring
  have hi : dot (row u v a b) w = -(combine w u v a b).im := by
    simp [dot,row,vec,combine,fstC,sndC,Fin.sum_univ_four]
    ring
  rw [quad,hr,hi,neg_sq,Complex.sq_norm,Complex.normSq_apply]
  ring

def idx (z : ℂ) (c : ℝ) : ℂ := -1/2 - I*(z-c)
def rot (p : ℕ) (c : ℝ) := exp (-(I * (c:ℂ) * log p))
def init (K : ℕ) (z : ℂ) (c : ℝ) := exp (idx z c * log K)
def freq (K p : ℕ) (z : ℂ) (c : ℝ) := exp (idx z c * (log ((p:ℝ)/K) : ℂ))

lemma rot_norm (p : ℕ) (c : ℝ) : ‖rot p c‖ = 1 := by
  rw [rot,Complex.norm_exp]
  simp [-Complex.natCast_log]

lemma cp_factor {p : ℕ} (hp : 0 < p) (hK : 0 < K) (z : ℂ) (c : ℝ) :
    cp p z = rot p c * (init K z c * freq K p z c) := by
  unfold cp rot init freq
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0),
    ← Complex.natCast_log,Real.log_div (by positivity) (by positivity),
    Complex.ofReal_sub,← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold idx
  ring

lemma idx_bound {z : ℂ} (hr : |z.re-c| ≤ 11) (hi : |z.im| ≤ 1) : ‖idx z c‖ ≤ 16 := by
  have h : ‖z-(c:ℂ)‖ ≤ 12 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
    linarith
  unfold idx
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_neg,norm_one,Complex.norm_ofNat]
  linarith


def Block.energy (d : Block) (p : Pr K) (w : Four) := quad (d.ca p) (d.cb p) w

lemma Block.representation (d : Block) (hK : 0 < K) (hz : d.z ∈ strip D c)
    (hw : d.w ∈ strip D c) (w : Four) :
    ∃ a b : Ix → ℂ, (∀ i, ‖b i‖ ≤ 16) ∧ ∀ p ∈ top K,
      d.energy p w =
        ‖∑ i, a i * exp (b i * (log ((p.val:ℝ)/K) : ℂ))‖^2 := by
  let a : Ix → ℂ := ![conj (fstC w) * posAmp d.g d.z * init K d.z c,
    fstC w * negAmp d.g d.z * init K (conj d.z) c,
    conj (sndC w) * posAmp d.g d.w * init K d.w c,
    sndC w * negAmp d.g d.w * init K (conj d.w) c]
  let b : Ix → ℂ := ![idx d.z c,idx (conj d.z) c,idx d.w c,idx (conj d.w) c]
  refine ⟨a,b,?_,?_⟩
  · intro i
    fin_cases i
    · exact idx_bound hz.2.1 hz.2.2
    · exact idx_bound (z := conj d.z) hz.2.1 (by simpa using hz.2.2)
    · exact idx_bound hw.2.1 hw.2.2
    · exact idx_bound (z := conj d.w) hw.2.1 (by simpa using hw.2.2)
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2.1.pos
  unfold energy ca cb
  rw [quad_eval]
  have he : combine w (plus d.g d.z p.val) (minus d.g d.z p.val)
      (plus d.g d.w p.val) (minus d.g d.w p.val) =
      rot p.val c *  ∑ i, a i * exp (b i * (log ((p.val:ℝ)/K) : ℂ)) := by
    simp only [combine,plus,minus,cp_factor hp' hK _ c,Fin.sum_univ_four]
    simp [a,b,freq]
    ring
  rw [he,norm_mul,rot_norm,one_mul]

def Controlled (K : ℕ) (C : ℝ) : Prop :=
  ∀ P ⊆ top K, (top K).card ≤ 2*P.card →
    ∀ a b : Ix → ℂ, (∀ i, ‖b i‖ ≤ 16) →
      let f := fun p : Pr K => ∑ i, a i * exp (b i * (log ((p.val:ℝ)/K) : ℂ))
      ∀ q ∈ top K, (K:ℝ)*‖f q‖^2 ≤ C*log K*(∑ p ∈ P, ‖f p‖^2)

variable {P : Finset (Pr K)} {q : Ix → Pr K} {C : ℝ}
lemma Block.single_le (d : Block) (hK : 0 < K) (hz : d.z ∈ strip D c)
    (hw : d.w ∈ strip D c) (hc : Controlled K C)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card) (w : Four) {p : Pr K}
    (ht : p ∈ top K) :
    d.energy p w ≤ C * log K / K * (∑ r ∈ P, d.energy r w) := by
  obtain ⟨a,b,hb,he⟩ := d.representation hK hz hw w
  rw [he p ht,Finset.sum_congr rfl (fun r hr => he r (hp hr)),div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < (K:ℝ))).mpr
  rw [mul_comm]
  exact hc P hp hs a b hb p ht


def shift (P : Finset (Pr K)) (q : Ix → Pr K) (x : Angle K) (t : Four)
    (s : Sides) (y : Angle K) (p : Pr K) :=
  (if p ∈ P then y p else x p) + ∑ i ∈ s, if p = q i then t i else 0
def Block.inc (d : Block) (q : Ix → Pr K) (x : Angle K) (t : Four) (i : Ix) :=
  d.wave (q i) (x (q i) + t i) - d.wave (q i) (x (q i))
def Block.offset (d : Block) (P : Finset (Pr K)) (x : Angle K) :=
  d.value x - ∑ p ∈ P, d.wave p (x p)
def mask (P : Finset (Pr K)) (f : Pr K → Four) (p : Pr K) :=
  if p ∈ P then f p else 0
def embed (a b : Pr K → Four) (v : Ix → Four) (s : Sides) (y : Angle K) : Four :=
  fun i => (∑ p, (a p i * sCos (y p) + b p i * sSin (y p))) + ∑ j ∈ s, v j i

lemma shift_fixed (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (x y : Angle K)
    (s : Sides) (t : Four) (p : Pr K) (h : ∀ i ∈ s, p ≠ q i) :
    shift P q x t s y p = if p ∈ P then y p else x p := by
  unfold shift
  rw [Finset.sum_eq_zero (fun i hi => if_neg (h i hi)),add_zero]

lemma shift_free (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (x : Angle K)
    (t : Four) (s : Sides) :
    shift P q x t s = fun y p => if p ∈ P then y p else shift P q x t s x p := by
  funext y p
  split_ifs with h
  · rw [shift_fixed hq x y s t p (by
      intro i _ e
      exact (hq i).2 (e ▸ h)),if_pos h]
  simp only [shift,if_neg h]

lemma shift_cont (x : Angle K) (t : Four) (s : Sides) : Continuous (shift P q x t s) := by
  apply continuous_pi
  intro p
  unfold shift
  by_cases h : p ∈ P <;> simp only [h, if_true, if_false] <;> fun_prop

lemma Block.step_eq (d : Block) (hq : ∀ i, q i ∈ top K ∧ q i ∉ P)
    (hinj : Function.Injective q) (x y : Angle K) (s : Sides) (t : Four) (p : Pr K) :
    d.wave p (shift P q x t s y p) - d.wave p (x p) =
      (if p ∈ P then d.wave p (y p) - d.wave p (x p) else 0) +
      ∑ i ∈ s, if p = q i then d.inc q x t i else 0 := by
  by_cases h : ∃ i ∈ s, p = q i
  · obtain ⟨i,hi,rfl⟩ := h
    simp only [shift, if_neg (hq i).2, hinj.eq_iff, Finset.sum_ite_eq,hi, if_true,
      zero_add, inc]
  push Not at h
  rw [shift_fixed hq x y s t p h, Finset.sum_eq_zero (fun i hi => if_neg (h i hi)),add_zero]
  split <;> simp


lemma Block.embed_eq (d : Block) (P : Finset (Pr K)) (q : Ix → Pr K)
    (x y : Angle K) (s : Sides) (t : Four) :
    embed (mask P d.ca) (mask P d.cb) (d.inc q x t) s y =
      ∑ p ∈ P, d.wave p (y p) + ∑ i ∈ s, d.inc q x t i := by
  funext i
  simp only [embed,Pi.add_apply,Finset.sum_apply]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ P) (f := fun p =>
      mask P d.ca p i * sCos (y p) + mask P d.cb p i * sSin (y p)) (by
    intro p _ hp
    simp [mask,hp])]
  exact Finset.sum_congr rfl fun p hp => by simp [mask,hp,wave,mode]

lemma Block.affine (d : Block) (hp : P ⊆ top K)
    (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (hinj : Function.Injective q)
    (x y : Angle K) (s : Sides) (t : Four) :
    d.value (shift P q x t s y) = d.offset P x +
      embed (mask P d.ca) (mask P d.cb) (d.inc q x t) s y := by
  have hy (p : Pr K) (ht : p ∉ top K) : shift P q x t s y p = x p := by
    rw [shift_fixed hq x y s t p (fun i _ e => ht (e.symm ▸ (hq i).1)),
      if_neg (fun h => ht (hp h))]
  have hh := d.change x _ hy
  have he : (top K).filter (fun p => p ∈ P) = P := by
    ext p
    exact Finset.mem_filter.trans ⟨And.right,fun h => ⟨hp h,h⟩⟩
  simp_rw [d.step_eq hq hinj] at hh
  rw [Finset.sum_add_distrib,← Finset.sum_filter,he,Finset.sum_sub_distrib,
    Finset.sum_comm (s := top K) (t := s)] at hh
  simp only [Finset.sum_ite_eq',fun i => (hq i).1,if_true] at hh
  rw [d.embed_eq,offset,sub_eq_iff_eq_add.mp hh]
  abel


lemma dot_mode (a b w : Four) (v : ℝ) :
    dot (mode a b v) w = dot a w * sCos v + dot b w * sSin v := by
  simp only [dot,mode,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma change_sq (a b w : Four) (x t : ℝ) :
    dot (mode a b (x+t) - mode a b x) w ^ 2 ≤
      (4 * Real.pi * |t|)^2 * quad a b w := by
  have hd (r s : Four) : dot (r-s) w = dot r w - dot s w := by
    simp only [dot,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
  have hh : |2*Real.pi*(x+t)-2*Real.pi*x| = 2*Real.pi*|t| := by
    rw [show 2*Real.pi*(x+t)-2*Real.pi*x = 2*Real.pi*t by ring,abs_mul,abs_of_pos (by positivity)]
  have hc : (sCos (x+t)-sCos x)^2 ≤ (2*Real.pi*|t|)^2 := by
    rw [← sq_abs]
    gcongr
    exact (Real.abs_cos_sub_cos_le _ _).trans hh.le
  have hs : (sSin (x+t)-sSin x)^2 ≤ (2*Real.pi*|t|)^2 := by
    rw [← sq_abs]
    gcongr
    exact (Real.abs_sin_sub_sin_le _ _).trans hh.le
  rw [hd,dot_mode,dot_mode,quad]
  calc
    _ ≤ ((sCos (x+t)-sCos x)^2 + (sSin (x+t)-sSin x)^2) *
        (dot a w ^ 2 + dot b w ^ 2) := by
          nlinarith only [sq_nonneg (dot a w * (sSin (x+t)-sSin x) -
            dot b w * (sCos (x+t)-sCos x))]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hc,hs,sq_nonneg (Real.pi*|t|)]

def radius (C : ℝ) (K : ℕ) (t : Four) (i : Ix) :=
  4 * Real.pi * |t i| * sqrt (C * log K / K)

lemma Block.mask_energy (d : Block) (P : Finset (Pr K)) (w : Four) :
    (∑ p, quad (mask P d.ca p) (mask P d.cb p) w) = ∑ p ∈ P, d.energy p w := by
  rw [← Finset.sum_subset (Finset.subset_univ P)
    (f := fun p => quad (mask P d.ca p) (mask P d.cb p) w) (by
      intro p _ h
      simp [mask,h,quad,dot])]
  exact Finset.sum_congr rfl fun p hp => by simp [mask,hp,energy]

lemma Block.stable (d : Block) (hK : 0 < K) (hz : d.z ∈ strip D c)
    (hw : d.w ∈ strip D c) (hc : Controlled K C)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card)
    {δ : ℝ} (hδ : 0 < δ) (hsmall : C*log K/K ≤ δ) (p : Pr K) (w : Four) :
    quad (mask P d.ca p) (mask P d.cb p) w ≤
      δ * ∑ r, quad (mask P d.ca r) (mask P d.cb r) w := by
  rw [d.mask_energy]
  have h0 : 0 ≤ ∑ r ∈ P, d.energy r w :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  by_cases h : p ∈ P
  · simp only [mask,if_pos h]
    exact (d.single_le hK hz hw hc hp hs w (hp h)).trans (mul_le_mul_of_nonneg_right hsmall h0)
  simp only [mask,if_neg h]
  simpa [quad,dot] using mul_nonneg hδ.le h0

lemma Block.motion (d : Block) (hK : 0 < K) (hz : d.z ∈ strip D c)
    (hw : d.w ∈ strip D c) (hc : Controlled K C) (hC : 0 < C)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card)
    (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (x : Angle K) (t : Four) (i : Ix) (w : Four) :
    dot (d.inc q x t i) w ^ 2 ≤ radius C K t i ^ 2 *
      ∑ r, quad (mask P d.ca r) (mask P d.cb r) w := by
  have hl := Real.log_nonneg (show 1 ≤ (K:ℝ) by exact_mod_cast hK)
  rw [d.mask_energy,radius,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  exact (change_sq _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
    (d.single_le hK hz hw hc hp hs w (hq i).1) (sq_nonneg _))


def Smooth (U δ : ℝ) : Prop :=
  ∀ K : ℕ, ∀ (a b : Pr K → Four) (v : Ix → Four) (r : Ix → ℝ),
    (∀ i, 0 ≤ r i) →
    (∀ p w, quad (a p) (b p) w ≤ δ * ∑ x, quad (a x) (b x) w) →
    (∀ i w, dot (v i) w ^ 2 ≤ (r i)^2 * ∑ x, quad (a x) (b x) w) →
    ∀ f : Four → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
      |∫ y, delta (fun s x => f (embed a b v s x)) y ∂sample K| ≤ U * ∏ i, r i

lemma powers : (Finset.univ : Finset Ix).powerset = (Finset.univ : Finset Sides) := by
  ext s
  simp

lemma smooth_exists : ∃ U δ : ℝ, 0 < U ∧ 0 < δ ∧ Smooth U δ := by
  obtain ⟨U,δ,hU,hδ,h⟩ := Conjectures.TriangleLogSaving.Zj05
  refine ⟨U,δ,hU,hδ,?_⟩
  intro K a b v r hr hq hv f hf hf'
  have e := (h (K+1) a b v r hr hq hv f hf hf').2
  rw [powers] at e
  exact e

def cutPair (k : ℝ) (v : Four) := cut k (fstC v) * cut k (sndC v)
lemma cutPair_meas (k : ℝ) : Measurable (cutPair k) := by
  apply Measurable.mul
  · apply (cut_meas k).comp
    unfold fstC; simp only [Complex.mk_eq_add_mul_I]; fun_prop
  apply (cut_meas k).comp
  unfold sndC; simp only [Complex.mk_eq_add_mul_I]; fun_prop

variable {U δ : ℝ}

lemma Smooth.scaled (h : Smooth U δ) (a b : Pr K → Four) (v : Ix → Four)
    (r : Ix → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hq : ∀ p w, quad (a p) (b p) w ≤ δ * ∑ x, quad (a x) (b x) w)
    (hv : ∀ i w, dot (v i) w ^ 2 ≤ (r i)^2 * ∑ x, quad (a x) (b x) w)
    (u : Four) (hm : 1 ≤ 10 * log κ) :
    |∫ y, delta (fun s x => cutPair κ (u + embed a b v s x)) y ∂sample K| ≤
      (U * ∏ i, r i) * (10 * log κ)^2 := by
  let m := 10*log κ
  have h0 : 0 < m := by unfold m; linarith
  let f := fun w => cutPair κ (u+w) / m^2
  have hf : Measurable f := ((cutPair_meas κ).comp
    (measurable_const.add measurable_id)).div_const _
  have hb (w : Four) : |f w| ≤ 1 := by
    unfold f cutPair
    rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos h0),div_le_iff₀ (by positivity),one_mul,sq]
    exact mul_le_mul (clip_le h0.le _) (clip_le h0.le _) (abs_nonneg _) h0.le
  have ht := h K a b v r hr hq hv f hf hb
  simp only [delta,f, ← mul_div_assoc,← Finset.sum_div,integral_div,abs_div,
    abs_of_pos (sq_pos_of_pos h0)] at ht
  exact (div_le_iff₀ (by positivity : 0 < m^2)).mp ht


lemma Block.bounded (d : Block) (hK : 0 < K) (hz : d.z ∈ strip D c)
    (hw : d.w ∈ strip D c) (hc : Controlled K C) (hC : 0 < C)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card)
    (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (hinj : Function.Injective q)
    (hδ : 0 < δ) (hsmall : C*log K/K ≤ δ) (hh : Smooth U δ)
    (x : Angle K) (t : Four) (hm : 1 ≤ 10 * log κ) :
    |∫ y, delta (fun s y =>
      cut κ (Y d.g K (shift P q x t s y) d.z) * cut κ (Y d.g K (shift P q x t s y) d.w)) y
      ∂sample K| ≤ (U * ∏ i, radius C K t i) * (10 * log κ)^2 := by
  have h := hh.scaled (mask P d.ca) (mask P d.cb) (d.inc q x t) (radius C K t)
    (by intro i; unfold radius; positivity) (d.stable hK hz hw hc hp hs hδ hsmall)
    (d.motion hK hz hw hc hC hp hs hq x t) (d.offset P x) hm
  simp_rw [← d.affine hp hq hinj] at h
  exact h

def rho (t : Four) := ∏ i, |t i|
def threshold (K : ℕ) (t : Four) := ((K:ℝ)/rho t)^2

lemma prod_radius (C : ℝ) (hC : 0 < C) (hK : 0 < K) (t : Four) :
    (∏ i, radius C K t i) = (4 * Real.pi)^4 * (C*log K/K)^2 * rho t := by
  have hl : 0 ≤ log K := Real.log_nonneg (by exact_mod_cast hK)
  simp only [radius,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Ix,Fintype.card_fin]
  rw [show sqrt (C*log K/K)^4 = (C*log K/K)^2 by
    rw [show 4=(2:ℕ)*2 from rfl,pow_mul,Real.sq_sqrt (by positivity)]]
  unfold rho
  ring

lemma rho_bounds {t : Four} (ht : ∀ i, 0 < |t i| ∧ |t i| ≤ 1/2) :
    0 < rho t ∧ rho t ≤ 1 := by
  constructor
  · exact Finset.prod_pos fun i _ => (ht i).1
  have he : (∏ i, |t i|) ≤ ∏ _ : Ix, (1:ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => by linarith [(ht i).2])
  simpa [rho] using he

lemma threshold_bounds (hK : 0 < K) (hl : 1 ≤ log K) {t : Four}
    (ht : ∀ i, 0 < |t i| ∧ |t i| ≤ 1/2) :
    (K:ℝ) ≤ threshold K t ∧ 1 ≤ log (K/rho t) ∧
    10 * log (threshold K t) = 20 * log (K/rho t) := by
  obtain ⟨h,h'⟩ := rho_bounds ht
  have hK' : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have h1 : (K:ℝ) ≤ K / rho t := le_div_self (by positivity) h h'
  refine ⟨h1.trans (le_self_pow₀ (hK'.trans h1) (by decide : (2:ℕ) ≠ 0)),
    hl.trans (Real.log_le_log (by positivity) h1), ?_⟩
  rw [threshold,Real.log_pow]
  push_cast
  ring


def factorC (C U T : ℝ) := 400*U*(4*Real.pi)^4*C^2 + 320*(1+4*T)
def budget (K : ℕ) (t : Four) (C U T : ℝ) :=
  factorC C U T * (log K)^2 / (K:ℝ)^2 * rho t * (log (K/rho t))^2

lemma combine_bounds (hK : 0 < K) (hl : 1 ≤ log K) {t : Four}
    (ht : ∀ i, 0 < |t i| ∧ |t i| ≤ 1/2) (hC : 0 < C) (hT : 0 < T) (U : ℝ) :
    (U * ∏ i, radius C K t i) * (10 * log (threshold K t))^2 +
      16 * ((10 * log (threshold K t)) * (1+4*T)/threshold K t) ≤ budget K t C U T := by
  obtain ⟨h,h'⟩ := rho_bounds ht
  obtain ⟨_,he,he'⟩ := threshold_bounds hK hl ht
  have hm : rho t * log (K/rho t) ≤ (log K)^2 * (log (K/rho t))^2 := by
    apply mul_le_mul _ _ (by linarith) (by positivity)
    · exact h'.trans (one_le_pow₀ hl)
    exact le_self_pow₀ he (by decide)
  rw [prod_radius C hC hK t,he']
  have haux := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 320*(1+4*T)*rho t/(K:ℝ)^2 by positivity)
  unfold budget factorC threshold
  rw [div_pow,div_pow,div_div_eq_mul_div]
  linear_combination haux

lemma Block.estimate (d : Block) (hK : 0 < K) (hl : 1 ≤ log K)
    (hz : d.z ∈ strip D c) (hw : d.w ∈ strip D c)
    (hc : Controlled K C) (hC : 0 < C) (hT : 0 < T)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card)
    (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (hinj : Function.Injective q)
    (hδ : 0 < δ) (hsmall : C*log K/K ≤ δ) (hh : Smooth U δ)
    (x : Angle K) (t : Four) (ht : ∀ i, 0 < |t i| ∧ |t i| ≤ 1/2)
    (hf : ∀ s, Tail (sample K) (threshold K t) T
      (fun y => Y d.g K (shift P q x t s y) d.z))
    (hf' : ∀ s, Tail (sample K) (threshold K t) T
      (fun y => Y d.g K (shift P q x t s y) d.w)) :
    ‖pair (sample K) (fun s y => logAt d.g K (shift P q x t) s y d.z)
      (fun s y => logAt d.g K (shift P q x t) s y d.w)‖ ≤ budget K t C U T := by
  letI : IsProbabilityMeasure (sample K) := ZIMix.probability _
  obtain ⟨hk,ht',hh'⟩ := threshold_bounds hK hl ht
  have hm : 1 ≤ 10 * log (threshold K t) := by linarith
  have hb := d.bounded hK hz hw hc hC hp hs hq hinj hδ hsmall hh x t hm
  have h1 : 1 ≤ threshold K t := le_trans (by exact_mod_cast hK) hk
  exact (trim hf hf' hm h1 hT.le hb).trans (combine_bounds hK hl ht hC hT U)


lemma small_ratio (C : ℝ) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, C * log K / K ≤ δ := by
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hu : Tendsto (fun K : ℕ => C * log K / K) atTop (𝓝 0) := by
    simpa [Function.comp_def,← mul_div_assoc] using
      (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  exact hu.eventually (ge_mem_nhds hδ)

def Balls (G : ℂ → ℂ) (P : Finset (Pr K)) (B : ℝ) : Prop :=
  ∀ x : Angle K, ∀ (z a : ℂ) (r : ℝ), 0 < r →
    (sample K).real {y | ‖Y G K (fun p => if p ∈ P then y p else x p) z + a‖ ≤ r} ≤
      B * sqrt (log K) * r

lemma tail_exists (B : ℝ) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ K : ℕ in atTop, 0 < K → 1 ≤ log K →
    ∀ {G : ℂ → ℂ} {D V : Set ℂ}, SM23.IsLogGamma G → D ⊆ interior V → V ⊆ SM23.Dom K →
      Regular V (Y G K) → ∀ {P : Finset (Pr K)} {q : Ix → Pr K}, Balls G P B →
      (∀ i, q i ∈ top K ∧ q i ∉ P) → ∀ (x : Angle K) (t : Four),
      (∀ i, 0 < |t i| ∧ |t i| ≤ 1/2) → ∀ z ∈ D, ∀ s,
        Tail (sample K) (threshold K t) T
          (fun y => Y G K (shift P q x t s y) z) := by
  obtain ⟨T,hT,h⟩ := ZJ3.excess_moment B hB
  refine ⟨T,hT,?_⟩
  filter_upwards [SM23.mesh_upper] with K hcap
  intro hK hl G D V hg hi hd hy P q hb hq x t ht z hz s
  letI : IsProbabilityMeasure (sample K) := ZIMix.probability _
  have hm := (ZJ3.fiber_cont hi hy (shift P q x t s) (shift_cont x t s) hz).measurable
  have hk := (threshold_bounds hK hl ht).1
  have h1 : 1 ≤ threshold K t := le_trans (by exact_mod_cast hK) hk
  have hu (y) : ‖Y G K (shift P q x t s y) z‖ ≤ threshold K t ^ 10 :=
    (hcap G hg z (hd (interior_subset (hi hz))) _).trans (by gcongr)
  have hs (a : ℂ) (r : ℝ) (hr : 0 < r) :
      (sample K).real {y | ‖Y G K (shift P q x t s y) z + a‖ ≤ r} ≤
        B * sqrt (log (threshold K t)) * r := by
    rw [shift_free hq x t s]
    refine (hb (shift P q x t s x) z a r hr).trans ?_
    gcongr
  obtain ⟨h2,h3⟩ := h (sample K) _ h1 _ hm.aemeasurable hu hs
  exact ⟨hm,h2,h3⟩


def total (H C U T : ℝ) := (3*H)^2 * factorC C U T
lemma factor_pos (hC : 0 < C) (hU : 0 < U) (hT : 0 < T) :
    0 < factorC C U T := by unfold factorC; positivity

lemma conclude (hK : 0 < K) (hl : 1 ≤ log K)
    (hD : IsCompact D) (hi : D ⊆ interior V) (hy : Regular V (Y G K))
    (hw : Test D (w a c L)) (ha : 1 ≤ a) (hb : a ≤ 10) (hL : 100 ≤ L)
    (hupper : L ≤ 3 * log K) {H : ℝ} (hH : 0 < H) (hk : Kern L (w a c L) (H*L))
    (hc : Controlled K C) (hC : 0 < C) (hU : 0 < U) (hT : 0 < T)
    (hp : P ⊆ top K) (hs : (top K).card ≤ 2*P.card)
    (hq : ∀ i, q i ∈ top K ∧ q i ∉ P) (hinj : Function.Injective q)
    (hδ : 0 < δ) (hsmall : C*log K/K ≤ δ) (hh : Smooth U δ)
    (x : Angle K) (t : Four) (ht : ∀ i, 0 < |t i| ∧ |t i| ≤ 1/2)
    (hf : ∀ z ∈ D, ∀ s, Tail (sample K) (threshold K t) T
      (fun y => Y G K (shift P q x t s y) z)) :
    let W := windowAt D a c L G K (shift P q x t)
    let F := fun x => ∑ s, sign s * ‖W s x‖^2
    Integrable F (sample K) ∧
      |∫ y, F y ∂sample K| ≤ total H C U T * (log K)^4 / (K:ℝ)^2 * rho t * (log (K/rho t))^2 := by
  letI : IsProbabilityMeasure (sample K) := ZIMix.probability _
  have hp' := factor_pos hC hU hT
  have hr := (rho_bounds ht).1
  have h0 : 0 ≤ budget K t C U T := by unfold budget; positivity
  have hpair (z : ℂ) (hz : z ∈ strip D c) (z' : ℂ) (hz' : z' ∈ strip D c) :=
    Block.estimate ⟨G,z',z⟩ hK hl hz' hz hc hC hT hp hs hq hinj hδ hsmall hh x t ht
      (hf z' hz'.1) (hf z hz.1)
  have e := window_bound hD hi hy hw (u := shift P q x t) (shift_cont x t)
    ha hb hL hk h0 (fun z hz => ⟨fun s => (hf z hz.1 s).single, hpair z hz⟩)
  refine ⟨e.1, e.2.trans ?_⟩
  calc
    _ ≤ (H * (3 * log K))^2 * budget K t C U T := by
      have hL' : 0 ≤ L := by linarith
      gcongr
    _ = _ := by unfold budget total; ring

end
end KingOrbitWindow
open KingOrbitWindow


theorem Conjectures.TriangleLogSaving.Zj06 : (∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, 100 ≤ K₀ ∧ ∀ (K : ℕ) (t : ℝ), K₀ ≤ K → 0 < t →
let l := 2*Real.sqrt t

(∀ u ∈ Set.Icc t (t+l), ⌊Real.sqrt (u/(2*Real.pi))⌋₊ = K) →
∀ G : ℂ → ℂ, G (1/4) = (Real.log ‖Complex.Gamma (1/4)‖:ℂ) →
(∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ G w ∧ Complex.exp (G w) = Complex.Gamma w) →
let θ : ℂ → ℂ := fun z => (G (1/4+Complex.I*z/2)-G (1/4-Complex.I*z/2))/(2*Complex.I)
  - z*(Real.log Real.pi:ℂ)/2
let v : ℝ → ℝ := fun u => (deriv θ (u:ℂ)).re
let a := l/(K:ℝ)

let R : ℂ → ℂ := fun z =>
  let y := z/(2*(Real.pi:ℂ))
  let p := y^(1/2:ℂ)-(K:ℂ)
  let C₀ := if p = 1/4 ∨ p = 3/4 then (1/2:ℂ) else
    Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))/Complex.cos (2*(Real.pi:ℂ)*p)
  (-1:ℂ)^(K-1)*y^(-1/4:ℂ)*C₀
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let F : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  ∑ n ∈ Finset.Icc 1 K, e (∑ p : Fin (K+1),
    (n.factorization p.val:ℝ)*(if K < p.val^2 then 2*Real.pi*x p else 0)) * (n:ℂ)^(-1/2-Complex.I*z)
let Y : (Fin (K+1) → ℝ) → ℂ → ℂ := fun x z =>
  let u := θ z
  R z + Complex.exp (Complex.I*u)*F x z + Complex.exp (-Complex.I*u)*star (F x (star z))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
let L := 2*v (t+l/2)+11/5
let J := Finset.Icc 1 (K-2)
let c : ℕ → ℝ := fun j => t+((j:ℝ)+1/2)*a
let h : ℝ → ℝ := fun y => Real.cosh y * g (max 0 (2*|y|-1))
let w : ℕ → ℂ → ℂ := fun j z => ((g ((z.re-c j)/a)*h (L*z.im):ℝ):ℂ)*e (L*z.re)
let W : (ℂ → ℂ) → ℕ → ℂ := fun f j =>
  ∑ᶠ z : ℂ, if t ≤ z.re ∧ z.re ≤ t+l ∧ |z.im| ≤ 1/L then
    (analyticOrderNatAt f z : ℂ)*w j z else 0
let X : (Fin (K+1) → ℝ) → ℕ → ℝ := fun x j => ‖W (Y x) j‖^2
let B := Set.Icc (0:(Fin (K+1) → ℝ)) 1
let top := Finset.univ.filter (fun p : Fin (K+1) => p.val.Prime ∧ K < 2*p.val)
∀ P : Finset (Fin (K+1)), P ⊆ top → top.card ≤ 2*P.card →
  ∀ q : Fin 4 → Fin (K+1), Function.Injective q →
  (∀ i, q i ∈ top ∧ q i ∉ P) →
  ∀ (x : Fin (K+1) → ℝ) (j : ℕ), j ∈ J →
    ∀ t₀ : Fin 4 → ℝ, (∀ i, 0 < |t₀ i| ∧ |t₀ i| ≤ 1/2) →
      let ρ := ∏ i, |t₀ i|
      let F := fun (S : Finset (Fin 4)) (y : Fin (K+1) → ℝ) =>
        X (fun p => (if p ∈ P then y p else x p) +
          ∑ i ∈ S, if p = q i then t₀ i else 0) j
      let D := fun y => ∑ S ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (-1:ℝ)^S.card * F S y
      MeasureTheory.IntegrableOn D B ∧
      |∫ y in B, D y| ≤ C*(Real.log K)^4/(K:ℝ)^2 * ρ * (Real.log (K/ρ))^2) := by
  obtain ⟨C,hC,N,_,hc⟩ := Conjectures.TriangleLogSaving.Zj04
  obtain ⟨U,δ,hU,hδ,hsmooth⟩ := smooth_exists
  obtain ⟨M,hM,hm⟩ := ZIMix.balls
  obtain ⟨T,hT,htail⟩ := tail_exists M hM
  obtain ⟨H,hH,hker⟩ := ZIWindow.kernels
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp
    (((Mesh12.setup.and ZIFlow.scales).and (hm.and htail)).and
      ((small_ratio C hδ).and ZJ3.scale))
  refine ⟨total H C U T, by
    have := factor_pos hC hU hT
    unfold total
    positivity, max (max N n) 100, by omega, ?_⟩
  intro K t hK ht l hwin G hg₀ hg θ v a R e F Y g L J c h w W X B top P hP hcard
    q hinj hq x j hj t₀ ht₀ ρ F₀ D
  obtain ⟨⟨⟨hsetup,hbase,hscale⟩,hball,htr⟩,hsmall,hlog,_⟩ := hn K (by omega)
  have hG : SM23.IsLogGamma G := ⟨hg₀,hg⟩
  obtain ⟨_,hL,⟨V,hV,hi,hDom⟩,hcen⟩ := hsetup t ht hwin G hG
  obtain ⟨ha,hb,hupper⟩ := hscale t ht hwin G hG
  obtain ⟨hl,hr⟩ := hcen j hj
  have hy := Mesh12.regular K hbase G hG V hV hDom
  obtain ⟨hD,hw,heq⟩ := Mesh12.window (by linarith : 0 < a) hL hl hr
  have hk : 0 < K := by omega
  have hlg : 1 ≤ Real.log K := by linarith
  have hballs : Balls G P M := hball t ht hwin G hG P hP hcard
  have htails := htr hk hlg hG hi hDom hy hballs hq x t₀ ht₀
  have hmain := conclude hk hlg hD hi hy hw ha hb hL hupper hH (hker ha hb hL hw)
    (hc K (by omega)) hC hU hT hP hcard hq hinj hδ hsmall hsmooth x t₀ ht₀ htails
  have eD : D = fun y => ∑ s, sign s *
      ‖windowAt (Mesh12.box t l) a (c j) L G K (shift P q x t₀) s y‖ ^ 2 := by
    funext y
    unfold D
    rw [powers]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hh : W (Y (shift P q x t₀ s y)) j =
        windowAt (Mesh12.box t l) a (c j) L G K (shift P q x t₀) s y :=
      heq (Mesh12.Y G K (shift P q x t₀ s y))
    change sign s * ‖W (Y (shift P q x t₀ s y)) j‖^2 = _
    rw [hh]
  rw [eD]
  exact hmain
