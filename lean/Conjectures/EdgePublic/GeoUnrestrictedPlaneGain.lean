import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Push
import Mathlib.Tactic.LinearCombination
/- 
Planar gain at high exponents.

The main point is the two-intersection bound for almost every line.
We continue the reflected logarithmic derivative off the discrete zeros
and apply the linear-growth form of Liouville to a removable quotient.
A bounded primitive then controls concentration in each coordinate.
Averaging the resulting window estimate pays for windows of large loss.
-/
namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

/- The logarithmic derivative divided by π reflects every maximum.
   If the fixed set is uncountable, continuation gives an inverse relation. -/
def G (f : ℂ → ℂ) (z : ℂ) := deriv f z / (f z * π)
def fixed (f : ℂ → ℂ) := {z : ℂ | f z ≠ 0 ∧ G f z = conj z}

lemma cp {A U : Set ℂ} (h : ∀ᶠ z in codiscreteWithin U, z ∉ A) :
    (A ∩ U).Countable := by
  let _ : DiscreteTopology (A ∩ U : Set ℂ) := (isDiscrete_of_codiscreteWithin h).to_subtype
  exact countable_coe_iff.mp (TopologicalSpace.separableSpace_iff_countable.mp inferInstance)

variable {f : ℂ → ℂ}

lemma nz (hf : Differentiable ℂ f) {a : ℂ} (ha : f a ≠ 0) :
    ∀ᶠ z in codiscreteWithin (univ : Set ℂ), f z ≠ 0 :=
  ((show AnalyticOnNhd ℂ f univ from fun z _ => hf.analyticAt z).eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    fun h => ha (h (mem_univ a))

lemma np : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero

lemma ag (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    AnalyticAt ℂ (G f) z :=
  (hf.deriv.analyticAt z).fun_div ((hf.analyticAt z).mul analyticAt_const) (mul_ne_zero hz np)

lemma reflect (hf : Differentiable ℂ f) (hn : ¬(fixed f).Countable)
    {a z : ℂ} (ha : f a ≠ 0) (hz : f z ≠ 0) (hw : f (conj (G f z)) ≠ 0) :
    G f (conj (G f z)) = conj z := by
  let Z := {u | f u = 0}
  have hc : Z.Countable := by simpa using cp (A := Z) (nz hf ha)
  have hu := (hc.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  let H (u : ℂ) := deriv f (conj (G f u)) - conj u * (f (conj (G f u)) * π)
  have ca (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
      Differentiable ℂ (conj ∘ g ∘ conj) := fun u => by
    simpa using (hg (conj u)).conj_conj
  have hh : AnalyticOnNhd ℂ (conj ∘ H) Zᶜ := by
    intro u h
    have hg := ag hf (show f u ≠ 0 from h)
    have q := ((ca _ hf.deriv).analyticAt (G f u)).comp hg
    have r := ((ca _ hf).analyticAt (G f u)).comp hg
    simpa [Function.comp_def, H, Pi.sub_def, Pi.mul_def, id_def] using
      q.sub (analyticAt_id.mul (r.mul (analyticAt_const (v := (π : ℂ)))))
  rcases hh.eqOn_zero_or_eventually_ne_zero_of_preconnected hu with he | he
  · have h : H z = 0 := by simpa using (show conj (H z) = 0 from he (show z ∈ Zᶜ from hz))
    exact (div_eq_iff (mul_ne_zero hw np)).mpr (sub_eq_zero.mp h)
  · exfalso
    apply hn
    apply Set.Countable.mono _ (cp (A := {u : ℂ | (conj ∘ H) u = 0}) he)
    intro u h
    refine ⟨?_,h.1⟩
    have h' := (div_eq_iff (mul_ne_zero h.1 np)).mp h.2
    simp [H,h.2,h']

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma extLin {H : ℂ → ℂ} {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ z : ℂ, ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ H w ∧ ‖H w‖ ≤ A + B * ‖w‖) :
    ∃ u v : ℂ, ∀ z, DifferentiableAt ℂ H z → H z = u*z+v := by
  let Q := fun z : ℂ => limUnder (𝓝[≠] z) H
  have eq (z : ℂ) (hz : DifferentiableAt ℂ H z) : Q z = H z :=
    (hz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have lim (z : ℂ) : Tendsto H (𝓝[≠] z) (𝓝 (Q z)) := by
    refine Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
      ((h z).mono fun _ hw => hw.1) ?_
    have t : Tendsto (fun w : ℂ => A+B*‖w‖+‖H z‖) (𝓝[≠] z) (𝓝 (A+B*‖z‖+‖H z‖)) :=
      (show Continuous (fun w : ℂ => A+B*‖w‖+‖H z‖) by fun_prop).continuousWithinAt
    obtain ⟨C,hC⟩ := t.isBoundedUnder_le
    refine ⟨C, show ∀ᶠ w in 𝓝[≠] z, ‖H w - H z‖ ≤ C from ?_⟩
    change ∀ᶠ w in 𝓝[≠] z, A+B*‖w‖+‖H z‖ ≤ C at hC
    filter_upwards [h z,hC] with w hw hc
    exact (norm_sub_le _ _).trans ((add_le_add_left hw.2 _).trans hc)
  have dq : Differentiable ℂ Q := by
    intro z
    have e : Q =ᶠ[𝓝[≠] z] H := (h z).mono fun w hw => eq w hw.1
    refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at e
      filter_upwards [h z, self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_eventually_nhds.mpr e)] with w hw hw' e'
      apply hw.1.congr_of_eventuallyEq
      filter_upwards [e',isOpen_compl_singleton.mem_nhds hw'] with u hu hu' using hu hu'
    · unfold ContinuousAt
      rw [← nhdsNE_sup_pure z, tendsto_sup]
      exact ⟨(lim z).congr' e.symm, tendsto_pure_nhds _ _⟩
  obtain ⟨p,hp,he⟩ := dq.exists_eq_polynomial_eval_of_isBigO_pow (n := 1)
    (Asymptotics.isBigO_iff.mpr ⟨A+B,by
      filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with z hz
      have q : ‖Q z‖ ≤ A+B*‖z‖ :=
        le_of_tendsto_of_tendsto (lim z).norm
          ((show Continuous (fun w : ℂ => A+B*‖w‖) by fun_prop).continuousWithinAt)
          ((h z).mono fun _ hw => hw.2)
      rw [pow_one,add_mul]
      exact q.trans (add_le_add_left (le_mul_of_one_le_right hA hz) _ )⟩)
  refine ⟨p.coeff 1,p.coeff 0,fun z hz => ?_⟩
  rw [← eq z hz,he]
  conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one hp]
  simp

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 600000 in
lemma rigid {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ¬(fixed f).Countable)
    {a : ℂ} (ha : a ∈ fixed f) :
    ∃ u v : ℂ, ∀ z ∈ fixed f, z ≠ a → (z-a)/conj (z-a) = u*z+v := by
  let H (z : ℂ) := (z-a)/(G f z - conj a)
  have ha' := ha.1
  have hg := ag hf ha'
  obtain ⟨C,hC,ht⟩ := hg.differentiableAt.isBigO_sub.exists_pos
  obtain ⟨δ,hδ,he⟩ := Metric.eventually_nhds_iff.mp
    (ht.bound.and (hf.continuous.continuousAt.eventually_ne ha'))
  have hnz {z : ℂ} (hza : z ≠ a) (hz : f z ≠ 0) : G f z ≠ conj a := by
    intro h
    have e := reflect hf hn ha' hz (by simpa [h])
    rw [h,starRingEnd_self_apply,ha.2] at e
    apply hza; simpa using congrArg (starRingEnd ℂ) e.symm
  have dh {z : ℂ} (hza : z ≠ a) (hz : f z ≠ 0) : DifferentiableAt ℂ H z :=
    ((differentiableAt_id (𝕜 := ℂ) (x := z)).sub_const a).div ((ag hf hz).differentiableAt.sub_const _)
      (sub_ne_zero.mpr (hnz hza hz))
  obtain ⟨u,v,eq⟩ := extLin (H := H) (A := C + ‖a‖ / δ) (B := δ⁻¹) (by positivity) (by
    intro x
    have ev := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp
      (nz hf ha') x (mem_univ x)
    have ev' : ∀ᶠ z in 𝓝[≠] x, z ≠ a := by
      by_cases e : x = a
      · subst x; exact self_mem_nhdsWithin
      · exact eventually_ne_nhdsWithin e
    filter_upwards [ev,ev'] with z hz hza
    specialize hz (mem_univ z)
    refine ⟨dh hza hz,?_⟩
    unfold H
    rw [norm_div]
    have dp := norm_pos_iff.mpr (sub_ne_zero.mpr (hnz hza hz))
    rcases lt_or_ge ‖G f z - conj a‖ δ with h | h
    · obtain ⟨e,w⟩ := he (y := conj (G f z)) (by
        rw [dist_eq_norm,← Complex.norm_conj,map_sub,starRingEnd_self_apply]; exact h)
      rw [reflect hf hn ha' hz w,ha.2,← map_sub,Complex.norm_conj,
        ← Complex.norm_conj (conj (G f z) - a),map_sub,starRingEnd_self_apply] at e
      exact ((div_le_iff₀ dp).mpr e).trans
        (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
    · calc
        _ ≤ (‖z‖ + ‖a‖) / δ := div_le_div₀ (by positivity) (norm_sub_le _ _) hδ h
        _ ≤ _ := by rw [add_div,div_eq_inv_mul ‖z‖]; linarith)
  refine ⟨u,v,fun z hz h => ?_⟩
  simpa [H,hz.2] using eq z (dh h hz.1)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

def e (d : Bool) : ℂ := if d then Complex.I else 1
def σ (d : Bool) : ℂ := if d then -1 else 1
def ord (d : Bool) (z : ℂ) := if d then z.re else z.im
def P (d : Bool) (x y : ℝ) : ℂ := (x:ℂ)*e d + (y:ℂ)*e (!d)

lemma ord_P (d : Bool) (x y : ℝ) : ord d (P d x y) = y := by
  cases d <;> simp [P,e,ord]

lemma p_inj (d : Bool) {a b y : ℝ} (h : b ≠ a) : P d b y ≠ P d a y := by
  cases d <;> simp [P,e,Complex.ext_iff,h]

lemma p_ratio (d : Bool) {a b y : ℝ} (h : b ≠ a) :
    (P d b y-P d a y)/conj (P d b y-P d a y) = σ d := by
  rw [div_eq_iff (by rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]; exact sub_ne_zero.mpr (p_inj d (y := y) h))]
  cases d <;> simp [P,e,σ]; ring

lemma ord_eq (d : Bool) {a b : ℂ} (h : b ≠ a) (he : (b-a)/conj (b-a) = σ d) :
    ord d b = ord d a := by
  have h' := (div_eq_iff (by rw [map_ne_zero_iff _ (starRingEnd ℂ).injective]; exact sub_ne_zero.mpr h)).mp he
  cases d <;> simp [σ,ord,Complex.ext_iff] at * <;> linarith

lemma two {f : ℂ → ℂ} (hf : Differentiable ℂ f) (d : Bool) :
    ∀ᵐ y : ℝ, ∃ a b : ℝ, ∀ x, P d x y ∈ fixed f → x = a ∨ x = b := by
  by_cases hc : (ord d '' fixed f).Countable
  · filter_upwards [ae_iff.mpr (show volume {y | ¬y ∉ ord d '' fixed f} = 0 from by
      simpa only [not_not,ofPred_mem_eq] using hc.measure_zero volume)] with y hy
    exact ⟨0,0,fun x hx => (hy ⟨_,hx,ord_P d x y⟩).elim⟩
  apply Eventually.of_forall
  intro y
  by_contra! h
  obtain ⟨a,ha,_,_⟩ := h 0 0
  obtain ⟨b,hb,hba,_⟩ := h a a
  obtain ⟨c,hc',hca,hcb⟩ := h a b
  obtain ⟨u,v,eq⟩ := rigid hf (fun H => hc (H.image _)) ha
  have q := (eq _ hb (p_inj d hba)).symm.trans (p_ratio d hba)
  have r := (eq _ hc' (p_inj d hca)).symm.trans (p_ratio d hca)
  have hu : u = 0 := (mul_eq_zero.mp (show u*(P d c y-P d b y) = 0 from by
    rw [mul_sub]; exact sub_eq_zero.mpr (add_right_cancel (r.trans q.symm)))).resolve_right
      (sub_ne_zero.mpr (p_inj d hcb))
  subst u
  simp only [zero_mul,zero_add] at q eq
  apply hc
  apply (countable_singleton y).mono
  rintro _ ⟨z,hz,rfl⟩
  by_cases H : z = P d a y
  · subst z; exact ord_P d a y
  · exact (ord_eq d H ((eq _ hz H).trans q)).trans (ord_P d a y)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

def S (f : ℂ → ℂ) (z : ℂ) := ‖f z‖ * exp (-π * ‖z‖^2 / 2)
def B (d : Bool) (f : ℂ → ℂ) (z : ℂ) := π * ((G f z - conj z)*e d).re
def K (d : Bool) (f : ℂ → ℂ) (z : ℂ) := π * ((deriv (G f) z * σ d).re - 1)

lemma sn (f : ℂ → ℂ) (z : ℂ) : 0 ≤ S f z := by unfold S; positivity
lemma sp {f : ℂ → ℂ} {z : ℂ} (h : f z ≠ 0) : 0 < S f z :=
  mul_pos (norm_pos_iff.mpr h) (exp_pos _)
lemma sc {f : ℂ → ℂ} (h : Continuous f) : Continuous (S f) := by unfold S; fun_prop

lemma dre {g : ℝ → ℂ} {x : ℝ} {a : ℂ} (h : HasDerivAt g a x) :
    HasDerivAt (fun t => (g t).re) a.re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h

lemma dsq {g : ℝ → ℂ} {x : ℝ} {a : ℂ} (h : HasDerivAt g a x) :
    HasDerivAt (fun t => ‖g t‖^2) (2*(a*conj (g x)).re) x := by
  have h' := dre (h.fun_mul h.star)
  change HasDerivAt (fun t => (g t * conj (g t)).re)
    (a * conj (g x) + g x * conj a).re x at h'
  simp only [Complex.mul_conj', ← Complex.ofReal_pow,Complex.ofReal_re] at h'
  convert h' using 1
  simp [Complex.mul_re]; ring

lemma dn {g : ℝ → ℂ} {x : ℝ} {v : ℂ} (h : HasDerivAt g (v*g x) x) (hn : g x ≠ 0) :
    HasDerivAt (fun t => ‖g t‖) (v.re * ‖g x‖) x := by
  have h' := (dsq h).sqrt (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  simp only [sqrt_sq (norm_nonneg _),mul_assoc,Complex.mul_conj',
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at h'
  convert h' using 1
  have : 0 < ‖g x‖ := norm_pos_iff.mpr hn
  field_simp

lemma dp (d : Bool) (x y : ℝ) :
    HasDerivAt (fun t => P d t y) (e d) x := by
  simpa [P] using ((((hasDerivAt_id' x).ofReal_comp).mul_const (e d)).add_const ((y:ℂ)*e (!d)))

lemma dpcomp {g : ℂ → ℂ} {d : Bool} {x y : ℝ} (hg : DifferentiableAt ℂ g (P d x y)) :
    HasDerivAt (fun t => g (P d t y)) (deriv g (P d x y)*e d) x :=
  hg.hasDerivAt.comp (h := fun t => P d t y) x (dp d x y)

lemma db {f : ℂ → ℂ} (hf : Differentiable ℂ f) {d : Bool} {x y : ℝ} (hz : f (P d x y) ≠ 0) :
    HasDerivAt (fun t => B d f (P d t y)) (K d f (P d x y)) x := by
  have h := dpcomp (d := d) (x := x) (y := y) (ag hf hz).differentiableAt
  have r := (dre ((h.sub (dp d x y).star).mul_const (e d))).const_mul π
  convert! r using 1
  unfold K
  change _ = π * ((deriv (G f) (P d x y)*e d-conj (e d))*e d).re
  cases d <;> simp [e,σ]; ring

lemma ds {f : ℂ → ℂ} (hf : Differentiable ℂ f) {d : Bool} {x y : ℝ} (hz : f (P d x y) ≠ 0) :
    HasDerivAt (fun t => S f (P d t y)) (B d f (P d x y) * S f (P d x y)) x := by
  have h := dpcomp (g := f) (d := d) (x := x) (y := y) (hf _)
  have he : deriv f (P d x y) * e d = ((π:ℂ) * G f (P d x y) * e d) * f (P d x y) := by
    unfold G
    have := np
    field_simp
  rw [he] at h
  have r := (dn (g := fun t => f (P d t y)) h hz).fun_mul
    (((dsq (dp d x y)).const_mul (-π)).div_const 2).exp
  convert! r using 1
  unfold B S
  rw [sub_mul,Complex.sub_re,mul_assoc (π:ℂ),Complex.mul_re (π:ℂ),Complex.ofReal_re,Complex.ofReal_im,mul_comm (conj _)]
  ring

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma maxfix {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ w, S f w ≤ 1)
    {z : ℂ} (hz : S f z = 1) : z ∈ fixed f := by
  have hn : f z ≠ 0 := by intro e; simp [S,e] at hz
  have be (d : Bool) : B d f z = 0 := by
    obtain ⟨x,y,e'⟩ : ∃ x y, z = P d x y := by
      cases d
      · exact ⟨z.re,z.im,by simp [P,e]⟩
      · exact ⟨z.im,z.re,by simp [P,e,Complex.ext_iff]⟩
    subst z
    have m : IsLocalMax (fun t => S f (P d t y)) x :=
      Eventually.of_forall fun t => (h _).trans_eq hz.symm
    simpa [hz] using m.hasDerivAt_eq_zero (ds hf hn)
  refine ⟨hn,Complex.ext ?_ ?_⟩
  · simpa [B,e,sub_eq_zero] using (mul_eq_zero.mp (be false)).resolve_left pi_ne_zero
  · have q := (mul_eq_zero.mp (be true)).resolve_left pi_ne_zero
    simp [e] at q ⊢; linarith

def L (b : ℝ) (f : ℂ → ℂ) (z : ℂ) := (S f z ^ b - 1)^2
def D (b : ℝ) (f : ℂ → ℂ) (z : ℂ) := max (1-L b f z) 0
def W (b : ℝ) (d : Bool) (f : ℂ → ℂ) (z : ℂ) :=
  √b * D b f z * max 0 (min 1 (-K d f z - 2))

lemma dn0 (b : ℝ) (f : ℂ → ℂ) (z : ℂ) : 0 ≤ D b f z := le_max_right _ _
lemma du (b : ℝ) (f : ℂ → ℂ) (z : ℂ) : D b f z ≤ 1 :=
  max_le (sub_le_self _ (sq_nonneg _)) zero_le_one
lemma d2 (b : ℝ) (f : ℂ → ℂ) (z : ℂ) : D b f z ≤ 2*S f z ^ b :=
  max_le (by unfold L; nlinarith [sq_nonneg (S f z ^ b)]) (by have := sn f z; positivity)
lemma lc {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ} (hf : Continuous f) : Continuous (L b f) := by
  unfold L; have := sc hf; fun_prop
lemma dc {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ} (hf : Continuous f) : Continuous (D b f) :=
  (continuous_const.sub (lc hb hf)).max continuous_const
lemma wn (b : ℝ) (d : Bool) (f : ℂ → ℂ) (z : ℂ) : 0 ≤ W b d f z :=
  mul_nonneg (mul_nonneg (sqrt_nonneg _) (dn0 _ _ _)) (le_max_left _ _)
lemma wu (b : ℝ) (d : Bool) (f : ℂ → ℂ) (z : ℂ) : W b d f z ≤ √b * D b f z :=
  mul_le_of_le_one_right (mul_nonneg (sqrt_nonneg _) (dn0 _ _ _))
    (max_le zero_le_one (min_le_left _ _))

lemma splitD (b : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    √b * D b f z ≤ W b true f z + W b false f z := by
  have k : K true f z + K false f z = -2*π := by simp [K,σ]; ring
  have e' (d) (h : K d f z ≤ -3) : W b d f z = √b * D b f z := by
    simp [W,min_eq_left (show 1 ≤ -K d f z - 2 by linarith)]
  rcases le_or_gt (K true f z) (-3) with h | h
  · rw [e' true h]; exact le_add_of_nonneg_right (wn ..)
  · rw [e' false (by linarith [pi_gt_three])]; exact le_add_of_nonneg_left (wn ..)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma wc {b : ℝ} (hb : 0 < b) (d : Bool) {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Continuous (W b d f) := by
  rw [continuous_iff_continuousAt]
  intro z
  have t := (continuous_const (y := √b)).mul (dc hb hf.continuous)
  by_cases hz : f z = 0
  · have h : √b * D b f z = 0 := by simp [D,L,S,hz,zero_rpow hb.ne']
    have h' : W b d f z = 0 := (wu ..).trans_eq h |>.antisymm (wn ..)
    unfold ContinuousAt; rw [h']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h ▸ (show Tendsto _ (𝓝 z) (𝓝 (√b*D b f z)) from t.continuousAt)) (wn b d f) (wu b d f)
  · have : ContinuousAt (deriv (G f)) z := (ag hf hz).deriv.continuousAt
    have q : ContinuousAt (fun w => √b * D b f w) z := t.continuousAt
    unfold W K; fun_prop

lemma pcont (d : Bool) : Continuous (fun p : ℝ × ℝ => P d p.1 p.2) := by
  unfold P; fun_prop

lemma atprod (u : ℝ) : 0 ≤ u * arctan u := by
  rcases le_total 0 u with h|h
  · exact mul_nonneg h (by simpa using arctan_strictMono.monotone h)
  · exact mul_nonneg_of_nonpos_of_nonpos h (by simpa using arctan_strictMono.monotone h)

/- One-dimensional estimate by a bounded primitive. The two terms of its
   derivative control the small and large logarithmic slopes respectively. -/
def J (t u k : ℝ) := (-k)/(1+u^2)/(1+t)+t*(u*arctan u)/(1+t)^2

lemma jc {t u k : ℝ} (ht : 0 ≤ t) (hk : k ≤ -1) :
    max (1-(t-1)^2) 0 ≤ 36 * J t u k := by
  have h₁ := div_nonneg (div_nonneg (show 0 ≤ -k by linarith)
    (show 0 ≤ 1+u^2 by positivity)) (show 0 ≤ 1+t by positivity)
  have h₂ := div_nonneg (mul_nonneg ht (atprod u)) (sq_nonneg (1+t))
  unfold J
  refine max_le ?_ (by positivity)
  by_cases h : t ≤ 2
  · rcases le_or_gt (u^2) 1 with h'|h'
    · have h₃ : 1/6 ≤ (-k)/(1+u^2)/(1+t) := by
        rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith [sq_nonneg (t-1)]
    · have h₃ : 1/2 ≤ u * arctan u := by
        rcases le_total 0 u with e|e
        · have f : 1 ≤ u := by nlinarith
          have g := arctan_strictMono.monotone f
          rw [arctan_one] at g
          nlinarith [pi_gt_three]
        · have f : u ≤ -1 := by nlinarith
          have g := arctan_strictMono.monotone f
          rw [arctan_neg,arctan_one] at g
          nlinarith [pi_gt_three]
      have h₄ : 2*t ≤ 36*(t*(u*arctan u)/(1+t)^2) := by
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        have r : (1+t)^2 ≤ 9 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left r ht]
      nlinarith [sq_nonneg t]
  · nlinarith

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

def A (b : ℝ) (d : Bool) (f : ℂ → ℂ) (z : ℂ) :=
  36 * (-arctan (√b * B d f z)/(1+S f z ^ b))

lemma au (b : ℝ) (d : Bool) (f : ℂ → ℂ) (z : ℂ) : |A b d f z| ≤ 72 := by
  have hn := sn f z
  unfold A
  rw [abs_mul,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 36),
    abs_of_pos (by positivity : 0 < 1+S f z ^ b)]
  have : |arctan (√b * B d f z)| ≤ 2 := abs_le.mpr
    ⟨by linarith [neg_pi_div_two_lt_arctan (√b * B d f z),pi_lt_four],
     by linarith [arctan_lt_pi_div_two (√b * B d f z),pi_lt_four]⟩
  linarith [div_le_self (abs_nonneg (arctan (√b * B d f z)))
    (show 1 ≤ 1+S f z ^ b from le_add_of_nonneg_right (by positivity))]

lemma ja {b : ℝ} (hb : 0 < b) (k v t : ℝ) (ht : 0 ≤ t) :
    (-(1/(1+(√b*v)^2)*(√b*k))*(1+t)-(-arctan (√b*v))*(b*v*t))/(1+t)^2 =
    √b * J t (√b*v) k := by
  unfold J
  have p : 0 < 1+(√b*v)^2 := by positivity
  field_simp
  have hr := sq_sqrt hb.le
  generalize √b = w at hr ⊢
  rw [← hr]
  ring

lemma da {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {d : Bool} {x y : ℝ} (hz : f (P d x y) ≠ 0) :
    HasDerivAt (fun t => A b d f (P d t y))
      (36 * (√b * J (S f (P d x y) ^ b) (√b * B d f (P d x y)) (K d f (P d x y)))) x := by
  have h := (sp hz).ne'
  have q := (ds hf hz).rpow_const (p := b) (Or.inl h)
  rw [rpow_sub_one h,show B d f (P d x y)*S f (P d x y)*b*(S f (P d x y)^b/S f (P d x y))
    = b * B d f (P d x y) * (S f (P d x y)^b) by field_simp] at q
  have t := rpow_nonneg (sn f (P d x y)) b
  have h' := ((((db hf hz).const_mul √b).arctan.neg).fun_div (q.const_add 1)
    (show 1+S f (P d x y)^b ≠ 0 by positivity)).const_mul 36
  simp only [Pi.neg_apply] at h'
  rw [ja hb _ _ _ t] at h'
  exact h'

def good (d : Bool) (f : ℂ → ℂ) (z : ℂ) := f z ≠ 0 ∧ K d f z ≤ -1

lemma wcont {b : ℝ} (hb : 0 < b) (d : Bool) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (y : ℝ) :
    Continuous (fun t => W b d f (P d t y)) :=
  (wc hb d hf).comp (by unfold P; fun_prop : Continuous (fun t => P d t y))

lemma line {b : ℝ} (hb : 0 < b) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (d : Bool) {l r y : ℝ} (hg : ∀ x ∈ Icc l r, good d f (P d x y)) :
    (∫ x in Icc l r, W b d f (P d x y)) ≤ 144 := by
  rcases le_or_gt l r with hl|hl
  · let g := fun t => A b d f (P d t y)
    have he (x) (hx : x ∈ Icc l r) := da hb hf (d := d) (x := x) (y := y) (hg x hx).1
    have hc : ContinuousOn g (Icc l r) := fun x hx => (he x hx).continuousAt.continuousWithinAt
    have ht : g r - g l ≤ 144 := by
      have h₁ : g r ≤ 72 := (abs_le.mp (au ..)).2
      have h₂ : -72 ≤ g l := (abs_le.mp (au ..)).1
      linarith
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
    refine le_trans (intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hl hc
      (fun x hx => (he x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
      ((wcont hb d hf y).integrableOn_Icc) ?_) ht
    intro x hx
    apply (wu ..).trans
    rw [mul_left_comm (36:ℝ)]
    exact mul_le_mul_of_nonneg_left (jc (rpow_nonneg (sn ..) _) (hg x (Ioo_subset_Icc_self hx)).2)
      (sqrt_nonneg _)
  · simp [Icc_eq_empty_of_lt hl]

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma liftT {ι : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → ℂ} {z : ℂ}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hu : TendstoLocallyUniformly F f atTop)
    (hf : Continuous f) (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 z)) :
    Tendsto (fun i => F (n i) (p i)) l (𝓝 (f z)) := by
  suffices h : TendstoLocallyUniformly (fun i => F (n i)) f l from
    h.tendsto_comp hf.continuousAt hp
  intro s hs x
  obtain ⟨t,ht,e⟩ := hu s hs x
  exact ⟨t,ht,hn.eventually e⟩

lemma duT {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (hu : TendstoLocallyUniformly F f atTop)
    (hF : ∀ n, Differentiable ℂ (F n)) :
    TendstoLocallyUniformly (deriv ∘ F) (deriv f) atTop :=
  tendstoLocallyUniformlyOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hu).deriv
    (.of_forall fun n => (hF n).differentiableOn) isOpen_univ)

lemma dg {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z : ℂ} (hz : f z ≠ 0) :
    deriv (G f) z = (deriv (deriv f) z * (f z * π) - deriv f z * (deriv f z * π)) /
      (f z * π)^2 := by
  unfold G
  rw [deriv_fun_div (hf.deriv z) ((hf z).mul_const _) (mul_ne_zero hz np),deriv_mul_const (hf z)]

structure Seq where
  F : ℕ → ℂ → ℂ
  b : ℕ → ℝ
  f : ℂ → ℂ
  hf : Differentiable ℂ f
  hF : ∀ n, Differentiable ℂ (F n)
  t : TendstoLocallyUniformly F f atTop
  cap : ∀ z, S f z ≤ 1
  pos : ∀ n, 0 < b n
  top : Tendsto b atTop atTop

variable (s : Seq) {ι : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → ℂ} {z : ℂ}

lemma kt (d : Bool) (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 z)) (hz : s.f z ≠ 0) :
    Tendsto (fun i => K d (s.F (n i)) (p i)) l (𝓝 (K d s.f z)) := by
  have h := liftT s.t s.hf.continuous hn hp
  have h' := liftT (duT s.t s.hF) s.hf.deriv.continuous hn hp
  have h'' := liftT (duT (duT s.t s.hF) (fun m => (s.hF m).deriv))
    s.hf.deriv.deriv.continuous hn hp
  have he := ((h''.mul (h.mul_const (π:ℂ))).sub (h'.mul (h'.mul_const (π:ℂ)))).div
    ((h.mul_const (π:ℂ)).pow 2) (pow_ne_zero _ (mul_ne_zero hz np))
  unfold K
  rw [dg s.hf hz]
  refine (tendsto_const_nhds.mul
    ((Complex.continuous_re.continuousAt.tendsto.comp (he.mul_const (σ d))).sub_const 1)).congr' ?_
  filter_upwards [h.eventually_ne hz] with i hi
  rw [dg (s.hF _) hi]
  rfl

lemma ws (d : Bool) (hn : Tendsto n l atTop) (hp : Tendsto p l (𝓝 z))
    (hz : z ∉ fixed s.f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, W (s.b (n i)) d (s.F (n i)) (p i) ≤ ε := by
  obtain ⟨r,hr,h1⟩ := exists_between (lt_of_le_of_ne (s.cap z)
    (fun he => hz (maxfix s.hf s.cap he)))
  have h : Tendsto (fun i => S (s.F (n i)) (p i)) l (𝓝 (S s.f z)) :=
    (liftT s.t s.hf.continuous hn hp).norm.mul
      (((tendsto_const_nhds.mul (hp.norm.pow 2)).div_const 2).rexp)
  have hr' := (sn s.f z).trans_lt hr
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (-log r)
    (neg_pos.mpr (log_neg hr' h1))).comp (s.top.comp hn)
  filter_upwards [h.eventually (gt_mem_nhds hr),he.eventually (gt_mem_nhds (half_pos hε))]
    with i hi e
  apply (wu ..).trans
  refine (mul_le_mul_of_nonneg_left ((d2 ..).trans
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (sn ..) (le_of_lt hi) (s.pos _).le)
      (by norm_num : (0:ℝ) ≤ 2))) (sqrt_nonneg _)).trans ?_
  change s.b (n i) ^ ((1:ℝ)/2) * exp (- -log r * s.b (n i)) < ε / 2 at e
  rw [sqrt_eq_rpow,rpow_def_of_pos hr']
  rw [neg_neg] at e
  linarith

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma tube {α β : Type} [TopologicalSpace β] {l : Filter α} {K : Set β}
    {P : α → β → Prop} (hK : IsCompact K)
    (h : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ a in l, ∀ y ∈ K, P a y := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall
    (s := {p | P p.1 p.2}) h)
  filter_upwards [hu] with a ha y hy using he (mk_mem_prod ha (subset_of_mem_nhdsSet hv hy))

def row (s : Seq) (d : Bool) (p : ℕ × ℝ) (x : ℝ) :=
  W (s.b p.1) d (s.F p.1) (P d x p.2)

def slice (s : Seq) (d : Bool) (R : ℝ) (n : ℕ) (y : ℝ) :=
  ∫ x in Icc (-R) R, row s d (n,y) x

lemma pt (d : Bool) (x y : ℝ) :
    Tendsto (fun p : (ℕ × ℝ) × ℝ => P d p.2 p.1.2)
      (((atTop : Filter ℕ) ×ˢ 𝓝 y) ×ˢ 𝓝 x) (𝓝 (P d x y)) :=
  by
    let l := (((atTop : Filter ℕ) ×ˢ 𝓝 y) ×ˢ 𝓝 x)
    have h₁ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.2) l (𝓝 x) := tendsto_snd
    have h₂ : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.2) l (𝓝 y) :=
      (tendsto_fst (f := (atTop : Filter ℕ) ×ˢ 𝓝 y) (g := 𝓝 x)).snd
    unfold P
    exact (h₁.ofReal.mul_const (e d)).add (h₂.ofReal.mul_const (e (!d)))


lemma short (s : Seq) (d : Bool) (x y : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y,
      (∫ u in closedBall x r, row s d p u) ≤ 144 := by
  let l := (((atTop : Filter ℕ) ×ˢ 𝓝 y) ×ˢ 𝓝 x)
  let n (p : (ℕ × ℝ) × ℝ) := p.1.1
  let z (p : (ℕ × ℝ) × ℝ) := P d p.2 p.1.2
  have hn : Tendsto n l atTop := tendsto_fst.comp tendsto_fst
  have ht : (∀ᶠ p in l, good d (s.F (n p)) (z p)) ∨
      (∀ᶠ p in l, row s d p.1 p.2 ≤ 1) := by
    by_cases h : P d x y ∈ fixed s.f
    · have k := kt s d hn (pt d x y) h.1
      rcases lt_or_ge (K d s.f (P d x y)) (-1) with h'|h'
      · left
        filter_upwards [k.eventually (gt_mem_nhds h'),(liftT s.t s.hf.continuous hn
          (pt d x y)).eventually_ne h.1] with p e e' using ⟨e',le_of_lt e⟩
      · right
        filter_upwards [k.eventually (lt_mem_nhds (show -2 < K d s.f (P d x y) by linarith))]
          with p e
        change -2 < K d (s.F (n p)) (z p) at e
        change W (s.b (n p)) d (s.F (n p)) (z p) ≤ 1
        simp [W,max_eq_left ((min_le_right _ _).trans
          (show -K d (s.F (n p)) (z p) - 2 ≤ 0 by linarith))]
    · exact Or.inr (ws s d hn (pt d x y) h zero_lt_one)
  rcases ht with h|h
  · obtain ⟨u,hu,v,hv,e⟩ := eventually_prod_iff.mp h
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
    refine ⟨r,hr,?_⟩
    filter_upwards [hu] with p hp
    rw [Real.closedBall_eq_Icc] at hs ⊢
    exact line (s.pos p.1) (s.hF p.1) d (y := p.2) (fun a ha =>
      e hp (hs ha))
  · obtain ⟨u,hu,v,hv,e⟩ := eventually_prod_iff.mp h
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
    refine ⟨min r 1,lt_min hr zero_lt_one,?_⟩
    filter_upwards [hu] with p hp
    have h' : ∀ a ∈ closedBall x (min r 1), row s d p a ≤ 1 :=
      fun a ha => e hp (hs (closedBall_subset_closedBall (min_le_left r 1) ha))
    rw [Real.closedBall_eq_Icc] at h' ⊢
    refine (setIntegral_mono_on (wcont (s.pos p.1) d (s.hF p.1) p.2).integrableOn_Icc
      continuous_const.integrableOn_Icc measurableSet_Icc h').trans ?_
    rw [setIntegral_const,Real.volume_real_Icc,smul_eq_mul]
    rw [mul_one]
    exact max_le (by linarith [min_le_right r (1:ℝ)]) (by norm_num)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma cover {R : ℝ} (hR : 0 < R) (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ x, 0 ≤ g x)
    (T : Finset ℝ) (r : ℝ → ℝ)
    (hi : ∀ t ∈ T, (∫ x in closedBall t (r t), g x) ≤ 144)
    (ho : ∀ x ∈ Icc (-R) R \ ⋃ t ∈ T, ball t (r t), g x ≤ 1/(2*R)) :
    (∫ x in Icc (-R) R, g x) ≤ 1 + T.card*144 := by
  classical
  let u (t : ℝ) := (closedBall t (r t)).indicator g
  let m := volume.restrict (Icc (-R) R)
  have i (t) (_ : t ∈ T) : Integrable (u t) m :=
    hg.integrableOn_Icc.indicator measurableSet_closedBall
  refine (setIntegral_mono_on (hg.integrableOn_Icc)
    (show Integrable (fun x => 1/(2*R) + ∑ t ∈ T, u t x) m from
      (integrable_const _).add (integrable_finsetSum T i))
    measurableSet_Icc ?_).trans ?_
  · intro x hx
    have hu (t) (_ : t ∈ T) : 0 ≤ u t x := indicator_nonneg (fun y _ => h y) _
    by_cases e : x ∈ ⋃ t ∈ T, ball t (r t)
    · obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp e
      refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (Finset.single_le_sum hu ht))
      exact le_of_eq (indicator_of_mem (ball_subset_closedBall he) g).symm
    · exact le_add_of_le_of_nonneg (ho x ⟨hx,e⟩) (Finset.sum_nonneg hu)
  rw [integral_add (integrable_const _) (integrable_finsetSum T i), integral_finsetSum T i,
    setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (by linarith)]
  refine add_le_add (le_of_eq (by field_simp; ring)) ?_
  calc
    _ ≤ ∑ _t ∈ T, (144:ℝ) := by
      refine Finset.sum_le_sum fun t ht => ?_
      unfold u
      rw [setIntegral_indicator measurableSet_closedBall]
      exact le_trans (setIntegral_mono_set (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
        (.of_forall h) (.of_forall fun _ H => H.2)) (hi t ht)
    _ = _ := by simp

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

variable (s : Seq) (d : Bool) {R : ℝ}

lemma packed (hR : 0 < R) (y : ℝ) :
    ∃ r : ℝ → ℝ, (∀ x, 0 < r x) ∧ ∀ T : Finset ℝ,
      (∀ x ∈ Icc (-R) R, P d x y ∈ fixed s.f → x ∈ ⋃ t ∈ T, ball t (r t)) →
      ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, slice s d R p.1 p.2 ≤ 1+T.card*144 := by
  choose r hr he using fun x => short s d x y
  refine ⟨r,hr,fun T ht => ?_⟩
  have hv := (eventually_all_finset T).mpr (fun x _ => he x)
  have ho : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y,
      ∀ x ∈ Icc (-R) R \ ⋃ t ∈ T, ball t (r t), row s d p x ≤ 1/(2*R) := by
    apply tube (isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball))
    intro x hx
    have hn : Tendsto (fun p : (ℕ × ℝ) × ℝ => p.1.1)
        (((atTop : Filter ℕ) ×ˢ 𝓝 y) ×ˢ 𝓝 x) atTop := tendsto_fst.comp tendsto_fst
    exact ws s d hn (pt d x y) (fun h => hx.2 (ht x hx.1 h)) (by positivity)
  filter_upwards [hv,ho] with p hp he'
  exact cover hR (row s d p) (wcont (s.pos p.1) d (s.hF p.1) p.2)
    (fun x => wn ..) T r hp he'

lemma ae_bound (hR : 0 < R) :
    ∀ᵐ y : ℝ, ∀ᶠ n in atTop, slice s d R n y ≤ 289 := by
  classical
  filter_upwards [two s.hf d] with y h
  obtain ⟨a,b,h⟩ := h
  obtain ⟨r,hr,e⟩ := packed s d hR y
  specialize e {a,b} (by
    intro x hx hf
    refine mem_iUnion₂.mpr ⟨x,?_,mem_ball_self (hr x)⟩
    simpa using h x hf)
  have card : ({a,b} : Finset ℝ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp e
  filter_upwards [hu] with n hn
  exact (he hn (mem_of_mem_nhds hv)).trans (by
    have : ((({a,b} : Finset ℝ).card):ℝ) ≤ 2 := by exact_mod_cast card
    linarith)

lemma unif (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ y ∈ Icc (-R) R, slice s d R n y ≤ C := by
  classical
  have aux (y : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ U ∈ 𝓝 y,
      ∀ᶠ n in atTop, ∀ t ∈ U, slice s d R n t ≤ C := by
    obtain ⟨r,hr,e⟩ := packed s d hR y
    obtain ⟨T,_,ht⟩ := (isCompact_Icc (a := -R) (b := R)).elim_nhds_subcover
      (fun x => ball x (r x)) (fun x _ => ball_mem_nhds x (hr x))
    obtain ⟨u,hu,v,hv,he⟩ := eventually_prod_iff.mp (e T (fun x hx _ => ht hx))
    refine ⟨1 + T.card*144,by positivity,{t| v t},hv,?_⟩
    filter_upwards [hu] with n hn t ht' using he hn ht'
  choose C hc U hu h using aux
  obtain ⟨T,_,ht⟩ := (isCompact_Icc (a := -R) (b := R)).elim_nhds_subcover U (fun y _ => hu y)
  refine ⟨∑ t ∈ T, C t, Finset.sum_nonneg fun t _ => hc t,?_⟩
  filter_upwards [(eventually_all_finset T).mpr (fun t _ => h t)] with n hn y hy
  obtain ⟨t,ht',hy'⟩ := mem_iUnion₂.mp (ht hy)
  exact (hn t ht' y hy').trans (Finset.single_le_sum (fun i _ => hc i) ht')

end
end Planar

namespace Planar
open Real Set MeasureTheory

/- Converting between real and complex area. -/
noncomputable def Z (z : ℝ × ℝ) : ℂ := z.1+Complex.I*(z.2:ℂ)
def disk (r : ℝ) := {z : ℝ × ℝ | z.1^2 + z.2^2 < r^2}
def box (r : ℝ) := Icc (-r) r ×ˢ Icc (-r) r
def rectR (r : ℝ) := Ioc (-r) r ×ˢ Ioc (-r) r

lemma cont_Z : Continuous Z := by unfold Z; fun_prop

lemma sq_Z (z : ℝ × ℝ) : ‖Z z‖^2 = z.1^2 + z.2^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [Z,pow_two]

lemma disk_ball {r : ℝ} (hr : 0 < r) :
    disk r = Complex.measurableEquivRealProd.symm ⁻¹' Metric.ball 0 r := by
  ext z
  have he : Complex.measurableEquivRealProd.symm z = Z z := by apply Complex.ext <;> simp [Z]
  change z.1^2+z.2^2 < r^2 ↔ dist (Complex.measurableEquivRealProd.symm z) 0 < r
  rw [he,dist_zero_right,← sq_Z]
  exact sq_lt_sq₀ (norm_nonneg _) hr.le

lemma disk_meas {r : ℝ} (hr : 0 < r) : MeasurableSet (disk r) := by
  rw [disk_ball hr]
  exact (Complex.measurableEquivRealProd.symm.measurable measurableSet_ball)

lemma disk_sub {r : ℝ} (hr : 0 < r) : disk r ⊆ rectR r := by
  intro z hz
  change z.1^2+z.2^2 < r^2 at hz
  have hx : |z.1| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]
    linarith [sq_nonneg z.2]
  have hy : |z.2| < r := by
    apply (sq_lt_sq₀ (abs_nonneg _) hr.le).mp
    rw [sq_abs]
    linarith [sq_nonneg z.1]
  exact ⟨⟨(abs_lt.mp hx).1,(abs_lt.mp hx).2.le⟩,⟨(abs_lt.mp hy).1,(abs_lt.mp hy).2.le⟩⟩

lemma box_sub (r : ℝ) : rectR r ⊆ box r :=
  prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
lemma box_cpt (r : ℝ) : IsCompact (box r) := isCompact_Icc.prod isCompact_Icc

lemma disk_int {r : ℝ} (hr : 0 < r) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (-r)..r, ∫ y in (-r)..r,
      if x^2+y^2 < r^2 then f (x,y) else 0) = ∫ z in disk r, f z := by
  have h := disk_meas hr
  have hs : Integrable ((disk r).indicator f)
      ((volume.restrict (Ioc (-r) r)).prod (volume.restrict (Ioc (-r) r))) := by
    rw [Measure.prod_restrict]
    exact ((hf.continuousOn.integrableOn_compact (box_cpt r)).mono_set (box_sub r)).indicator h
  rw [← integral_indicator h,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := rectR r) (fun z hz => indicator_of_notMem (mt (@disk_sub r hr z) hz) _)]
  change _ = ∫ z, (disk r).indicator f z ∂(volume.prod volume).restrict (rectR r)
  unfold rectR
  rw [← Measure.prod_restrict,integral_prod _ hs]
  simp only [intervalIntegral.integral_of_le (by linarith : -r ≤ r)]
  rfl

end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma disc_int {r : ℝ} (hr : 0 < r) (g : ℂ → ℝ) :
    (∫ z in disk r, g (Z z)) = ∫ z in ball (0:ℂ) r, g z := by
  have he : Z = ⇑Complex.measurableEquivRealProd.symm := by
    funext z; apply Complex.ext <;> simp [Z]
  rw [he,disk_ball hr]
  exact (Complex.volume_preserving_equiv_real_prod.symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) _ _

lemma rectangle {g : ℂ → ℝ} (hg : Continuous g) (d : Bool) (R : ℝ) :
    IntegrableOn (fun y => ∫ x in Icc (-R) R, g (P d x y)) (Icc (-R) R) ∧
    (∫ z in box R, g (Z z)) =
      ∫ y in Icc (-R) R, ∫ x in Icc (-R) R, g (P d x y) := by
  let μ := volume.restrict (Icc (-R) R)
  have h : Integrable (fun z => g (Z z)) (μ.prod μ) := by
    unfold μ; rw [Measure.prod_restrict]
    exact (hg.comp cont_Z).continuousOn.integrableOn_compact (box_cpt R)
  change _ ∧ (∫ z, g (Z z) ∂(volume.prod volume).restrict (Icc (-R) R ×ˢ Icc (-R) R)) = _
  rw [← Measure.prod_restrict]
  cases d
  · have e (x y) : P false x y = Z (x,y) := by simp [P,e,Z,mul_comm]
    simp_rw [e]
    exact ⟨h.integral_prod_right,integral_prod_symm _ h⟩
  · have e (x y) : P true x y = Z (y,x) := by simp [P,e,Z,mul_comm,add_comm]
    simp_rw [e]
    exact ⟨h.integral_prod_left,integral_prod _ h⟩

lemma rect_lim (s : Seq) (d : Bool) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, (∫ z in box R, W (s.b n) d (s.F n) (Z z)) ≤ 579*R := by
  obtain ⟨C,hC,h⟩ := unif s d hR
  let μ := volume.restrict (Icc (-R) R)
  have iq (n : ℕ) : Integrable (slice s d R n) μ :=
    (rectangle (wc (s.pos n) d (s.hF n)) d R).1
  let H (n : ℕ) (y : ℝ) := max (slice s d R n y - 289) 0
  have ih (n) : Integrable (H n) μ :=
    ((iq n).sub (integrable_const _)).sup (integrable_const _)
  have ht : Tendsto (fun n => ∫ y, H n y ∂μ) atTop (𝓝 0) := by
    rw [show (0:ℝ) = ∫ _x, (0:ℝ) ∂μ by simp]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (.of_forall fun n => (ih n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [h] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      unfold H
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (by norm_num)).trans (hn y hy)) hC
    · filter_upwards [ae_restrict_of_ae (ae_bound s d hR)] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with n hn using (max_eq_right (sub_nonpos.mpr hn)).symm
  filter_upwards [ht.eventually (gt_mem_nhds hR)] with n hn
  rw [(rectangle (wc (s.pos n) d (s.hF n)) d R).2]
  have ha := integral_mono (iq n) ((ih n).add (integrable_const (289:ℝ))) (fun y =>
    show slice s d R n y ≤ H n y + 289 from sub_le_iff_le_add.mp (le_max_left _ _))
  simp only [Pi.add_apply] at ha
  rw [integral_add (ih n) (integrable_const _),integral_const,smul_eq_mul] at ha
  have e : μ.real univ = 2*R := by
    change (volume.restrict (Icc (-R) R) univ).toReal = _
    rw [Measure.restrict_apply_univ,← Measure.real_def,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  change (∫ y, H n y ∂μ) < R at hn
  rw [e] at ha
  exact ha.trans (by linarith)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma int_lim (s : Seq) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ n in atTop, √(s.b n) * (∫ z in ball (0:ℂ) R, D (s.b n) (s.F n) z) ≤ 1158*R := by
  filter_upwards [rect_lim s true hR, rect_lim s false hR] with n h₁ h₂
  have i (d) : IntegrableOn (fun z => W (s.b n) d (s.F n) (Z z)) (box R) :=
    ((wc (s.pos n) d (s.hF n)).comp cont_Z).continuousOn.integrableOn_compact (box_cpt R)
  rw [← disc_int hR,← integral_const_mul]
  have hi := ((continuous_const (y := √(s.b n))).mul
    ((dc (s.pos n) (s.hF n).continuous).comp cont_Z)).continuousOn.integrableOn_compact
    (μ := volume) (box_cpt R)
  refine (setIntegral_mono_set hi (.of_forall fun _ =>
    mul_nonneg (sqrt_nonneg _) (dn0 ..)) (.of_forall ((disk_sub hR).trans (box_sub R)))).trans ?_
  have h := setIntegral_mono_on hi ((i true).add (i false))
    (box_cpt R).measurableSet (fun z _ => splitD _ _ (Z z))
  simp only [Pi.add_apply] at h
  rw [integral_add (i true) (i false)] at h
  exact h.trans (by linarith)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

/- Normality from local bounds, Cauchy estimates and Arzelà-Ascoli. -/
lemma normal {F : ℕ → ℂ → ℂ} (hF : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ z : ℂ, ∃ C : ℝ, 0 < C ∧ ∀ n w, w ∈ closedBall z 2 → ‖F n w‖ ≤ C) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoLocallyUniformly (F ∘ k) f atTop := by
  let w (n : ℕ) : C(ℂ,ℂ) := ⟨_,(hF n).continuous⟩
  let S := range w
  let G : C(ℂ,ℂ) → ℂ → ℂ := fun g => g
  have he : Equicontinuous (G ∘ (Subtype.val : S → _)) := by
    intro z
    obtain ⟨C,hC,h⟩ := hb z
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε/C),by positivity,?_⟩
    rintro x hx ⟨_,n,rfl⟩
    have bound (u : ℂ) (hu : u ∈ ball z 1) : ‖deriv (F n) u‖ ≤ C := by
      suffices t : ‖deriv (F n) u‖ ≤ C/1 by simpa using t
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
        (hF n).diffContOnCl (fun v hv => h _ _ ?_)
      rw [mem_closedBall]
      linarith [dist_triangle v u z, mem_sphere.mp hv,mem_ball.mp hu]
    change dist (F n z) (F n x) < ε
    rw [dist_comm,dist_eq_norm]
    apply ((convex_ball z 1).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hF n u) bound (mem_ball_self zero_lt_one) (lt_min_iff.mp hx).1).trans_lt
    rw [mul_comm,← dist_eq_norm]
    exact (lt_div_iff₀ hC).mp (lt_min_iff.mp hx).2
  let _ : T2Space (UniformOnFun ℂ ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_of_forall fun z => mem_sUnion.mpr
      ⟨{z},isCompact_singleton,mem_singleton z⟩)
  have hc : IsCompact (closure S) := by
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := G)
      (𝔖 := {K | IsCompact K}) (fun _ h => h)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => he.equicontinuousOn K)
    intro K hK x hx
    obtain ⟨C,_,hC⟩ := hb x
    refine ⟨closedBall (0:ℂ) C,isCompact_closedBall _ _,?_⟩
    rintro _ ⟨n,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact hC n _ (mem_closedBall_self (by norm_num))
  obtain ⟨f,_,k,hk,ht⟩ := hc.tendsto_subseq (x := w)
    (fun n => subset_closure (mem_range_self n))
  have hu : TendstoLocallyUniformly (F ∘ k) f atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht
  refine ⟨f,?_,k,hk,hu⟩
  exact differentiableOn_univ.mp ((tendstoLocallyUniformlyOn_univ.mpr hu).differentiableOn
    (.of_forall fun n => (hF (k n)).differentiableOn) isOpen_univ)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma pol (r : ℝ) {g : ℂ → ℂ} (h : Continuous g) :
    (∫ z in ball (0:ℂ) r, g z) =
    ∫ t in Ioo 0 r, t • ∫ θ in Ioo (-π) π, g (circleMap 0 t θ) := by
  let E := Ioo 0 r ×ˢ Ioo (-π) π
  let F : ℝ × ℝ → ℂ := fun z => z.1 • g (circleMap 0 z.1 z.2)
  have hc : Continuous F := by unfold F circleMap; fun_prop
  have hi : Integrable F ((volume.restrict (Ioo 0 r)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [← integral_indicator measurableSet_ball,← Complex.integral_comp_polarCoord_symm]
  have he : E ⊆ polarCoord.target := by
    intro z hz
    exact ⟨hz.1.1,hz.2⟩
  trans ∫ z in polarCoord.target, E.indicator F z
  · refine setIntegral_congr_fun polarCoord.open_target.measurableSet ?_
    intro z hz
    have he' : Complex.polarCoord.symm z ∈ ball (0:ℂ) r ↔ z ∈ E := by
      rw [mem_ball,dist_zero_right,Complex.norm_polarCoord_symm,abs_of_pos hz.1]
      exact ⟨fun a => ⟨⟨hz.1,a⟩,hz.2⟩,fun a => a.1.2⟩
    change z.1 • (ball (0:ℂ) r).indicator g (Complex.polarCoord.symm z) = E.indicator F z
    by_cases e : z ∈ E
    · rw [indicator_of_mem (he'.mpr e),indicator_of_mem e]
      simp only [F,
        Complex.polarCoord_symm_apply,circleMap_zero,Complex.exp_ofReal_mul_I]
    · rw [indicator_of_notMem (mt he'.mp e),indicator_of_notMem e,smul_zero]
  · rw [setIntegral_indicator (show MeasurableSet E from measurableSet_Ioo.prod measurableSet_Ioo),
      inter_eq_self_of_subset_right he]
    change (∫ z, F z ∂(volume.prod volume).restrict (Ioo 0 r ×ˢ Ioo (-π) π)) = _
    rw [← Measure.prod_restrict,integral_prod _ hi]
    simp only [F,integral_smul]

lemma disk_mean {g : ℂ → ℂ} (h : Differentiable ℂ g) (r : ℝ) :
    (∫ z in ball (0:ℂ) r, g z) = volume.real (ball (0:ℂ) r) • g 0 := by
  have he (t : ℝ) : circleAverage g 0 t = g 0 := h.diffContOnCl.circleAverage
  have eq (t : ℝ) (f : ℂ → ℂ) :
      (∫ θ in Ioo (-π) π, f (circleMap 0 t θ)) = (2*π) • circleAverage f 0 t := by
    rw [circleAverage_eq_integral_add (-π), smul_inv_smul₀ (by positivity : 2*π ≠ 0)]
    rw [intervalIntegral.integral_comp_add_right (fun u => f (circleMap 0 t u)),
      zero_add,show 2*π + -π = π by ring,intervalIntegral.integral_of_le
        (by linarith [pi_pos])]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [← setIntegral_const,pol r h.continuous,pol r continuous_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  change t • (∫ θ in Ioo (-π) π, g (circleMap 0 t θ)) = t • (∫ _θ in Ioo (-π) π, g 0)
  rw [eq t g,he,eq t (fun _ => g 0),circleAverage_const]

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

def τ (a : ℂ) (f : ℂ → ℂ) (z : ℂ) := f (z+a) *
  Complex.exp (-(π:ℂ) * (z * conj a + (‖a‖:ℂ)^2/2))

lemma dt {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) : Differentiable ℂ (τ a f) := by
  unfold τ; fun_prop

lemma st (f : ℂ → ℂ) (a z : ℂ) : S (τ a f) z = S f (z+a) := by
  unfold S τ
  rw [norm_mul,Complex.norm_exp,mul_assoc,← exp_add]
  congr 2
  rw [Complex.sq_norm (z+a), Complex.normSq_add,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_pow,← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_div]
  simp [Complex.mul_re, -Complex.ofReal_pow, -Complex.ofReal_div]
  ring

lemma shift (g : ℂ → ℝ) (r : ℝ) (a : ℂ) :
    (∫ z in ball (0:ℂ) r, g (z+a)) = ∫ z in ball a r, g z := by
  have e : ball (0:ℂ) r = (fun z => z+a) ⁻¹' ball a r := by
    ext z; simp [mem_ball,dist_eq_norm]
  rw [e]
  exact (measurePreserving_add_right volume a).setIntegral_preimage_emb
    (MeasurableEquiv.addRight a).measurableEmbedding _ _

lemma area {r : ℝ} (hr : 0 ≤ r) (a : ℂ) : volume.real (ball a r) = π*r^2 := by
  rw [Measure.real,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,mul_comm]
  rfl

lemma it {g : ℂ → ℝ} (hc : Continuous g) (a : ℂ) (r : ℝ) : IntegrableOn g (ball a r) :=
  (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

lemma leball {g : ℂ → ℝ} (hc : Continuous g) (hn : ∀ z, 0 ≤ g z) {a b : ℂ} {r t : ℝ}
    (h : dist a b + r ≤ t) :
    (∫ z in ball a r, g z) ≤ ∫ z in ball b t, g z := by
  refine setIntegral_mono_set (it hc _ _) (.of_forall hn)
    (.of_forall fun z hz => ?_)
  exact mem_ball.mpr (by linarith [dist_triangle z a b,mem_ball.mp hz])

lemma submean {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    (π*r^2)*S f a ≤ exp (π*r^2/2) * (∫ z in ball a r, S f z) := by
  have m := norm_integral_le_integral_norm
    (μ := volume.restrict (ball (0:ℂ) r)) (τ a f)
  rw [disk_mean (dt hf a),area hr.le,norm_smul_of_nonneg (by positivity)] at m
  have q : S f a = ‖τ a f 0‖ := by simpa [S] using (st f a 0).symm
  rw [q,← shift,← integral_const_mul]
  refine m.trans (setIntegral_mono_on (it (dt hf a).continuous.norm _ _)
    (it (continuous_const.mul ((sc hf.continuous).comp (continuous_id'.add_const a))) _ _)
    measurableSet_ball ?_)
  intro z hz
  change ‖τ a f z‖ ≤ exp (π*r^2/2) * S f (z+a)
  rw [← st f a z,S]
  rw [mul_left_comm,← exp_add]
  refine le_mul_of_one_le_right (norm_nonneg _) (one_le_exp ?_)
  rw [mem_ball,dist_zero_right] at hz
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le 2) pi_pos.le]

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma scalar {a b t : ℝ} (ha : 1 < a) (hb : 1 ≤ b) (_ht : 0 ≤ t) :
    t ≤ a + 2*a*exp (-log a*b) * (1+(t^b-1)^2) := by
  have ha' : 0 < a := by linarith
  rcases le_or_gt t a with h|h
  · exact le_add_of_le_of_nonneg h (by positivity)
  apply le_add_of_nonneg_of_le ha'.le
  rw [neg_mul,exp_neg,← rpow_def_of_pos ha',mul_assoc,inv_mul_eq_div,
    ← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ht' : 0 < t := ha'.trans h
  have q : t*a^b ≤ a*t^b := by
    have e := rpow_le_rpow ha'.le h.le (sub_nonneg.mpr hb)
    rw [rpow_sub_one ha'.ne',rpow_sub_one ht'.ne'] at e
    exact (mul_comm _ _).trans_le (((div_le_div_iff₀ ha' ht').mp e).trans_eq (mul_comm _ _))
  exact q.trans (by nlinarith [mul_nonneg ha'.le (sq_nonneg (t^b-3/2))])

lemma crude {a b M r : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ha : 1 < a) (hb : 1 ≤ b) (hr : 0 < r) (he : π*r^2 ≤ b)
    (h : (∫ z in ball (0:ℂ) M, L b f z) ≤ b) {w : ℂ} (hw : ‖w‖ + r ≤ M) :
    S f w ≤ exp (π*r^2/2) * (a + (4*a/(π*r^2)) * (b*exp (-log a*b))) := by
  have hb' : 0 < b := by linarith
  have hp : 0 < a := by linarith
  let _ : IsFiniteMeasure (volume.restrict (ball w r)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi := it (lc hb' hf.continuous) w r
  have hi' := it (sc hf.continuous) w r
  have q : (∫ z in ball w r, L b f z) ≤ b :=
    (leball (lc hb' hf.continuous) (fun z => sq_nonneg _) (by rwa [dist_zero_right])).trans h
  have h' := setIntegral_mono_on hi'
    ((integrable_const a).add ((integrable_const (1:ℝ)).fun_add hi |>.const_mul (2*a*exp (-log a*b))))
    measurableSet_ball (fun z _ => scalar ha hb (sn f z))
  simp only [Pi.add_apply] at h'
  rw [integral_add (integrable_const _) (((integrable_const _).fun_add hi).const_mul _),
    integral_const_mul,integral_add (integrable_const _) hi,setIntegral_const,setIntegral_const,
    area hr.le,smul_eq_mul,smul_eq_mul,mul_one] at h'
  apply le_of_mul_le_mul_left _ (show 0 < π*r^2 by positivity)
  apply (submean hr hf w).trans
  apply (mul_le_mul_of_nonneg_left h' (exp_pos _).le).trans
  rw [mul_left_comm (π*r^2)]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add he q)
    (show 0 ≤ 2*a*exp (-log a*b) by positivity)) (π*r^2*a)).trans_eq (by
      have := pi_pos; field_simp; ring)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma cap {b M : ℕ → ℝ} {F : ℕ → ℂ → ℂ}
    (hb : Tendsto b atTop atTop) (hm : Tendsto M atTop atTop)
    (hf : ∀ n, Differentiable ℂ (F n))
    (h : ∀ n, (∫ z in ball (0:ℂ) (M n), L (b n) (F n) z) ≤ b n)
    (t : ℝ) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ t → S (F n) w ≤ c := by
  obtain ⟨a,ha,ha'⟩ := exists_between hc
  have e : Tendsto (fun r : ℝ => exp (π*r^2/2) * a) (𝓝[>] 0) (𝓝 a) := by
    simpa using (show Continuous (fun r : ℝ => exp (π*r^2/2) * a) by
      fun_prop).continuousWithinAt (s := Ioi (0:ℝ)) (x := 0) |>.tendsto
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and (e.eventually_lt_const ha')).exists
  change 0 < r at hr
  have e' := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (log_pos ha)).comp hb
  have e'' : Tendsto (fun n => exp (π*r^2/2) * (a + (4*a/(π*r^2)) *
      (b n*exp (-log a*b n)))) atTop (𝓝 (exp (π*r^2/2) * a)) := by
    simpa [Function.comp_def] using
      (((e'.const_mul (4*a/(π*r^2))).const_add a).const_mul (exp (π*r^2/2)))
  filter_upwards [hb.eventually (eventually_ge_atTop 1),hb.eventually (eventually_ge_atTop (π*r^2)),
    hm.eventually (eventually_ge_atTop (t+r)),e''.eventually_le_const he] with n h₁ h₂ h₃ h₄ w hw
  exact (crude (hf n) ha h₁ hr h₂ (h n) (w := w)
    ((add_le_add_left hw _).trans h₃)).trans h₄

lemma normal_cap {F : ℕ → ℂ → ℂ} (hF : ∀ n, Differentiable ℂ (F n))
    (h : ∀ t : ℝ, ∀ c : ℝ, 1 < c → ∀ᶠ n in atTop, ∀ w, ‖w‖ ≤ t → S (F n) w ≤ c) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ z, S f z ≤ 1) ∧ ∃ k : ℕ → ℕ, StrictMono k ∧
      TendstoLocallyUniformly (F ∘ k) f atTop := by
  obtain ⟨f,hf,k,hk,ht⟩ := normal hF (by
    intro z
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h (‖z‖+2) 2 (by norm_num))
    choose C hC using fun n => (isCompact_closedBall z 2).exists_bound_of_continuousOn
      (hF n).continuous.continuousOn
    let D := ∑ n ∈ Finset.range N, |C n|
    have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine ⟨D + 2*exp (π*(‖z‖+2)^2/2),by positivity,?_⟩
    intro n w hw
    rcases lt_or_ge n N with e | e
    · apply le_add_of_le_of_nonneg _ (by positivity)
      exact ((hC n _ hw).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun m => |C m|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr e))
    have hw' : ‖w‖ ≤ ‖z‖ + 2 := by
      rw [← dist_zero_right,← dist_zero_right z]
      linarith [dist_triangle w z 0,mem_closedBall.mp hw]
    apply le_add_of_nonneg_of_le hd
    have q := hN n e w hw'
    unfold S at q
    rw [neg_mul,neg_div,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at q
    exact q.trans (by gcongr))
  refine ⟨f,hf,fun z => ?_,k,hk,ht⟩
  have e := ht.tendsto_comp (hf z).continuousAt (tendsto_const_nhds (x := z))
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  exact le_of_tendsto (e.norm.mul_const (exp (-π*‖z‖^2/2)))
    ((hk.tendsto_atTop.eventually (h ‖z‖ c hc)).mono fun n hn => hn z le_rfl)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

/- Uniform large-exponent bound on a fixed observation window. The energy
   in a larger window either gives normality or pays for the trivial bound. -/
def win (r : ℝ) (g : ℂ → ℝ) := ∫ z in ball (0:ℂ) r, g z

lemma local0 {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, R ≤ M ∧ ∀ b, M ≤ b → ∀ f : ℂ → ℂ, Differentiable ℂ f →
      win M (L b f) ≤ b → √b * win R (D b f) ≤ 1158*R := by
  by_contra! h
  let M (n : ℕ) := R + (n:ℝ)
  have hm : Tendsto M atTop atTop := tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hR.le) tendsto_natCast_atTop_atTop
  choose b hb F hF he hg using fun n => h (M n) (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have ht := tendsto_atTop_mono hb hm
  obtain ⟨f,hf,ch,k,hk,hu⟩ := normal_cap hF
    (fun t _ hc => cap ht hm hF he t hc)
  let s : Seq := ⟨F ∘ k,b ∘ k,f,hf,(fun n => hF _),hu,ch,
    (fun n => lt_of_lt_of_le (show 0 < M (k n) by unfold M; positivity) (hb _)),
    ht.comp hk.tendsto_atTop⟩
  obtain ⟨n,hn⟩ := (int_lim s hR).exists
  exact (hg (k n)).not_ge hn

lemma pay {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, R ≤ M ∧ ∀ᶠ b : ℝ in atTop, ∀ f : ℂ → ℂ, Differentiable ℂ f →
      √b * win R (D b f) ≤ 1158*R + (1/M^2) * win M (L b f) := by
  obtain ⟨M,hM,h⟩ := local0 hR
  have hm := hR.trans_le hM
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop ((π*R^2*M^2)^2)]
    with b hb he f hf
  have hb' := hm.trans_le hb
  rcases le_total (win M (L b f)) b with h'|h'
  · have hc : 0 ≤ win M (L b f) := integral_nonneg (fun _ => sq_nonneg _)
    exact le_add_of_le_of_nonneg (h b hb f hf h') (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have q : π*R^2*M^2 ≤ √b := le_sqrt_of_sq_le he
  have d : win R (D b f) ≤ π*R^2 := by
    have hd := integral_mono (it (dc hb' hf.continuous) 0 R)
      (it (continuous_const (y := (1:ℝ))) 0 R) (fun z => du b f z)
    simpa [win,area hR.le] using hd
  calc
    _ ≤ √b * (π*R^2) := mul_le_mul_of_nonneg_left d (sqrt_nonneg _)
    _ ≤ (1/M^2) * b := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_assoc]
      exact (mul_le_mul_of_nonneg_left q (sqrt_nonneg _)).trans_eq (mul_self_sqrt hb'.le)
    _ ≤ _ := mul_le_mul_of_nonneg_left h' (by positivity)

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

def pair (r t : ℝ) (g : ℂ → ℝ) := win r (fun a => win t (fun x => g (x+a)))

lemma wp {g : ℂ → ℝ} (hc : Continuous g) (r t : ℝ) :
    IntegrableOn (fun a => win t (fun x => g (x+a))) (ball (0:ℂ) r) ∧
    pair r t g = pair t r g := by
  have h : Continuous (fun p : ℂ × ℂ => g (p.2+p.1)) := by fun_prop
  have hi : Integrable (fun p : ℂ × ℂ => g (p.2+p.1))
      ((volume.restrict (ball 0 r)).prod (volume.restrict (ball 0 t))) := by
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).mono_set (prod_mono ball_subset_closedBall ball_subset_closedBall)
  refine ⟨hi.integral_prod_left,?_⟩
  unfold pair win
  rw [integral_integral_swap (f := fun a x => g (x+a)) hi]
  simp only [add_comm]

lemma lower {g : ℂ → ℝ} (hc : Continuous g) (hn : ∀ z, 0 ≤ g z) {u r t : ℝ}
    (hr : 0 < r) (h : r + u ≤ t) : π*r^2 * win u g ≤ pair t r g := by
  rw [ (wp hc t r).2]
  have q := setIntegral_mono_on (it (continuous_const (y := win u g)) 0 r)
    (wp hc r t).1 measurableSet_ball (fun a ha => by
      unfold win
      rw [shift]
      exact leball hc hn (by rw [dist_comm]; linarith [mem_ball.mp ha]))
  rw [setIntegral_const,area hr.le,smul_eq_mul] at q
  exact q

lemma upper {g : ℂ → ℝ} (hc : Continuous g) (hn : ∀ z, 0 ≤ g z) {u r t : ℝ}
    (hr : 0 < r) (h : r + t ≤ u) : pair t r g ≤ π*r^2 * win u g := by
  rw [(wp hc t r).2]
  have q := setIntegral_mono_on (wp hc r t).1 (it (continuous_const (y := win u g)) 0 r)
    measurableSet_ball (fun a ha => by
      unfold win
      rw [shift]
      exact leball hc hn (by rw [dist_zero_right]; linarith [mem_ball.mp ha,dist_zero_right a]))
  rw [setIntegral_const,area hr.le,smul_eq_mul] at q
  exact q

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma avg {b R M N : ℝ} (hb : 0 < b) (hR : 0 < R) (hm : R ≤ M) (hN : 2*M < N)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      √b * win R (D b g) ≤ 1158*R + (1/M^2) * win M (L b g)) :
    √b * (π*R^2 * win (N-2*M) (D b f)) ≤
      π*N^2 * (1158*R) + π * win N (L b f) := by
  have hM := hR.trans_le hm
  have hd := dc hb hf.continuous
  have hl := lc hb hf.continuous
  have hi := (wp hd (N-M) R).1.const_mul √b
  have hj := (wp hl (N-M) M).1.const_mul (1/M^2)
  have he := integral_mono hi ((it (continuous_const (y := 1158*R)) 0 (N-M)).fun_add hj)
    (fun a => by
      have ha := h _ (dt hf a)
      simpa only [win,D,L,st] using ha)
  rw [integral_const_mul,integral_add (it continuous_const _ _) hj,setIntegral_const,
    area (show 0 ≤ N-M by linarith),smul_eq_mul,integral_const_mul] at he
  have h₁ := lower hd (dn0 b f) hR (show R+(N-2*M) ≤ N-M by linarith)
  have h₂ := upper hl (fun _ => sq_nonneg _) hM (show M+(N-M) ≤ N by linarith)
  refine (mul_le_mul_of_nonneg_left h₁ (sqrt_nonneg b)).trans (he.trans ?_)
  refine add_le_add (by gcongr <;> linarith)
    ((mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 1/M^2 by positivity)).trans_eq ?_)
  field_simp

lemma deficit {b t N : ℝ} (hb : 0 < b) (ht : 0 < t) (h : t ≤ N)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    π*t^2 - win N (L b f) ≤ win t (D b f) := by
  have hl := lc hb hf.continuous
  have q := leball hl (fun _ => sq_nonneg _) (r := t) (t := N)
    (a := 0) (b := 0) (by simpa)
  have e := integral_mono ((it (continuous_const (y := (1:ℝ))) 0 t).fun_sub (it hl 0 t))
    (it (dc hb hf.continuous) 0 t) (fun z => le_max_left _ _)
  rw [integral_sub (it continuous_const _ _) (it hl _ _),setIntegral_const,area ht.le,smul_eq_mul,
    mul_one] at e
  exact (sub_le_sub_left q _).trans e

end
end Planar

namespace Planar
open Filter Metric Set Real MeasureTheory Topology
open scoped ComplexConjugate
noncomputable section

lemma normAvg {b R M N E : ℝ} (hb : 0 < b) (hR : 1 ≤ R) (hM : 0 < M)
    (hN : 2*M < N)
    (h : √b * (π*R^2 * (π*(N-2*M)^2 - E)) ≤ π*N^2 * (1158*R) + π * E) :
    (1-2*M/N)^2 - (2000/R)/√b ≤ E/(π*N^2) := by
  have hr : 0 < R := by linarith
  have hn : 0 < N := by linarith
  have pp := pi_pos
  rcases le_total E (π*N^2) with he|he
  · have p : 1158*R+π ≤ π*(2000*R) := by
      nlinarith [pi_gt_three,pi_lt_four]
    have q : π*N^2 * (1158*R) + π * E ≤ π*N^2*(π*(2000*R)) :=
      (add_le_add_right (mul_le_mul_of_nonneg_left he pp.le) _).trans
        (by rw [mul_comm π (π*N^2),← mul_add]; exact mul_le_mul_of_nonneg_left p (by positivity))
    rw [sub_le_comm]
    apply le_of_mul_le_mul_left _ (show 0 < √b*(π*R^2)*(π*N^2) by positivity)
    calc
      _ = √b * (π*R^2 * (π*(N-2*M)^2 - E)) := by field_simp
      _ ≤ π*N^2*(π*(2000*R)) := h.trans q
      _ = _ := by field_simp
  · have q : 0 ≤ 2*M/N := by positivity
    have q' : 2*M/N ≤ 1 := (div_le_one hn).mpr hN.le
    refine (sub_le_self _ (by positivity)).trans ((show (1-2*M/N)^2 ≤ 1 from ?_).trans
      ((one_le_div (by positivity : 0 < π*N^2)).mpr he))
    nlinarith

lemma uniform {R : ℝ} (hR : 1 ≤ R) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ b in atTop, ∀ N : ℝ, 2*M < N →
      ∀ f : ℂ → ℂ, Differentiable ℂ f →
      (1-2*M/N)^2 - (2000/R)/√b ≤ win N (L b f)/(π*N^2) := by
  have hr : 0 < R := by linarith
  obtain ⟨M,hm,h⟩ := pay hr
  have hM := hr.trans_le hm
  refine ⟨M,hM,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with b hh hb N hN f hf
  apply normAvg hb hR hM hN
  exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (deficit hb (sub_pos.mpr hN) (by linarith) hf) (by positivity)) (sqrt_nonneg _))
    (avg hb hr hm hN hf hh)

end
end Planar

namespace Planar
open Real MeasureTheory Filter
open scoped Topology

noncomputable def penalty (β : ℝ) (f : ℂ → ℂ) (z : ℝ × ℝ) :=
  ((‖f (Z z)‖ * exp (-π*(z.1^2+z.2^2)/2))^β-1)^2

noncomputable def poly (n : ℕ) (c : Fin n → ℂ) (z : ℂ) := ∑ i, c i*z^i.val

noncomputable def loss (β r : ℝ) (n : ℕ) (c : Fin n → ℂ) :=
  (∫ x in (-r)..r, ∫ y in (-r)..r, if x^2+y^2 < r^2 then
    penalty β (poly n c) (x,y) else 0)/(π*r^2)

noncomputable def best (β r : ℝ) :=
  sInf {u : ℝ | ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β r n c}

lemma cont_poly (n : ℕ) (c : Fin n → ℂ) : Continuous (poly n c) := by
  unfold poly
  fun_prop

lemma cont_pen {β : ℝ} (hb : 0 < β) {f : ℂ → ℂ} (hf : Continuous f) :
    Continuous (penalty β f) := by
  have hg : Continuous (fun z : ℝ × ℝ => exp (-π*(z.1^2+z.2^2)/2)) := by fun_prop
  exact ((((hf.comp cont_Z).norm.mul hg).rpow_const (p := β) (fun _ => .inr hb.le)).sub
    continuous_const).pow 2

lemma loss_eq {β r : ℝ} (hb : 0 < β) (hr : 0 < r) (n : ℕ) (c : Fin n → ℂ) :
    loss β r n c = (∫ z in disk r, penalty β (poly n c) z)/(π*r^2) :=
  congrArg (fun x => x/(π*r^2)) (disk_int hr _ (cont_pen hb (cont_poly n c)))

lemma loss_nn {β r : ℝ} (hb : 0 < β) (hr : 0 < r) (n : ℕ) (c : Fin n → ℂ) :
    0 ≤ loss β r n c := by
  rw [loss_eq hb hr]
  exact div_nonneg (integral_nonneg (fun z => sq_nonneg _)) (by positivity)

lemma best_le {β r : ℝ} (hb : 0 < β) (hr : 0 < r) (n : ℕ) (c : Fin n → ℂ) :
    best β r ≤ loss β r n c := by
  refine csInf_le ⟨0,?_⟩ ⟨n,c,rfl⟩
  rintro _ ⟨k,d,rfl⟩
  exact loss_nn hb hr k d

lemma best_nn {β r : ℝ} (hb : 0 < β) (hr : 0 < r) : 0 ≤ best β r := by
  refine le_csInf ⟨_,0,fun _ => 0,rfl⟩ ?_
  rintro _ ⟨k,d,rfl⟩
  exact loss_nn hb hr k d


lemma lw {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (n : ℕ) (c : Fin n → ℂ) :
    loss b r n c = win r (L b (poly n c))/(π*r^2) := by
  rw [loss_eq hb hr,win,← disc_int hr]
  simp only [L,S,sq_Z,penalty]

lemma best_upper {b : ℝ} (hb : 0 < b) :
    ∀ᶠ r in atTop, best b r ≤ 1 := by
  filter_upwards [eventually_gt_atTop 0] with r hr
  refine (best_le hb hr 0 (fun _ => 0)).trans_eq ?_
  rw [lw hb hr]
  simp [win,L,S,poly,zero_rpow hb.ne',area hr.le,div_self (by positivity : π*r^2 ≠ 0)]

lemma plane_nn {b : ℝ} (hb : 0 < b) :
    0 ≤ √b * (1 - liminf (best b) atTop) :=
  mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr
    (liminf_le_of_frequently_le (best_upper hb).frequently
      (isBoundedUnder_of_eventually_ge
        ((eventually_gt_atTop 0).mono fun _ hr => best_nn hb hr))))

lemma plane_le {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ b : ℝ in atTop, √b * (1 - liminf (best b) atTop) ≤ 2000/R := by
  obtain ⟨M,hM,h⟩ := uniform hR
  filter_upwards [eventually_gt_atTop 0,h] with b hb he
  let t (r : ℝ) := (1-2*M/r)^2-(2000/R)/√b
  have hl : ∀ᶠ r in atTop, t r ≤ best b r := by
    filter_upwards [eventually_gt_atTop (2*M)] with r hr
    refine le_csInf ⟨_,0,fun _ => 0,rfl⟩ ?_
    rintro _ ⟨n,c,rfl⟩
    rw [lw hb (by linarith)]
    exact he r hr _ (by unfold poly; fun_prop)
  have ht : Tendsto t atTop (𝓝 (1-(2000/R)/√b)) := by
    simpa [t] using ((((show Tendsto (fun u : ℝ => u) atTop atTop from Filter.tendsto_id).const_div_atTop (2*M)).const_sub 1).pow 2
      |>.sub_const ((2000/R)/√b))
  have q := liminf_le_liminf hl ht.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le (best_upper hb)).isCoboundedUnder_ge
  rw [ht.liminf_eq] at q
  rw [mul_comm,← le_div_iff₀ (sqrt_pos.mpr hb)]
  linarith

lemma main : Tendsto (fun b : ℝ => √b * (1 - liminf (best b) atTop)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with b hb using hc.trans_le (plane_nn hb)
  · obtain ⟨R,hR,h⟩ := ((eventually_ge_atTop (1:ℝ)).and
      (((show Tendsto (fun u : ℝ => u) atTop atTop from Filter.tendsto_id).const_div_atTop 2000).eventually_lt_const hc)).exists
    exact (plane_le hR).mono fun _ hb => hb.trans_lt h

end Planar


theorem Conjectures.EdgePublic.GeoUnrestrictedPlaneGain : (by
  classical
  exact (let Z := fun (x y : ℝ) => (x:ℂ)+Complex.I*(y:ℂ)
let loss := fun (β R : ℝ) (n : ℕ) (c : Fin n → ℂ) =>
 (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then
    ((‖∑ i, c i*(Z x y)^i.val‖ * Real.exp (-Real.pi*(x^2+y^2)/2))^β-1)^2 else 0)/
    (Real.pi*R^2)
let plane := fun β : ℝ => 1-Filter.liminf (fun R => sInf {u : ℝ |
  ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop

Filter.Tendsto (fun β => Real.sqrt β*plane β) Filter.atTop (nhds 0))) := by
  exact Planar.main
