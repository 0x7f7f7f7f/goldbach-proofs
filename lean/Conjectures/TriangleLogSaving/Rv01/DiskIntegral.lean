import Conjectures.TriangleLogSaving.Rv01.DiskTransfer
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section
namespace TriangleRv01.Circle.Scene
open Complex Osc Low Finset MeasureTheory Filter
open PrimeRows (X)
open scoped Classical
variable {c : Case} (s : Scene c) {q : ℕ}

def slope (q : ℕ) (z : ℂ) (x : X c.K) : ℂ :=
  ∑ n ∈ Icc 1 c.K, if c.keep n then
    (n.factorization c.p:ℂ) * z^(n.factorization c.p-1) * (s.tone q n x:ℂ) else 0

def integrand (q : ℕ) (z : ℂ) (x : X c.K) := exp (s.poly q z x * I)

def changeAt (q : ℕ) (z : ℂ) (x : X c.K) := s.integrand q z x * (s.slope q z x * I)

def extension (q : ℕ) (z : ℂ) := ∫ x, s.integrand q z x ∂law c.K

lemma poly_ct (q : ℕ) : Continuous (fun p : ℂ × X c.K => s.poly q p.1 p.2) := by
  unfold poly
  refine continuous_const.add (continuous_finsetSum _ fun n _ => ?_)
  have hh : Continuous (fun p : ℂ × X c.K => s.tone q n p.2) := (s.tone_ct q n).comp continuous_snd
  split_ifs <;> fun_prop

lemma slope_ct (q : ℕ) : Continuous (fun p : ℂ × X c.K => s.slope q p.1 p.2) := by
  unfold slope
  refine continuous_finsetSum _ fun n _ => ?_
  have hh : Continuous (fun p : ℂ × X c.K => s.tone q n p.2) := (s.tone_ct q n).comp continuous_snd
  split_ifs <;> fun_prop

lemma int_ct (q : ℕ) : Continuous (fun p : ℂ × X c.K => s.integrand q p.1 p.2) :=
  ((s.poly_ct q).mul continuous_const).cexp

lemma change_ct (q : ℕ) : Continuous (fun p : ℂ × X c.K => s.changeAt q p.1 p.2) :=
  (s.int_ct q).mul ((s.slope_ct q).mul continuous_const)

private lemma slice {F : ℂ → X c.K → ℂ} 
    (hf : Continuous (fun p : ℂ × X c.K => F p.1 p.2)) (z : ℂ) :
    Continuous (F z) := by
  have hh : Continuous (fun x : X c.K => (z,x)) := continuous_const.prodMk continuous_id
  exact hf.comp hh

lemma int_ct_at (q : ℕ) (z : ℂ) : Continuous (s.integrand q z) :=
  slice (F:=s.integrand q) (s.int_ct q) z

lemma poly_der (q : ℕ) (z : ℂ) (x : X c.K) :
    HasDerivAt (fun w => s.poly q w x) (s.slope q z x) z := by
  unfold poly slope
  apply HasDerivAt.const_add
  refine HasDerivAt.fun_sum (A:=fun n : ℕ => fun w : ℂ =>
    if c.keep n then w ^ n.factorization c.p * (s.tone q n x:ℂ) else 0) ?_
  intro n hn
  by_cases h : c.keep n
  · simp only [if_pos h]
    exact (hasDerivAt_pow _ z).mul_const _
  simp only [if_neg h]
  exact hasDerivAt_const _ _

lemma int_der (q : ℕ) (z : ℂ) (x : X c.K) :
    HasDerivAt (fun w => s.integrand q w x) (s.changeAt q z x) z :=
  ((s.poly_der q z x).mul_const I).cexp

lemma extension_der (q : ℕ) (z : ℂ) :
    HasDerivAt (s.extension q) (∫ x, s.changeAt q z x ∂law c.K) z := by
  have hk : IsCompact (Metric.closedBall z 1 ×ˢ Set.Icc (0:X c.K) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (s.change_ct q).continuousOn
  have hm : ∀ᵐ x ∂law c.K, x ∈ Set.Icc (0:X c.K) 1 := by
    rw [law,cube_eq]
    exact ae_restrict_mem measurableSet_Icc
  have hc : Continuous (s.changeAt q z) :=
    slice (F:=s.changeAt q) (s.change_ct q) z
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=s.integrand q) (F':=s.changeAt q) (μ:=law c.K) (bound:=fun _ => B)
    (Metric.closedBall_mem_nhds z one_pos)
    (Eventually.of_forall fun w => (s.int_ct_at q w).aestronglyMeasurable)
    (cube_int (s.int_ct_at q z)) hc.aestronglyMeasurable
    (hm.mono fun x hx w hw => hB (w,x) ⟨hw,hx⟩) (integrable_const B)
    (Eventually.of_forall fun x w _ => s.int_der q w x)).2

lemma extension_real (q : ℕ) (t : ℝ) :
    c.charAt q s.a.e.twist s.z s.w s.u s.v t = s.extension q t := by
  simp only [Case.charAt,extension,integrand,s.real_poly,
    show PrimeRows.μ c.K = law c.K from cube_eq.symm,mul_comm I]

lemma average (hq : c.adjacent q) (z : ℂ) :
    s.extension q z =
      ∫ x, cis s.constant * (∫ y, exp (s.a.series q (s.array q x) z y * I)
        ∂law c.K) ∂cube (Small c) := by
  have hp := (s.a.above q hq).freeze_preserving
  rw [show PrimeRows.μ c.K = law c.K from cube_eq.symm] at hp
  have hi := cube_int (s.int_ct_at q z)
  have he : s.extension q z = ∫ x, ∫ y,
      s.integrand q z ((s.a.above q hq).freeze x y) ∂law c.K ∂cube (Small c) := by
    refine Eq.trans ?_ (integral_prod _ (hp.integrable_comp_of_integrable hi))
    unfold extension
    conv_lhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable
      (by rw [hp.map_eq];exact hi.aestronglyMeasurable)]
    rfl
  rw [he]
  simp only [integrand,s.transfer hq,add_mul,exp_add,integral_const_mul,cis]

lemma extension_bound (hm : ∀ m : Modes c, m.Controlled) (hq : c.adjacent q)
    {z : ℂ} (hz : ‖z‖ = c.b.w (-3)) : ‖s.extension q z‖ ≤ Real.exp 2 := by
  rw [s.average hq]
  apply prob_bound
  intro x
  rw [norm_mul,cis_norm,one_mul]
  exact s.a.series_bound (s.estimates q x (hm _)) hz q

end TriangleRv01.Circle.Scene
end
