import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDGerm.LDGerm
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDGrowth.GluedBranches
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Reflection
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.MonicLimit
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Jet

/-!
# From an accumulating Landau diagonal to a reflected component

The variable of APoly is the second, unscaled complex coordinate. Its
coefficient of index j contains the derivative of order q-j. The reflected
equation B is polynomial in the first coordinate with entire coefficients
beta. The selected points stay in the prescribed set, including when the
accumulation point itself is an exceptional parameter.
-/

noncomputable section

namespace LandauGerm

open Polynomial Finset Filter Topology LandauRoots
open scoped ComplexConjugate

variable {q : ℕ} {α p : ℂ} {F : ℂ → ℂ} {E : Set ℂ}

def APoly (q : ℕ) (α : ℂ) (F : ℂ → ℂ) : ℂ → ℂ[X] :=
  poly q fun j z => (-α)^j * (q.choose j : ℂ) * iteratedDeriv (q-j) F z

theorem APoly_eval (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z w : ℂ) :
    (APoly q α F z).eval w = A q α F z w := by
  rw [APoly, poly_eval]
  symm
  rw [A, ← sum_range_reflect, family]
  refine sum_congr rfl fun j hj => ?_
  have h := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel, Nat.sub_sub_self h, Nat.choose_symm h, mul_pow]
  ring

theorem APoly_degree (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    (APoly q α F z).natDegree ≤ q :=
  poly_degree _ _ _

theorem APoly_coeff_formula (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z : ℂ) (j : ℕ) :
    (APoly q α F z).coeff j =
      if j ≤ q then (-α)^j * (q.choose j : ℂ) * iteratedDeriv (q-j) F z else 0 := by
  simp only [APoly, poly, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq',
    mem_range, Nat.lt_succ_iff]

theorem APoly_coeff (hf : Differentiable ℂ F) (q : ℕ) (α : ℂ) (j : ℕ) :
    Differentiable ℂ (fun z => (APoly q α F z).coeff j) := by
  simp only [APoly_coeff_formula]
  by_cases hj : j ≤ q
  · simp only [ite_eq_left hj]
    intro z
    have h : AnalyticAt ℂ (iteratedDeriv (q-j) F) z := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf.analyticAt _).iterated_deriv _
    exact (differentiableAt_const _).mul h.differentiableAt
  · simp only [ite_eq_right hj]
    exact differentiable_const _

theorem APoly_top (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z : ℂ) :
    (APoly q α F z).coeff q = (-α)^q * F z := by
  simp [APoly_coeff_formula]

theorem APoly_ne (q : ℕ) (hα : α ≠ 0) (hne : F ≠ 0) :
    ∃ z, APoly q α F z ≠ 0 := by
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hne
  refine ⟨z,fun he => ?_⟩
  have hh := APoly_top q α F z
  rw [he, coeff_zero] at hh
  exact mul_ne_zero (pow_ne_zero q (neg_ne_zero.mpr hα)) hz hh.symm

/-- The coefficients of the polynomial in z obtained after reflection. -/
def beta (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (i : Fin (q+1)) (u : ℂ) : ℂ :=
  conj ((APoly q α F (conj u)).coeff i.val)

theorem beta_entire (hf : Differentiable ℂ F) (q : ℕ) (α : ℂ) (i : Fin (q+1)) :
    Differentiable ℂ (beta q α F i) := by
  intro z
  change DifferentiableAt ℂ
    (conj ∘ (fun y => (APoly q α F y).coeff i.val) ∘ conj) z
  exact differentiableAt_conj_conj_iff.mpr (APoly_coeff hf q α i.val (conj z))

theorem B_eq_sum (q : ℕ) (α : ℂ) (F : ℂ → ℂ) (z u : ℂ) :
    B q α F z u = ∑ i : Fin (q+1), beta q α F i u * z^i.val := by
  rw [B, ← APoly_eval, eval_eq_sum_range' (Nat.lt_succ_of_le
    (APoly_degree q α F (conj u))), ← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,map_mul,map_pow,starRingEnd_self_apply,beta]

theorem exists_test (q : ℕ) (hα : α ≠ 0) (hne : F ≠ 0) :
    ∃ t : ℂ, (fun z => B q α F z t) ≠ 0 := by
  obtain ⟨z,hz⟩ := APoly_ne q hα hne
  refine ⟨conj z,fun h => hz ?_⟩
  apply Polynomial.funext
  intro w
  have hh := congrFun h (conj w)
  simpa [B, APoly_eval] using congrArg conj hh

/-- The witness graph defines a common germ at every nearby parameter.
No regularity of the leading polynomial coefficient at p is required. -/
theorem CommonGerm.near_common (e : CommonGerm q α p F E) :
    ∀ᶠ z in 𝓝 p, e.W z ∈ commonGerms (APoly q α F) (B q α F) z := by
  filter_upwards [e.analytic.eventually_continuousAt,
    eventually_eventually_nhds.mpr e.vanishes] with z hz he
  refine ⟨e.W,rfl,hz,?_,he.mono fun _ hy => hy.2⟩
  exact he.mono fun y hy => (APoly_eval q α F y (e.W y)).trans hy.1

theorem CommonGerm.hits_common (e : CommonGerm q α p F E) :
    ∃ᶠ z in 𝓝[≠] p, z ∈ E ∧ conj z ∈ commonGerms (APoly q α F) (B q α F) z := by
  apply (e.hits.and_eventually (e.near_common.filter_mono nhdsWithin_le_nhds)).mono
  rintro z ⟨⟨hz,he⟩,hg⟩
  exact ⟨hz,he ▸ hg⟩

theorem APoly_hits (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt p (𝓟 E)) (hz : ∀ z ∈ E, A q α F z (conj z) = 0) :
    ∃ᶠ z in 𝓝[≠] p, z ∈ E ∧ conj z ∈ commonGerms (APoly q α F) (B q α F) z :=
  (common_at_point hα hf hne hacc hz).some.hits_common

theorem CommonGerm.infinite (e : CommonGerm q α p F E) {U : Set ℂ} (hu : CoDiscrete U) :
    Set.Infinite {z | z ∈ E ∧ z ∈ U ∧ conj z ∈ commonGerms (APoly q α F) (B q α F) z} := by
  apply Set.Infinite.of_accPt (x := p)
  rw [accPt_iff_frequently_nhdsNE]
  exact (e.hits_common.and_eventually (hu p)).mono fun _ h => ⟨h.1.1,h.2,h.1.2⟩

/-- Match the physical conjugate coordinate used in the scaling lemmas. -/
theorem APoly_eq_magnetic (q : ℕ) (α : ℂ) (F : ℂ → ℂ) :
    APoly q α F = ConfluentJet.magnetic α q F := by
  funext z
  apply Polynomial.funext
  intro w
  rw [APoly_eval, ConfluentJet.magnetic_eval, ConfluentJet.symbol, eval_finsetSum, A]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, show -α * w = (-1) * (α*w) by ring, mul_pow]
  ring

open LDReflect

/-- The dense factor retains the accumulation point in the prescribed trace. -/
theorem exists_dense_magnetic_factor (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt p (𝓟 E)) (hz : ∀ z ∈ E, A q α F z (conj z) = 0) :
    ∃ G : Poly, G ≠ 0 ∧ 0 < G.natDegree ∧ G.natDegree ≤ q ∧
      (∀ k, (G.coeff k).natDegree ≤ q * G.natDegree) ∧
      AccPt p (𝓟 (traceZeros E G)) ∧
      ∃ U : Set ℂ, Dense U ∧
        ∀ z ∈ U, G.map (evalRingHom z) ∣ ConfluentJet.magnetic α q F z := by
  obtain ⟨G,hG,hpos,hdeg,hcoeff,hpt,_,U,hu,hdiv⟩ :=
    LDGrowth.exists_dense_factor (β := beta q α F) (H := B q α F) (E := E) (p := p)
      (APoly q α F) (APoly_coeff hf q α) (APoly_degree q α F) (APoly_ne q hα hne)
      (beta_entire hf q α) (B_eq_sum q α F) (exists_test q hα hne) (APoly_hits hα hf hne hacc hz)
  rw [APoly_eq_magnetic] at hdiv
  exact ⟨G,hG,hpos,hdeg,hcoeff,hpt,U,hu,hdiv⟩

/-- Choosing a component after restricting to a convergent sequence preserves
the original accumulation point. Every infinite subset of its range still
accumulates there, regardless of the order used to factor the polynomial. -/
theorem component_at_point {G : Poly} (hG : G ≠ 0)
    (hacc : AccPt p (𝓟 (traceZeros E G))) :
    ∃ K : Poly, Component E G K ∧ AccPt p (𝓟 (traceZeros E K)) := by
  obtain ⟨x,hx,hmem⟩ :=
    exists_seq_forall_of_frequently (accPt_iff_frequently_nhdsNE.mp hacc)
  have hs : AccPt p (𝓟 (traceZeros (Set.range x) G)) := by
    rw [accPt_iff_frequently_nhdsNE]
    exact hx.frequently (Frequently.of_forall fun n =>
      ⟨Set.mem_range_self _, (hmem n).2⟩)
  obtain ⟨K,hK⟩ := exists_component hG (Set.Infinite.of_accPt hs)
  have hk : AccPt p (𝓟 (traceZeros E K)) := by
    rw [accPt_iff_frequently_nhdsNE]
    intro hbad
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.eventually hbad)
    apply hK.infinite
    refine ((range N).finite_toSet.image x).subset ?_
    rintro y ⟨⟨n,rfl⟩,hy⟩
    refine ⟨n,mem_range.mpr ?_,rfl⟩
    exact lt_of_not_ge fun h => hN n h ⟨(hmem n).1,hy⟩
  exact ⟨K,⟨hK.irreducible,hK.divides,Set.Infinite.of_accPt hk,hK.positive,
    hK.equal_degrees,hK.associated,hK.symmetric⟩,hk⟩

private theorem regular_divides {G K : Poly} {U : Set ℂ}
    (hf : Differentiable ℂ F) (hkg : K ∣ G) (hu : Dense U)
    (hd : ∀ z ∈ U, G.map (evalRingHom z) ∣ ConfluentJet.magnetic α q F z)
    (z : ℂ) (hz : K.leadingCoeff.eval z ≠ 0) :
    (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
      normalizedAt K z ∣ ConfluentJet.magnetic α q F z := by
  rw [← APoly_eq_magnetic] at hd ⊢
  exact normalizedAt_dvd_of_dense hkg hu (fun j => (APoly_coeff hf q α j).continuous)
    (APoly_degree q α F) hd z hz

/-- The selected component works simultaneously for any other analytic
Landau equation vanishing on E. Restricting that equation to the selected
trace forces its own ordinary factor to contain K. -/
theorem divides_every_equation {G K : Poly} (hc : Component E G K)
    (hacc : AccPt p (𝓟 (traceZeros E K))) (hα : α ≠ 0) (hf : Differentiable ℂ F)
    (he : ∀ z ∈ E, A q α F z (conj z) = 0) (z : ℂ) (hz : K.leadingCoeff.eval z ≠ 0) :
    normalizedAt K z ∣ ConfluentJet.magnetic α q F z := by
  by_cases hzero : F = 0
  · subst F
    simp [ConfluentJet.magnetic, ConfluentJet.symbol]
  obtain ⟨H,_,_,_,_,hH,U,hu,hdiv⟩ :=
    exists_dense_magnetic_factor hα hf hzero hacc (fun y hy => he y hy.1)
  have hkh := hc.divides_relation (Set.Infinite.of_accPt hH)
  exact (regular_divides hf hkh hu hdiv z hz).2.2

/-- Common zeros extend to every regular fiber of the selected relation. -/
theorem vanishes_on_component {G K : Poly} (hc : Component E G K)
    (hacc : AccPt p (𝓟 (traceZeros E K))) (hα : α ≠ 0) (hf : Differentiable ℂ F)
    (he : ∀ z ∈ E, A q α F z (conj z) = 0) {z w : ℂ}
    (hz : K.leadingCoeff.eval z ≠ 0) (hw : K.evalEval z w = 0) :
    A q α F z w = 0 := by
  rw [← APoly_eval, APoly_eq_magnetic]
  apply eval_eq_zero_of_dvd_of_eval_eq_zero (divides_every_equation hc hacc hα hf he z hz)
  rw [normalizedAt,eval_mul,map_evalRingHom_eval,hw,zero_mul]

theorem regular_accumulation {G K : Poly} (hc : Component E G K)
    (hacc : AccPt p (𝓟 (traceZeros E K))) :
    AccPt p (𝓟 {z ∈ traceZeros E K | K.leadingCoeff.eval z ≠ 0}) := by
  have hn : (fun z => K.leadingCoeff.eval z) ≠ 0 := by
    intro h
    apply leadingCoeff_ne_zero.mpr hc.irreducible.ne_zero
    apply Polynomial.funext
    intro z
    rw [eval_zero]
    exact congrFun h z
  have hd := coDiscrete_nonzero K.leadingCoeff.differentiable hn
  rw [accPt_iff_frequently_nhdsNE] at hacc ⊢
  exact hacc.and_eventually (hd p)

/-- The reduction to an irreducible reflected component, retaining the
given accumulation point. Its monic normalization divides the magnetic
polynomial at every regular parameter, also at multiple roots. -/
theorem exists_magnetic_component (hα : α ≠ 0) (hf : Differentiable ℂ F) (hne : F ≠ 0)
    (hacc : AccPt p (𝓟 E)) (hz : ∀ z ∈ E, A q α F z (conj z) = 0) :
    ∃ G K : Poly, G ≠ 0 ∧ G.natDegree ≤ q ∧ Component E G K ∧
      K.natDegree ≤ q ∧ AccPt p (𝓟 (traceZeros E K)) ∧
      ∀ z : ℂ, K.leadingCoeff.eval z ≠ 0 →
        (normalizedAt K z).Monic ∧ (normalizedAt K z).natDegree = K.natDegree ∧
          normalizedAt K z ∣ ConfluentJet.magnetic α q F z := by
  obtain ⟨G,hG,_,hdeg,_,hpt,U,hu,hdiv⟩ := exists_dense_magnetic_factor hα hf hne hacc hz
  obtain ⟨K,hc,hk⟩ := component_at_point hG hpt
  exact ⟨G,K,hG,hdeg,hc,(hc.outer_degree_le hG).trans hdeg,hk,
    regular_divides hf hc.divides hu hdiv⟩

/-- The finite exceptional set of first coordinates depends only on K.
A horizontal fiber is finite, even above a conjugate of a leading zero. -/
theorem regular_pairs {G K : Poly} (hc : Component E G K) :
    ∀ᶠ z in cofinite, K.leadingCoeff.eval z ≠ 0 ∧
      ∀ w, K.evalEval z w = 0 → K.leadingCoeff.eval (conj w) ≠ 0 := by
  have hn := leadingCoeff_ne_zero.mpr hc.irreducible.ne_zero
  have havoid : ∀ᶠ z in cofinite, ∀ u ∈ {u | K.leadingCoeff.IsRoot u},
      K.evalEval z (conj u) ≠ 0 :=
    (finite_setOfPred_isRoot hn).eventually_all.mpr fun u _ =>
      (hc.horizontal_finite (conj u)).compl_mem_cofinite
  filter_upwards [eventually_eval_ne_zero_cofinite hn,havoid] with z hz hu
  refine ⟨hz,fun w hw h => hu (conj w) h ?_⟩
  simpa only [starRingEnd_self_apply] using hw

/-- One cofinite set works simultaneously for all entire functions and
all levels whose diagonal equations vanish on the original set. -/
theorem common_equations {G K : Poly} (hc : Component E G K)
    (hacc : AccPt p (𝓟 (traceZeros E K))) :
    ∀ᶠ z in cofinite, ∀ w, K.evalEval z w = 0 →
      ∀ (q : ℕ) (α : ℂ) (F : ℂ → ℂ), α ≠ 0 → Differentiable ℂ F →
        (∀ y ∈ E, A q α F y (conj y) = 0) →
          A q α F z w = 0 ∧ B q α F z w = 0 := by
  filter_upwards [regular_pairs hc] with z hz
  intro w hw k a f ha hf he
  refine ⟨vanishes_on_component hc hacc ha hf he hz.1 hw,?_⟩
  have hb := vanishes_on_component hc hacc ha hf he (hz.2 w hw) ((hc.symmetric z w).mp hw)
  rw [B,hb,map_zero]

end LandauGerm

end
