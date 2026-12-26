import Main
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.Goldbach.GmUnsmoothPsiAp
import Mathlib

section

-- SPDX-License-Identifier: Apache-2.0

/-! Convert finite Hadamard bounds to absolute convergence and an explicit
    formula remainder, with the nonvanishing theorem from Main.
    The first two order-conversion proofs are adapted from
    CGandGameEngineLearner/goldbach-proofs, GmSmoothedExplicitFormula.lean
    lines 6776–6804, SHA256
    e800cfc6d63d6d765f84077e213087c9f0bccc6f6b5fc7f04a89595b4e14afa5. -/

noncomputable section
namespace CentralRamp.ZeroBridge

open GoldbachR581 GoldbachR581.Triangular Set
open scoped BigOperators

theorem order_eq_nat {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : z.re < 1) : dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
  have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
    intro he
    norm_num [he] at hz))
  have hm := meromorphicOrderAt_dirichletL_ne_top χ z
  rw [ha.meromorphicOrderAt_eq] at hm
  have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := by
    intro ht
    simp [ht] at hm
  apply WithTop.coe_injective
  rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
  simp

theorem weighted_eq_term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (W : ℂ → ℂ) (z : ℂ) : criticalWeighted χ W z = dirichletCriticalZeroTerm χ W z := by
  classical
  by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
  · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
    · rw [criticalWeighted, if_pos ⟨hz.1, hz.2, hzero⟩, dirichletCriticalZeroTerm, if_pos hz,
        order_eq_nat χ hz.2, Int.cast_natCast]
    · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he
      have h := hz.2
      norm_num [he] at h))
      have horder := (ha.analyticOrderAt_eq_zero).2 hzero
      simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, order_eq_nat χ hz.2,
        analyticOrderNatAt, horder]
  · rw [criticalWeighted, if_neg (fun h => hz ⟨h.1, h.2.1⟩), dirichletCriticalZeroTerm, if_neg hz]

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The strip predicate is the one used in the two Hadamard inequalities. -/
theorem on_line (hχ : χ.IsPrimitive) {z : ℂ}
    (hz : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) : z.re = 1 / 2 :=
  re_eq_half_of_grh LFunction_ne_zero_of_half_lt_re hχ hz.1 hz.2.1 hz.2.2

/-- Prune an arbitrary finite subset of ℂ to actual strip zeros and expose
    the natural analytic multiplicity. No truncation height is needed. -/
theorem finite_norm_sum (χ : DirichletCharacter ℂ q) (W : ℂ → ℂ) (S : Finset ℂ) :
    ∃ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) ∧
      (∑ z ∈ S, ‖dirichletCriticalZeroTerm χ W z‖) =
        ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖ := by
  classical
  let P := fun z : ℂ => 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
  refine ⟨S.filter P, fun _ hz => (Finset.mem_filter.mp hz).2, ?_⟩
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← weighted_eq_term]
  by_cases hz : P z
  · rw [if_pos hz, criticalWeighted, if_pos hz]
    simp
  · rw [if_neg hz, criticalWeighted, if_neg hz, norm_zero]

/-- Any finite-subset estimate gives genuine absolute convergence, even
    without an independent cubic-decay hypothesis on W. -/
theorem summable_norm_and_le {W : ℂ → ℂ} {C : ℝ}
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖) ≤ C) :
    Summable (fun z : ℂ => ‖dirichletCriticalZeroTerm χ W z‖) ∧
    (∑' z : ℂ, ‖dirichletCriticalZeroTerm χ W z‖) ≤ C := by
  let F := fun z : ℂ => ‖dirichletCriticalZeroTerm χ W z‖
  have hn : ∀ z, 0 ≤ F z := fun _ => norm_nonneg _
  have hb : ∀ S : Finset ℂ, (∑ z ∈ S, F z) ≤ C := by
    intro S
    obtain ⟨Z, hZ, he⟩ := finite_norm_sum χ W S
    exact he.trans_le (hfin Z hZ)
  exact ⟨summable_of_sum_le hn hb, Real.tsum_le_of_sum_le hn hb⟩

theorem norm_tsum_le_of_finite {W : ℂ → ℂ} {C : ℝ}
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * ‖W z‖) ≤ C) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ W z‖ ≤ C := by
  obtain ⟨hs, hb⟩ := summable_norm_and_le hfin
  exact (norm_tsum_le_tsum_norm hs).trans hb

/-- A finite bound for an arbitrary real shape on nonnegative heights.
    Typically A = √X and C depends on the primitive conductor q. -/
theorem norm_tsum_le_of_shape (hχ : χ.IsPrimitive)
    {W : ℂ → ℂ} {shape : ℝ → ℝ} {A C : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1 / 2 → ‖W z‖ ≤ A * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ W z‖ ≤ A * C := by
  apply norm_tsum_le_of_finite
  intro Z hZ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hfin Z hZ) hA)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hW z (on_line hχ (hZ z hz))) (Nat.cast_nonneg _)

/-- Apply the exact compact-window formula, keeping the trivial zeros explicit.
    The principal-character pole is present exactly at conductor one. -/
theorem mangoldt_remainder_le (hχ : χ.IsPrimitive)
    {h : ℝ → ℝ} {a b : ℝ} (hh : Continuous h) (hab : tsupport h ⊆ Icc a b)
    (hab₀ : a ≤ b) (hdecay : HasLaplaceCubicDecay h a b) (ha : 0 < a)
    {shape : ℝ → ℝ} {A C : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1 / 2 → ‖laplaceTransform h z‖ ≤ A * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C) :
    ‖mangoldtSum χ h - (if q = 1 then laplaceTransform h 1 else 0) +
      (∑' n, laplaceTransform h (dirichletTrivialZero χ n))‖ ≤ A * C := by
  have hb := norm_tsum_le_of_shape (W := laplaceTransform h) (shape := shape) hχ hA hW hfin
  rw [mangoldtSum_eq_full_zero_sums_of_cubic hχ hh hab hab₀ hdecay ha]
  rw [show ∀ x y z : ℂ, x - y - z - x + y = -z from fun x y z => by ring, norm_neg]
  exact hb

theorem mangoldt_sub_main_le (hχ : χ.IsPrimitive)
    {h : ℝ → ℝ} {a b : ℝ} (hh : Continuous h) (hab : tsupport h ⊆ Icc a b)
    (hab₀ : a ≤ b) (hdecay : HasLaplaceCubicDecay h a b) (ha : 0 < a)
    {shape : ℝ → ℝ} {A C T : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1 / 2 → ‖laplaceTransform h z‖ ≤ A * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C)
    (hT : ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ T) :
    ‖mangoldtSum χ h - (if q = 1 then laplaceTransform h 1 else 0)‖ ≤ A * C + T := by
  have hb := mangoldt_remainder_le (shape := shape) hχ hh hab hab₀ hdecay ha hA hW hfin
  let x := mangoldtSum χ h - (if q = 1 then laplaceTransform h 1 else 0)
  let y := ∑' n, laplaceTransform h (dirichletTrivialZero χ n)
  calc ‖x‖ = ‖x + y - y‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ A * C + T := add_le_add hb hT

end CentralRamp.ZeroBridge
end

end

section

-- SPDX-License-Identifier: Apache-2.0

/-! Triangular log windows. The trivial-zero argument adapts
    GmSmoothedExplicitFormula.lean, lines 5357–5403, to an arbitrary
    support interval. The absolute series is bounded, including q = 1. -/

noncomputable section
namespace CentralRamp.ZeroBridge

open MeasureTheory Set GoldbachR581 GoldbachR581.Triangular

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- The full absolute cost of the trivial zeros of any bounded test function. -/
theorem trivial_abs_le (χ : DirichletCharacter ℂ q)
    {h : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hh : Continuous h) (hs : tsupport h ⊆ Icc a b) (hu : ∀ t, ‖h t‖ ≤ 1) :
    (∑' n, ‖laplaceTransform h (dirichletTrivialZero χ n)‖) ≤
      (b-a) * (1-Real.exp (-2*a))⁻¹ := by
  classical
  let L := b-a
  have hL : 0 ≤ L := sub_nonneg.mpr hab
  have hs' : Function.support h ⊆ Icc a b := subset_closure.trans hs
  have hi : Integrable h := hh.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hs : HasCompactSupport h)
  have hmass : (∫ t, ‖h t‖) ≤ L := by
    have he : (∫ t, ‖h t‖) = ∫ t in Icc a b, ‖h t‖ := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1
      symm
      apply indicator_eq_self.2
      intro t ht
      exact hs' (Function.mem_support.mpr fun he => (Function.mem_support.mp ht) (by simp [he]))
    rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab (hh.norm.intervalIntegrable a b)
      (continuous_const.intervalIntegrable a b) (f := fun t => ‖h t‖) (g := fun _ => (1 : ℝ))
      (fun t _ => hu t)
    simpa [L] using hm
  let r := Real.exp (-2*a)
  have hr : 0 ≤ r := Real.exp_nonneg _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpt (n : ℕ) : ‖laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ L*r^n := by
    have hz : (dirichletTrivialZero χ n).re ≤ -(2*(n : ℝ)) := by
      unfold dirichletTrivialZero
      split_ifs <;> simp [Complex.mul_re] <;> linarith
    have ht := norm_laplaceTransform_le_of_re_nonpos hi (hs'.trans Icc_subset_Ici_self)
      (hz.trans (neg_nonpos.mpr (by positivity)))
    have hexp : Real.exp ((dirichletTrivialZero χ n).re * a) ≤ r^n := by
      rw [show r^n = Real.exp ((n : ℝ)*(-2*a)) from (Real.exp_nat_mul _ _).symm]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_right hz ha.le]
    exact ht.trans (mul_le_mul hmass hexp (Real.exp_nonneg _) hL)
  have hsum : Summable (fun n : ℕ => L*r^n) :=
    (summable_geometric_of_lt_one hr hr1).mul_left L
  have hsum' := summable_norm_laplace_dirichletTrivialZero χ hi
    (hs'.trans Icc_subset_Ici_self) ha
  refine (hsum'.tsum_le_tsum hpt hsum).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr1]

/-- For log-width ≤ 3/4 and support starting at ≥ 3/2, the sum of
    the norms and hence also the norm of the entire trivial sum costs ≤ 1. -/
theorem trivial_norm_le_one (χ : DirichletCharacter ℂ q)
    {h : ℝ → ℝ} {a b : ℝ} (ha : 3/2 ≤ a) (hab : a ≤ b) (hw : b-a ≤ 3/4)
    (hh : Continuous h) (hs : tsupport h ⊆ Icc a b) (hu : ∀ t, ‖h t‖ ≤ 1) :
    ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ 1 := by
  have ha₀ : 0 < a := by linarith
  have hi : Integrable h := hh.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hs : HasCompactSupport h)
  have hsum := summable_norm_laplace_dirichletTrivialZero χ hi
    (subset_closure.trans (hs.trans Icc_subset_Ici_self)) ha₀
  refine (norm_tsum_le_tsum_norm hsum).trans ((trivial_abs_le χ ha₀ hab hh hs hu).trans ?_)
  have he : Real.exp (-2*a) ≤ 1/4 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (2*a)]
  rw [← div_eq_mul_inv, div_le_one (by linarith)]
  linarith

/-- Cost of the two zero series combined, with no pole term or approximation
    error. Only the actual transform on the critical line needs a majorant. -/
theorem zero_series_le (hχ : χ.IsPrimitive)
    {h : ℝ → ℝ} {a b : ℝ} (ha : 3/2 ≤ a) (hab : a ≤ b) (hw : b-a ≤ 3/4)
    (hh : Continuous h) (hs : tsupport h ⊆ Icc a b) (hu : ∀ t, ‖h t‖ ≤ 1)
    {shape : ℝ → ℝ} {A C : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖laplaceTransform h z‖ ≤ A * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C) :
    ‖∑' z, dirichletCriticalZeroTerm χ (laplaceTransform h) z‖ +
      ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ A * C + 1 := add_le_add (norm_tsum_le_of_shape (shape := shape) (W := laplaceTransform h) hχ hA hW hfin)
    (trivial_norm_le_one χ ha hab hw hh hs hu)

def tri (u v δ : ℝ) := difference v δ u δ

lemma tri_continuous {δ : ℝ} (u v : ℝ) (hδ : 0 < δ) : Continuous (tri u v δ) :=
  continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := v) (c₀ := u) hδ hδ t).continuousAt

lemma tri_support {u v δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) :
    tsupport (tri u v δ) ⊆ Icc (u-δ) (v+δ) :=
  difference_tsupport (c := v) (c₀ := u) hδ hδ
    (le_min (by linarith) le_rfl) (max_le le_rfl (by linarith))

lemma tri_decay {u v δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) :
    HasLaplaceCubicDecay (tri u v δ) (u-δ) (v+δ) :=
  laplace_difference_cubic_decay (c := v) (c₀ := u) hδ hδ
    (le_min (by linarith) le_rfl) (max_le le_rfl (by linarith))

lemma tri_transform {u v δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    laplaceTransform (tri u v δ) z =
      (Complex.exp ((v : ℂ)*z) - Complex.exp ((u : ℂ)*z)) * mellin δ z / z := by
  change laplace (difference v δ u δ) z = _
  rw [laplace_difference hδ hδ hz, sub_mul]

/-- Explicit formula for an arbitrary triangular log window. The trivial
    zero allowance depends on its actual support width, not log X. -/
theorem tri_mangoldt_le (hχ : χ.IsPrimitive)
    {u v δ : ℝ} (huv : u ≤ v) (hδ : 0 < δ) (ha : 3/2 ≤ u-δ)
    (hw : v-u + 2*δ ≤ 3/4)
    {shape : ℝ → ℝ} {A C : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖(Complex.exp ((v : ℂ)*z) - Complex.exp ((u : ℂ)*z)) * mellin δ z / z‖ ≤
        A * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C) :
    ‖mangoldtSum χ (tri u v δ) -
      (if q = 1 then laplaceTransform (tri u v δ) 1 else 0)‖ ≤ A * C + 1 := by
  have hc := tri_continuous u v hδ
  have hs := tri_support huv hδ
  have hab : u-δ ≤ v+δ := by linarith
  have ht := trivial_norm_le_one χ ha hab (by linarith) hc hs
    (norm_difference_le_one (c := v) (c₀ := u) hδ hδ)
  refine mangoldt_sub_main_le (shape := shape) hχ hc hs hab (tri_decay huv hδ)
    (by linarith) hA ?_ hfin ht
  intro z hz
  rw [tri_transform hδ (by intro h; norm_num [h] at hz : z ≠ 0)]
  exact hW z hz

def thirds (X δ : ℝ) := tri (Real.log (X/3)) (Real.log (2*X/3)) δ

theorem thirds_bounds {X δ : ℝ} (hX : 128 ≤ X) (hδ : δ ≤ 1/40) :
    Real.log (X/3) ≤ Real.log (2*X/3) ∧
    3/2 ≤ Real.log (X/3)-δ ∧ Real.log (2*X/3) - Real.log (X/3) + 2*δ ≤ 3/4 := by
  have hx : 0 < X/3 := by linarith
  have he : Real.log (2*X/3) = Real.log 2 + Real.log (X/3) := by
    rw [show 2*X/3 = 2*(X/3) by ring, Real.log_mul (by norm_num) hx.ne']
  have h8 := Real.log_le_log (show (0 : ℝ) < 2^3 by norm_num)
    (show (2 : ℝ)^3 ≤ X/3 by linarith)
  rw [Real.log_pow] at h8
  push_cast at h8
  exact ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_gt_d9],
    by linarith [Real.log_two_lt_d9]⟩

theorem thirds_mangoldt_le (hχ : χ.IsPrimitive) {X δ : ℝ}
    (hX : 128 ≤ X) (hδ : 0 < δ) (hd : δ ≤ 1/40)
    {shape : ℝ → ℝ} {C : ℝ}
    (hW : ∀ z : ℂ, z.re = 1/2 →
      ‖(((2*X/3 : ℝ) : ℂ)^z - ((X/3 : ℝ) : ℂ)^z) * mellin δ z / z‖ ≤
        Real.sqrt X * shape |z.im|)
    (hfin : ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
      (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C) :
    ‖mangoldtSum χ (thirds X δ) -
      (if q = 1 then laplaceTransform (thirds X δ) 1 else 0)‖ ≤ Real.sqrt X * C + 1 := by
  obtain ⟨huv, ha, hw⟩ := thirds_bounds hX hd
  refine tri_mangoldt_le (shape := shape) hχ huv hδ ha hw (Real.sqrt_nonneg X) ?_ hfin
  intro z hz
  have hp (x : ℝ) (hx : 0 < x) :
      Complex.exp ((Real.log x : ℂ)*z) = (x : ℂ)^z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
  rw [hp _ (by linarith : 0 < 2*X/3), hp _ (by linarith : 0 < X/3)]
  exact hW z hz

end CentralRamp.ZeroBridge
end

end

section

/-! Pointwise bounds for the Mellin transform of a difference of log-tents. -/
noncomputable section
namespace CentralRamp.Spectrum

open GoldbachR581 GoldbachR581.Triangular
open Conjectures.Goldbach.GmUnsmoothPsiApAux (sinh_div_sq_le)
open Conjectures.Goldbach.GmDirichletZeroCountAux.DirichletCircleMajorant (cos_taylor_bounds)

set_option maxHeartbeats 1200000 in
def small (v : ℝ) : ℝ :=
  0.0572 + 0.22655*v - 0.009066*v^2 + 0.0001454*v^3

set_option maxHeartbeats 1200000 in
def middle (d v : ℝ) : ℝ :=
  (1+d^2/32)/4 + v - d^2*v^2/12 + d^4*v^3/360

set_option maxHeartbeats 1200000 in
def tail (d : ℝ) : ℝ :=
  4*(1+d^2/8)/d^2

set_option maxHeartbeats 1200000 in
private lemma cos_abs_mul (a t : ℝ) : Real.cos (a * |t|) = Real.cos (a*t) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [abs_of_nonpos ht, mul_neg, Real.cos_neg]

set_option maxHeartbeats 1200000 in
private lemma exp_sub_sq (x y : ℝ) (z : ℂ) :
    ‖Complex.exp ((x : ℂ)*z) - Complex.exp ((y : ℂ)*z)‖^2 =
      Real.exp (x*z.re)^2 + Real.exp (y*z.re)^2 -
        2*Real.exp (x*z.re)*Real.exp (y*z.re)*Real.cos ((x-y)*z.im) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_mul x y, Real.cos_sub]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_re, Complex.exp_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  linear_combination
    Real.exp (x*z.re)^2 * Real.sin_sq_add_cos_sq (x*z.im) +
    Real.exp (y*z.re)^2 * Real.sin_sq_add_cos_sq (y*z.im)

set_option maxHeartbeats 1200000 in
private lemma re_half_sq {z : ℂ} (hz : z.re = 1/2) :
    ‖z‖^2 = |z.im|^2 + 1/4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz, sq_abs]
  ring

set_option maxHeartbeats 1200000 in
private lemma exp_log_half {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log x*(1/2)) = Real.sqrt x := by
  rw [← Real.rpow_def_of_pos hx, Real.sqrt_eq_rpow]

set_option maxHeartbeats 1200000 in
def amplitude (t : ℝ) : ℝ :=
  1 - (2 * Real.sqrt 2 / 3) * Real.cos (Real.log 2 * t)

set_option maxHeartbeats 1200000 in
private lemma endpoint_sq {X : ℝ} (hX : 0 < X) {z : ℂ} (hz : z.re = 1/2) :
    ‖Complex.exp ((Real.log (2*X/3) : ℂ)*z) -
        Complex.exp ((Real.log (X/3) : ℂ)*z)‖^2 = X * amplitude |z.im| := by
  have h : 0 < X/3 := by positivity
  have hl : Real.log (2*X/3) - Real.log (X/3) = Real.log 2 := by
    rw [show 2*X/3 = 2*(X/3) by ring, Real.log_mul (by norm_num) h.ne', add_sub_cancel_right]
  rw [exp_sub_sq, hz, hl, exp_log_half (by positivity), exp_log_half h,
    Real.sq_sqrt (by positivity), Real.sq_sqrt h.le, show 2*X/3 = 2*(X/3) by ring,
    Real.sqrt_mul (by norm_num), amplitude, cos_abs_mul]
  linear_combination -2 * Real.sqrt 2 * Real.cos (Real.log 2 * z.im) * Real.sq_sqrt h.le

set_option maxHeartbeats 1200000 in
private lemma coeff_bounds :
    0.942809 ≤ 2 * Real.sqrt 2 / 3 ∧ 2 * Real.sqrt 2 / 3 ≤ 0.942810 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor <;> nlinarith

set_option maxHeartbeats 1200000 in
lemma amplitude_cap (t : ℝ) : amplitude t ≤ 1.394^2 := by
  unfold amplitude
  have h := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.log 2*t))
    (show 0 ≤ 2 * Real.sqrt 2 / 3 by positivity)
  linarith only [h, coeff_bounds.2]

set_option maxHeartbeats 1200000 in
lemma amplitude_small {t : ℝ} (ht : 0 ≤ t) : amplitude t ≤ small (t^2) := by
  let k := 2 * Real.sqrt 2 / 3
  have hk : 0 ≤ k := by unfold k; positivity
  have h₁ : 0.942809 ≤ k := coeff_bounds.1
  have h₂ : k ≤ 0.942810 := coeff_bounds.2
  have hl : 0.693147 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hu : Real.log 2 ≤ 0.693148 := by linarith [Real.log_two_lt_d9]
  have hp : 0 ≤ Real.log 2 := by linarith
  have c₀ : 1 - k ≤ 0.0572 := by linarith
  have c₂ : k * Real.log 2 ^ 2 / 2 ≤ 0.22655 := by
    calc
      _ ≤ (0.942810:ℝ) * 0.693148 ^ 2 / 2 := by gcongr
      _ ≤ _ := by norm_num
  have c₄ : 0.009066 ≤ k * Real.log 2 ^ 4 / 24 := by
    calc
      _ ≤ (0.942809:ℝ) * 0.693147 ^ 4 / 24 := by norm_num
      _ ≤ _ := by gcongr
  have c₆ : k * Real.log 2 ^ 6 / 720 ≤ 0.0001454 := by
    calc
      _ ≤ (0.942810:ℝ) * 0.693148 ^ 6 / 720 := by gcongr
      _ ≤ _ := by norm_num
  have hc := mul_le_mul_of_nonneg_left (cos_taylor_bounds (mul_nonneg hp ht)).1 hk
  change 1 - k * Real.cos (Real.log 2 * t) ≤ _
  unfold small
  linear_combination hc + c₀ + t^2*c₂ + t^4*c₄ + t^6*c₆

set_option maxHeartbeats 1200000 in
lemma mellin_norm_eq {d : ℝ} (hd : 0 < d) {z : ℂ} (hz : z.re = 1/2) :
    ‖mellin d z‖ * (|z.im|^2 + 1/4) =
      ((Real.exp (d/4) - Real.exp (-(d/4)))^2 +
        2 * (1 - Real.cos (d * |z.im|))) / d^2 := by
  have hp : 0 < |z.im|^2 + 1/4 := by positivity
  have he : Real.exp (d/4) * Real.exp (-(d/4)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold GoldbachR581.Triangular.mellin
  rw [norm_pow, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le,
    div_pow, mul_pow, exp_sub_sq, re_half_sq hz, hz, cos_abs_mul,
    show d/2*(1/2) = d/4 by ring, show -(d/2)*(1/2) = -(d/4) by ring,
    show d/2 - -(d/2) = d by ring]
  field_simp
  linear_combination (2 - 2 * Real.cos (d*z.im)) * he

set_option maxHeartbeats 1200000 in
lemma mellin_bounds {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/2) {z : ℂ} (hz : z.re = 1/2) :
    ‖mellin d z‖ * (|z.im|^2 + 1/4) ≤ middle d (|z.im|^2) ∧
    ‖mellin d z‖ * (|z.im|^2 + 1/4) ≤ tail d := by
  have he := sinh_div_sq_le (show 0 < d/4 by positivity) (by linarith)
  rw [div_pow, div_le_iff₀ (by positivity)] at he
  rw [mellin_norm_eq hd hz, middle, tail]
  constructor
  · rw [div_le_iff₀ (by positivity)]
    have hc := (cos_taylor_bounds (mul_nonneg hd.le (abs_nonneg z.im))).1
    linear_combination he + 2 * hc
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hc := Real.neg_one_le_cos (d * |z.im|)
    have hs : d^2 ≤ 1/4 := by nlinarith
    have h₄ : d^2 * d^2 ≤ d^2 * (1/4) := mul_le_mul_of_nonneg_left hs (sq_nonneg d)
    nlinarith only [he, hc, h₄, sq_nonneg d]

set_option maxHeartbeats 1200000 in
/-- A pointwise spectral estimate from any nonnegative rational majorant.
The two inputs are the squared endpoint amplitude and the scaled Mellin norm. -/
theorem norm_of_bounds {X d : ℝ} (hX : 0 < X) (hd : 0 < d)
    {z : ℂ} (hz : z.re = 1/2) {P A B : ℝ} (hP : 0 ≤ P)
    (hA : amplitude |z.im| ≤ A)
    (hB : ‖mellin d z‖ * (|z.im|^2 + 1/4) ≤ B)
    (hpoly : A * B^2 ≤ (|z.im|^2 + 1/4)^3 * P^2) :
    ‖laplaceTransform (difference (Real.log (2*X/3)) d (Real.log (X/3)) d) z‖ ≤
      Real.sqrt X * P := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hz
    norm_num at hz
  have hu : 0 < |z.im|^2 + 1/4 := by positivity
  have h₁ := (endpoint_sq hX hz).le.trans (mul_le_mul_of_nonneg_left hA hX.le)
  have h₂ := pow_le_pow_left₀ (by positivity) hB 2
  have h₃ := mul_le_mul h₁ h₂ (sq_nonneg _) ((sq_nonneg _).trans h₁)
  rw [mul_assoc X A] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left hpoly hX.le)
  change ‖laplace (difference (Real.log (2*X/3)) d (Real.log (X/3)) d) z‖ ≤ _
  rw [laplace_difference hd hd hz0, ← sub_mul, norm_div, norm_mul,
    div_le_iff₀ (norm_pos_iff.mpr hz0)]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hu 2)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hX.le, re_half_sq hz]
  linear_combination h₄

set_option maxHeartbeats 1200000 in
/-- Split at two squared ordinates. All three inputs are polynomial inequalities
after clearing the denominator of P. -/
theorem norm_of_polynomials {X d a b : ℝ} (hX : 0 < X) (hd : 0 < d) (hu : d ≤ 1/2)
    {P : ℝ → ℝ} (hp : ∀ v, 0 ≤ v → 0 ≤ P v)
    (hl : ∀ v, 0 ≤ v → v ≤ a → small v * middle d v ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (hm : ∀ v, a ≤ v → v ≤ b → 1.394^2 * middle d v ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (ht : ∀ v, b ≤ v → 1.394^2 * tail d ^ 2 ≤ (v+1/4)^3 * P v ^ 2)
    (z : ℂ) (hz : z.re = 1/2) :
    ‖laplaceTransform (difference (Real.log (2*X/3)) d (Real.log (X/3)) d) z‖ ≤
      Real.sqrt X * P (|z.im|^2) := by
  have h := mellin_bounds hd hu hz
  have hP := hp _ (sq_nonneg |z.im|)
  rcases le_total (|z.im|^2) a with h₁ | h₁
  · exact norm_of_bounds hX hd hz hP (amplitude_small (abs_nonneg _)) h.1
      (hl _ (sq_nonneg _) h₁)
  rcases le_total (|z.im|^2) b with h₂ | h₂
  · exact norm_of_bounds hX hd hz hP (amplitude_cap _) h.1 (hm _ h₁ h₂)
  · exact norm_of_bounds hX hd hz hP (amplitude_cap _) h.2 (ht _ h₂)

end CentralRamp.Spectrum
end

end

section

/-!
Three real poles at a = 11/2, 75/2, 425/2.  Here v is the squared ordinate.
On a finite interval [l,r], write v=l*x+r*y with nonnegative x,y summing
to one. Homogenize with w=x+y. Each of the resulting binary forms has
nonnegative coefficients. The last unbounded interval only needs a shift.
-/
noncomputable section
namespace CentralRamp.Spectrum

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
def shape (v : ℝ) : ℝ :=
  2.530 * ((11/2) / ((11/2)^2+v)) +
  1.423 * ((75/2) / ((75/2)^2+v)) +
  2.003 * ((425/2) / ((425/2)^2+v))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shape_nonneg (v : ℝ) (hv : 0 ≤ v) : 0 ≤ shape v := by
  unfold shape
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def den (v w : ℝ) : ℝ :=
  ((11/2)^2*w+v) * ((75/2)^2*w+v) * ((425/2)^2*w+v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def num (v w : ℝ) : ℝ :=
  2.530 * (11/2) * ((75/2)^2*w+v) * ((425/2)^2*w+v) +
  1.423 * (75/2) * ((11/2)^2*w+v) * ((425/2)^2*w+v) +
  2.003 * (425/2) * ((11/2)^2*w+v) * ((75/2)^2*w+v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem clear_den {v C : ℝ} (hv : 0 ≤ v)
    (h : 0 ≤ (v+1/4)^3 * num v 1 ^ 2 - C * den v 1 ^ 2) :
    C ≤ (v+1/4)^3 * shape v ^ 2 := by
  have hd : 0 < den v 1 := by unfold den; positivity
  have he : shape v * den v 1 = num v 1 := by
    simp only [den, num, shape, mul_one]
    field_simp
  apply le_of_mul_le_mul_right _ (pow_pos hd 2)
  rw [mul_assoc, ← mul_pow, he]
  exact sub_nonneg.mp h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem segment {f : ℝ → ℝ → ℝ} {l r v : ℝ}
    (hl : l ≤ v) (hr : v ≤ r) (hlr : l < r)
    (h : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ f (l*x+r*y) (x+y)) :
    0 ≤ f v 1 := by
  have hd := sub_pos.mpr hlr
  have h₁ : l*((r-v)/(r-l))+r*((v-l)/(r-l)) = v := by field_simp; ring
  have h₂ : (r-v)/(r-l)+(v-l)/(r-l) = 1 := by field_simp; ring
  have ht := h _ _ (div_nonneg (sub_nonneg.mpr hr) hd.le)
    (div_nonneg (sub_nonneg.mpr hl) hd.le)
  rwa [h₁, h₂] at ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def mH (v w : ℝ) : ℝ :=
  (1+(1/200)^2/32)/4*w^3 + v*w^2 - (1/200)^2*v^2*w/12 + (1/200)^4*v^3/360

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def gapLow (v w : ℝ) : ℝ :=
  (v+w/4)^3 * num v w ^ 2 * w^8 -
    (0.0572*w^3 + 0.22655*v*w^2 - 0.009066*v^2*w + 0.0001454*v^3) *
      mH v w ^ 2 * den v w ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def gapMiddle (v w : ℝ) : ℝ :=
  (v+w/4)^3 * num v w ^ 2 * w^5 - 1.394^2 * mH v w ^ 2 * den v w ^ 2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_low {v : ℝ} (hl : 0 ≤ v) (hr : v ≤ 17) :
    0 ≤ gapLow v 1 := by
  refine segment hl hr (by norm_num) ?_
  intro x y hx hy
  unfold gapLow mH num den
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_first {v : ℝ} (hl : 17 ≤ v) (hr : v ≤ 3000) :
    0 ≤ gapMiddle v 1 := by
  refine segment hl hr (by norm_num) ?_
  intro x y hx hy
  unfold gapMiddle mH num den
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_second {v : ℝ} (hl : 3000 ≤ v) (hr : v ≤ 160000) :
    0 ≤ gapMiddle v 1 := by
  refine segment hl hr (by norm_num) ?_
  intro x y hx hy
  unfold gapMiddle mH num den
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check_third {v : ℝ} (hl : 160000 ≤ v) (hr : v ≤ 414400) :
    0 ≤ gapMiddle v 1 := by
  refine segment hl hr (by norm_num) ?_
  intro x y hx hy
  unfold gapMiddle mH num den
  ring_nf
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shape_low (v : ℝ) (hl : 0 ≤ v) (hr : v ≤ 17) :
    (0.0572 + 0.22655*v - 0.009066*v^2 + 0.0001454*v^3) *
      ((1+(1/200)^2/32)/4 + v - (1/200)^2*v^2/12 + (1/200)^4*v^3/360)^2 ≤
      (v+1/4)^3 * shape v ^ 2 := by
  apply clear_den hl
  simpa only [gapLow, mH, one_pow, mul_one] using check_low hl hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shape_middle (v : ℝ) (hl : 17 ≤ v) (hr : v ≤ 414400) :
    1.394^2 * ((1+(1/200)^2/32)/4 + v - (1/200)^2*v^2/12 + (1/200)^4*v^3/360)^2 ≤
      (v+1/4)^3 * shape v ^ 2 := by
  apply clear_den (by linarith)
  have h : 0 ≤ gapMiddle v 1 := by
    rcases le_total v 3000 with h | h
    · exact check_first hl h
    rcases le_total v 160000 with h' | h'
    · exact check_second h h'
    · exact check_third h' hr
  simpa only [gapMiddle, mH, one_pow, mul_one] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem shape_tail (v : ℝ) (hl : 414400 ≤ v) :
    1.394^2 * (4*(1+(1/200)^2/8)/(1/200)^2)^2 ≤ (v+1/4)^3 * shape v ^ 2 := by
  apply clear_den (by linarith)
  obtain ⟨x, hx, rfl⟩ := exists_nonneg_add_of_le hl
  unfold num den
  ring_nf
  positivity

end CentralRamp.Spectrum
end

end

section

noncomputable section
namespace CentralRamp.Spectrum
open GoldbachR581 GoldbachR581.Triangular CentralRamp.ZeroBridge

set_option maxHeartbeats 400000 in
theorem cpow_of_norm {X d : ℝ} (hX : 0 < X) (hd : 0 < d)
    {z : ℂ} (hz : z.re = 1/2) {B : ℝ}
    (hw : ‖laplaceTransform (thirds X d) z‖ ≤ B) :
    ‖(((2*X/3 : ℝ) : ℂ)^z - ((X/3 : ℝ) : ℂ)^z) * GoldbachR581.Triangular.mellin d z / z‖ ≤ B := by
  have hp (x : ℝ) (hx : 0 < x) : Complex.exp ((Real.log x : ℂ)*z) = (x : ℂ)^z := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le]
  rw [thirds, tri_transform hd (by intro e; norm_num [e] at hz : z ≠ 0),
    hp _ (by positivity), hp _ (by positivity)] at hw
  exact hw

set_option maxHeartbeats 400000 in
theorem norm_shape {X : ℝ} (hX : 0 < X) (z : ℂ) (hz : z.re = 1/2) :
    ‖laplaceTransform (thirds X (1/200)) z‖ ≤ Real.sqrt X * shape (|z.im|^2) := by
  unfold thirds tri
  refine norm_of_polynomials (d := 1/200) (a := 17) (b := 414400) (P := shape)
    hX (by norm_num) (by norm_num) shape_nonneg ?_ ?_ ?_ z hz
  · unfold small middle
    exact shape_low
  · unfold middle
    exact shape_middle
  · unfold CentralRamp.Spectrum.tail
    exact shape_tail

set_option maxHeartbeats 400000 in
theorem norm_shape_cpow {X : ℝ} (hX : 0 < X) (z : ℂ) (hz : z.re = 1/2) :
    ‖(((2*X/3 : ℝ) : ℂ)^z - ((X/3 : ℝ) : ℂ)^z) * GoldbachR581.Triangular.mellin (1/200) z / z‖ ≤
      Real.sqrt X * shape (|z.im|^2) :=
  cpow_of_norm (d := 1/200) hX (by norm_num) hz (norm_shape hX z hz)

set_option maxHeartbeats 400000 in
/-- The common pole at one cannot decrease the short-window main term. -/
theorem thirds_at_one {X d : ℝ} (hX : 0 < X) (hd : 0 < d) :
    laplaceTransform (thirds X d) 1 =
      ((X/3 * ((Real.exp (d/2) - Real.exp (-(d/2))) / d)^2 : ℝ) : ℂ) := by
  rw [thirds, tri_transform hd one_ne_zero, mul_one, mul_one, div_one]
  unfold GoldbachR581.Triangular.mellin
  simp only [mul_one, ← Complex.ofReal_exp, Real.exp_log (by positivity : 0 < 2*X/3),
    Real.exp_log (by positivity : 0 < X/3)]
  push_cast
  ring

set_option maxHeartbeats 400000 in
theorem thirds_main_le {X d : ℝ} (hX : 0 < X) (hd : 0 < d) :
    X/3 ≤ (laplaceTransform (thirds X d) 1).re := by
  have h := Conjectures.Goldbach.GmUnsmoothPsiApAux.sinh_div_sq_ge_one
    (show 0 < d/2 by positivity)
  rw [show 2*(d/2) = d by ring] at h
  rw [thirds_at_one hX hd, Complex.ofReal_re]
  exact le_mul_of_one_le_right (by positivity) h

set_option maxHeartbeats 400000 in
theorem thirds_at_one_im {X d : ℝ} (hX : 0 < X) (hd : 0 < d) :
    (laplaceTransform (thirds X d) 1).im = 0 := by
  rw [thirds_at_one hX hd, Complex.ofReal_im]

set_option maxHeartbeats 400000 in
theorem thirds_real_main {X d : ℝ} (hX : 0 < X) (hd : 0 < d) :
    ∃ M : ℝ, X/3 ≤ M ∧ laplaceTransform (thirds X d) 1 = (M : ℂ) := by
  refine ⟨_, thirds_main_le hX hd, ?_⟩
  rw [thirds_at_one hX hd, Complex.ofReal_re]

set_option maxHeartbeats 400000 in
theorem thirds_main_upper {X d : ℝ} (hX : 0 < X) (hd : 0 < d) (hu : d ≤ 1/4) :
    (laplaceTransform (thirds X d) 1).re ≤ X/3 * (1+d^2/8) := by
  have h := Conjectures.Goldbach.GmUnsmoothPsiApAux.sinh_div_sq_le
    (show 0 < d/2 by positivity) (by linarith)
  rw [show 2*(d/2) = d by ring, show (d/2)^2/2 = d^2/8 by ring] at h
  rw [thirds_at_one hX hd, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_left h (by positivity)

end CentralRamp.Spectrum
end

end
