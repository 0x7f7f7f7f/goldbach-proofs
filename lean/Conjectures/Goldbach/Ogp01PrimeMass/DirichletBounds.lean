import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleCore
-- SPDX-License-Identifier: Apache-2.0

/-!
# A one-sided Dirichlet kernel and its integral majorant

Adapted under Apache-2.0 from WaringCircleMinorArcsAux and
WaringCircleMinorArcsDirichlet in the Goldbach project's
Wooley1992WaringProblemGkLogLogBound at 80eb871e1024ac20ca4a76c2c7708bd8177bc7b1.
Only the distance function and kernel estimates enter the heat sum. The
additive character and its properties come from WaringCircleCore.
-/

namespace Ogp01PrimeMassProof.DirichletBounds

open scoped BigOperators
open MeasureTheory Finset
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly

-- WaringCircleMinorArcsAux
/-- Distance from a real number `x` to the nearest integer: `‖x‖ = |x - round x|`. -/
noncomputable def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

theorem distToInt_le_abs_sub_int (x : ℝ) (n : ℤ) : distToInt x ≤ |x - (n : ℝ)| := by
  by_cases h : n = round x
  · rw [h]; rfl
  · have h1 : (1 : ℝ) ≤ |((round x : ℤ) - n : ℝ)| := by
      have hne : round x - n ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have := Int.one_le_abs hne
      exact_mod_cast this
    have htri : |((round x : ℤ) - n : ℝ)| ≤ |x - (round x : ℝ)| + |x - (n : ℝ)| := by
      have heq : ((round x : ℤ) - n : ℝ) = (x - (n : ℝ)) - (x - (round x : ℝ)) := by ring
      rw [heq]
      calc |(x - (n : ℝ)) - (x - (round x : ℝ))|
          ≤ |x - (n : ℝ)| + |x - (round x : ℝ)| := abs_sub _ _
        _ = |x - (round x : ℝ)| + |x - (n : ℝ)| := add_comm _ _
    have hhalf : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
    dsimp only [distToInt]
    linarith

theorem distToInt_le_abs (x : ℝ) : distToInt x ≤ |x| := by
  simpa using distToInt_le_abs_sub_int x 0

theorem distToInt_eq_abs_of_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  apply le_antisymm (distToInt_le_abs x)
  set n : ℤ := round x
  by_cases hn : n = 0
  · simp [distToInt, n, hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have htri : |(n : ℝ)| - |x| ≤ |x - (n : ℝ)| := by
      have hsub := abs_sub_abs_le_abs_sub (n : ℝ) x
      rw [abs_sub_comm] at hsub
      exact hsub
    have : |x| ≤ |x - (n : ℝ)| := by linarith
    exact this

theorem distToInt_neg (x : ℝ) : distToInt (-x) = distToInt x := by
  apply le_antisymm
  · calc distToInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distToInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distToInt x := abs_neg _
  · calc distToInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distToInt_le_abs_sub_int x (-round (-x))
      _ = |-(-x - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distToInt (-x) := abs_neg _

theorem distToInt_add_int (x : ℝ) (m : ℤ) : distToInt (x + (m : ℝ)) = distToInt x := by
  apply le_antisymm
  · calc distToInt (x + (m : ℝ))
        ≤ |(x + (m : ℝ)) - ((round x + m : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int (x + (m : ℝ)) (round x + m)
      _ = |x - (round x : ℝ)| := by push_cast; ring_nf
      _ = distToInt x := rfl
  · calc distToInt x
        ≤ |x - ((round (x + (m : ℝ)) - m : ℤ) : ℝ)| :=
          distToInt_le_abs_sub_int x (round (x + (m : ℝ)) - m)
      _ = |(x + (m : ℝ)) - (round (x + (m : ℝ)) : ℝ)| := by push_cast; ring_nf
      _ = distToInt (x + (m : ℝ)) := rfl

theorem distToInt_add_le (x y : ℝ) : distToInt (x + y) ≤ distToInt x + distToInt y := by
  calc distToInt (x + y)
      ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
        distToInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
    _ = distToInt x + distToInt y := rfl

-- WaringCircleMinorArcsDirichlet
/-- The one-sided Dirichlet kernel `D_U(θ) = ∑_{m=1}^U e(-θ m)`. -/
noncomputable def dirichletKernel (U : ℕ) (θ : ℝ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ)))

private theorem continuous_finset_sum_c {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ : ℝ => ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem continuous_dirichletKernel (U : ℕ) : Continuous (dirichletKernel U) := by
  change Continuous (fun θ : ℝ => ∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ))))
  refine continuous_finset_sum_c _ _ (fun m _ => ?_)
  have hfun : (fun θ : ℝ => eAdd (-(θ * (m : ℝ)))) = fun θ => eAdd (θ * (-(m : ℝ))) := by
    ext θ; congr 1; ring
  rw [hfun]
  exact continuous_eAdd_mul (-(m : ℝ))

theorem norm_dirichletKernel_le_card (U : ℕ) (θ : ℝ) : ‖dirichletKernel U θ‖ ≤ (U : ℝ) := by
  unfold dirichletKernel
  calc ‖∑ m ∈ Finset.Icc 1 U, eAdd (-(θ * (m : ℝ)))‖
      ≤ ∑ m ∈ Finset.Icc 1 U, ‖eAdd (-(θ * (m : ℝ)))‖ := norm_sum_le _ _
    _ = ∑ _m ∈ Finset.Icc 1 U, (1 : ℝ) := by
        apply Finset.sum_congr rfl; intro m _; exact norm_eAdd _
    _ = (U : ℝ) := by simp

/-- Lower bound `‖e(-θ) - 1‖ ≥ 4 * distToInt θ`. -/
theorem four_mul_distToInt_le_norm_eAdd_neg_sub_one (θ : ℝ) :
    4 * distToInt θ ≤ ‖eAdd (-θ) - 1‖ := by
  set n : ℤ := round θ
  set δ : ℝ := θ - (n : ℝ)
  have hδ_abs : |δ| = distToInt θ := rfl
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round θ
  have heq : eAdd (-θ) = eAdd (-δ) := by
    have h1 : -θ = -δ + ((-n : ℤ) : ℝ) := by dsimp only [δ]; push_cast; ring
    rw [h1, eAdd_add_int]
  rw [heq]
  have hnorm_sq : ‖eAdd (-δ) - 1‖ ^ 2 = (2 * Real.sin (Real.pi * δ)) ^ 2 := by
    unfold eAdd
    have h1 : (2 * Real.pi * Complex.I * ((-δ : ℝ) : ℂ)) = ((-2 * Real.pi * δ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    set φ : ℝ := -2 * Real.pi * δ
    have hre : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).re = Real.cos φ - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I - 1).im = Real.sin φ := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' (φ / 2)
      have h3 : 2 * (φ / 2) = φ := by ring
      rw [h3] at h2
      have h4 := Real.sin_sq_add_cos_sq (φ / 2)
      linarith
    have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
      have h2 := Real.sin_two_mul (φ / 2)
      have h3 : 2 * (φ / 2) = φ := by ring
      rwa [h3] at h2
    have hhalf : φ / 2 = -(Real.pi * δ) := by dsimp only [φ]; ring
    have hsc := Real.sin_sq_add_cos_sq (φ / 2)
    rw [hcos, hsin]
    have hsin_neg : Real.sin (φ / 2) ^ 2 = Real.sin (Real.pi * δ) ^ 2 := by
      rw [hhalf, Real.sin_neg]; ring
    nlinarith [hsin_neg]
  have hnorm_eq : ‖eAdd (-δ) - 1‖ = 2 * Real.sin (Real.pi * |δ|) := by
    have h1 := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    have hsin_abs : |Real.sin (Real.pi * δ)| = Real.sin (Real.pi * |δ|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |δ|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rcases le_total 0 δ with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have h2 : Real.pi * (-δ) = -(Real.pi * δ) := by ring
        rw [h2, Real.sin_neg]
        have h3 : Real.sin (Real.pi * δ) ≤ 0 := by
          have hnn' : 0 ≤ -Real.sin (Real.pi * δ) := by
            rw [← Real.sin_neg, ← h2]
            rwa [abs_of_nonpos hneg] at hnn
          linarith
        exact abs_of_nonpos h3
    rw [h1, hsin_abs]
  rw [hnorm_eq, ← hδ_abs]
  have hjordan : 2 / Real.pi * (Real.pi * |δ|) ≤ Real.sin (Real.pi * |δ|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp] at hjordan
  linarith

/-- Pointwise bound `‖D_U(θ)‖ ≤ 1 / (2 * distToInt θ)` whenever `distToInt θ > 0`. -/
theorem norm_dirichletKernel_le_inv_dist (U : ℕ) {θ : ℝ} (hθ : 0 < distToInt θ) :
    ‖dirichletKernel U θ‖ ≤ 1 / (2 * distToInt θ) := by
  have hgeom : (eAdd (-θ) - 1) * dirichletKernel U θ =
      eAdd (-(θ * ((U + 1 : ℕ) : ℝ))) - eAdd (-θ) := by
    unfold dirichletKernel
    induction U with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), mul_add, ih]
      have hmul : eAdd (-θ) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) =
          eAdd (-(θ * ((n + 2 : ℕ) : ℝ))) := by
        rw [← eAdd_add]; congr 1; push_cast; ring
      calc (eAdd (-θ) - 1) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) +
            (eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) - eAdd (-θ))
          = eAdd (-θ) * eAdd (-(θ * ((n + 1 : ℕ) : ℝ))) - eAdd (-θ) := by ring
        _ = eAdd (-(θ * ((n + 2 : ℕ) : ℝ))) - eAdd (-θ) := by rw [hmul]
  have hnum : ‖(eAdd (-θ) - 1) * dirichletKernel U θ‖ ≤ 2 := by
    rw [hgeom]
    calc ‖eAdd (-(θ * ((U + 1 : ℕ) : ℝ))) - eAdd (-θ)‖
        ≤ ‖eAdd (-(θ * ((U + 1 : ℕ) : ℝ)))‖ + ‖eAdd (-θ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [norm_eAdd, norm_eAdd]
      _ = 2 := by norm_num
  rw [norm_mul] at hnum
  have hden := four_mul_distToInt_le_norm_eAdd_neg_sub_one θ
  have hprod : (4 * distToInt θ) * ‖dirichletKernel U θ‖ ≤ 2 := by
    calc (4 * distToInt θ) * ‖dirichletKernel U θ‖
        ≤ ‖eAdd (-θ) - 1‖ * ‖dirichletKernel U θ‖ :=
          mul_le_mul_of_nonneg_right hden (norm_nonneg _)
      _ ≤ 2 := hnum
  rw [le_div_iff₀ (by linarith : 0 < 2 * distToInt θ)]
  linarith

/-- Majorant for `‖D_U(θ)‖` uniform over `U ≤ X`: `min X (1 / (2 * distToInt θ))`. -/
noncomputable def dirichletMajorant (X : ℕ) (θ : ℝ) : ℝ :=
  if distToInt θ = 0 then (X : ℝ) else min (X : ℝ) (1 / (2 * distToInt θ))

theorem dirichletMajorant_nonneg (X : ℕ) (θ : ℝ) : 0 ≤ dirichletMajorant X θ := by
  unfold dirichletMajorant
  split_ifs with h
  · exact Nat.cast_nonneg X
  · exact le_min (Nat.cast_nonneg X)
      (div_nonneg zero_le_one (mul_nonneg (by norm_num) (distToInt_nonneg θ)))

theorem norm_dirichletKernel_le_majorant {U X : ℕ} (hUX : U ≤ X) (θ : ℝ) :
    ‖dirichletKernel U θ‖ ≤ dirichletMajorant X θ := by
  unfold dirichletMajorant
  have hcard : ‖dirichletKernel U θ‖ ≤ (X : ℝ) :=
    (norm_dirichletKernel_le_card U θ).trans (by exact_mod_cast hUX)
  split_ifs with h
  · exact hcard
  · have hpos : 0 < distToInt θ := lt_of_le_of_ne (distToInt_nonneg θ) (Ne.symm h)
    exact le_min hcard (norm_dirichletKernel_le_inv_dist U hpos)

private theorem continuous_distToInt : Continuous distToInt := by
  rw [continuous_iff_continuousAt]
  intro x; rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 : distToInt y ≤ distToInt x + distToInt (y - x) := by
    conv_lhs => rw [show y = x + (y - x) by ring]
    exact distToInt_add_le x (y - x)
  have h2 : distToInt x ≤ distToInt y + distToInt (x - y) := by
    conv_lhs => rw [show x = y + (x - y) by ring]
    exact distToInt_add_le y (x - y)
  have h3 : distToInt (y - x) ≤ |y - x| := distToInt_le_abs _
  have h4 : distToInt (x - y) ≤ |y - x| := by
    rw [← abs_neg, neg_sub]; exact distToInt_le_abs _
  rw [abs_lt]; constructor <;> linarith

theorem intervalIntegrable_dirichletMajorant (X : ℕ) :
    IntervalIntegrable (dirichletMajorant X) volume 0 1 := by
  have hdm_meas : Measurable (dirichletMajorant X) := by
    unfold dirichletMajorant
    exact Measurable.ite (measurableSet_eq_fun continuous_distToInt.measurable measurable_const)
      measurable_const
      (measurable_const.min (measurable_const.div (measurable_const.mul continuous_distToInt.measurable)))
  refine (intervalIntegrable_const (c := (X : ℝ))).mono_fun hdm_meas.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun θ => ?_))
  have h1 : ‖dirichletMajorant X θ‖ = dirichletMajorant X θ :=
    Real.norm_of_nonneg (dirichletMajorant_nonneg X θ)
  have h2 : ‖(X : ℝ)‖ = (X : ℝ) := Real.norm_of_nonneg (Nat.cast_nonneg X)
  dsimp only
  rw [h1, h2]
  unfold dirichletMajorant
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

/-- `L¹` integral of `dirichletMajorant X` on `[0, 1]` is at most `1 + Real.log X`. -/
theorem integral_dirichletMajorant_le {X : ℕ} (hX : 1 ≤ X) :
    (∫ θ in (0 : ℝ)..1, dirichletMajorant X θ) ≤ 1 + Real.log (X : ℝ) := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  set a : ℝ := 1 / (2 * (X : ℝ))
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  have ha_le : a ≤ 1 / 2 := by
    dsimp only [a]
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let g : ℝ → ℝ := fun θ =>
    if θ ≤ a then (X : ℝ)
    else if θ ≤ 1 / 2 then 1 / (2 * θ)
    else if θ ≤ 1 - a then 1 / (2 * (1 - θ))
    else (X : ℝ)
  have hle_g : ∀ θ ∈ Set.Icc (0 : ℝ) 1, dirichletMajorant X θ ≤ g θ := by
    intro θ hθ
    have hcard : dirichletMajorant X θ ≤ (X : ℝ) := by
      unfold dirichletMajorant
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    dsimp only [g]
    split_ifs with h1 h2 h3
    · exact hcard
    · have hθ_pos : 0 < θ := by linarith
      have hdist : distToInt θ = θ := by
        rw [distToInt_eq_abs_of_le_half (by rw [abs_of_nonneg hθ.1]; exact h2),
          abs_of_nonneg hθ.1]
      unfold dirichletMajorant
      rw [hdist, ite_eq_right_iff.mpr (fun hz => (hθ_pos.ne' hz).elim)]
      exact min_le_right _ _
    · have h1θ_pos : 0 < 1 - θ := by linarith
      have hdist : distToInt θ = 1 - θ := by
        have hsub : θ = (θ - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
        rw [hsub, distToInt_add_int]
        have habs : |θ - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hθ.2]
        rw [distToInt_eq_abs_of_le_half habs, abs_of_nonpos (by linarith [hθ.2])]
        ring
      unfold dirichletMajorant
      rw [hdist, ite_eq_right_iff.mpr (fun hz => (h1θ_pos.ne' hz).elim)]
      exact min_le_right _ _
    · exact hcard
  have hg_meas : Measurable g := by
    dsimp only [g]
    refine Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.div (measurable_const.mul measurable_id)) ?_
    refine Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.div (measurable_const.mul (measurable_const.sub measurable_id)))
      measurable_const
  have hg_bd : ∀ θ, ‖g θ‖ ≤ (X : ℝ) := by
    intro θ
    dsimp only [g]
    split_ifs with h1 h2 h3
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]
    · have hpos : 0 < 2 * θ := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h2θ : 1 / (X : ℝ) ≤ 2 * θ := by
        have : a < θ := lt_of_not_ge h1
        dsimp only [a] at this
        have hmul : 1 < 2 * (X : ℝ) * θ := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (X : ℝ))).mp this
          linarith
        rw [div_le_iff₀ hX_pos]; linarith
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hX_pos).mp h2θ
      linarith
    · have hpos : 0 < 2 * (1 - θ) := by linarith
      rw [Real.norm_of_nonneg (by positivity)]
      have h2θ : 1 / (X : ℝ) ≤ 2 * (1 - θ) := by
        have : a ≤ 1 - θ := by linarith
        dsimp only [a] at this
        have hmul : 1 ≤ 2 * (X : ℝ) * (1 - θ) := by
          have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (X : ℝ))).mp this
          linarith
        rw [div_le_iff₀ hX_pos]; linarith
      rw [div_le_iff₀ hpos]
      have := (div_le_iff₀ hX_pos).mp h2θ
      linarith
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]
  have hg_int : ∀ u v : ℝ, IntervalIntegrable g volume u v := by
    intro u v
    exact (intervalIntegrable_const (c := (X : ℝ))).mono_fun hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun θ => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg X)]; exact hg_bd θ))
  have hmono : (∫ θ in (0 : ℝ)..1, dirichletMajorant X θ) ≤ ∫ θ in (0 : ℝ)..1, g θ :=
    intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_dirichletMajorant X)
      (hg_int 0 1) hle_g
  have hsplit : (∫ θ in (0 : ℝ)..1, g θ) =
      (∫ θ in (0 : ℝ)..a, g θ) + (∫ θ in a..(1 / 2 : ℝ), g θ) +
      (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) + (∫ θ in (1 - a)..1, g θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hg_int 0 a) (hg_int a (1 / 2)),
      intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 / 2)) (hg_int (1 / 2) (1 - a)),
      intervalIntegral.integral_add_adjacent_intervals (hg_int 0 (1 - a)) (hg_int (1 - a) 1)]
  have hI1 : (∫ θ in (0 : ℝ)..a, g θ) = 1 / 2 := by
    have hcongr : (∫ θ in (0 : ℝ)..a, g θ) = ∫ _θ in (0 : ℝ)..a, (X : ℝ) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le ha_pos.le] at hθ
      dsimp only [g]
      exact ite_eq_left_iff.mpr (fun hn => (hn hθ.2).elim)
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a]; field_simp [hX_pos.ne']; ring
  have hI4 : (∫ θ in (1 - a)..1, g θ) = 1 / 2 := by
    have hcongr : (∫ θ in (1 - a)..1, g θ) = ∫ _θ in (1 - a)..1, (X : ℝ) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := by linarith [hθ.1]
      have hn2 : ¬ (θ ≤ 1 / 2) := by linarith [hθ.1]
      have hn3 : ¬ (θ ≤ 1 - a) := by linarith [hθ.1]
      simp only [hn1, hn2, hn3, ite_false]
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [a]; field_simp [hX_pos.ne']; ring
  have hI2 : (∫ θ in a..(1 / 2 : ℝ), g θ) = (1 / 2) * Real.log (X : ℝ) := by
    have hcongr : (∫ θ in a..(1 / 2 : ℝ), g θ) = ∫ θ in a..(1 / 2 : ℝ), (1 / 2 : ℝ) * θ⁻¹ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le ha_le] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := not_le.mpr hθ.1
      simp only [hn1, hθ.2, ite_false, ite_true]
      have hθ0 : θ ≠ 0 := by linarith [hθ.1]
      field_simp [hθ0]
    rw [hcongr, intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    dsimp only [a]
    have hdiv : (1 / 2 : ℝ) / (1 / (2 * (X : ℝ))) = (X : ℝ) := by field_simp [hX_pos.ne']
    rw [hdiv]
  have hI3 : (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) = (1 / 2) * Real.log (X : ℝ) := by
    have hcongr : (∫ θ in (1 / 2 : ℝ)..(1 - a), g θ) =
        ∫ θ in (1 / 2 : ℝ)..(1 - a), (1 / 2 : ℝ) * (1 - θ)⁻¹ := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards with θ hθ
      rw [Set.uIoc_of_le (by linarith)] at hθ
      dsimp only [g]
      have hn1 : ¬ (θ ≤ a) := by linarith [hθ.1]
      have hn2 : ¬ (θ ≤ 1 / 2) := not_le.mpr hθ.1
      simp only [hn1, hn2, hθ.2, ite_false, ite_true]
      have h1θ0 : 1 - θ ≠ 0 := by linarith [hθ.2]
      field_simp [h1θ0]
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub : (∫ θ in (1 / 2 : ℝ)..(1 - a), (1 - θ)⁻¹) = ∫ u in a..(1 / 2 : ℝ), u⁻¹ := by
      have h1 := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u⁻¹) (1 : ℝ)
        (a := (1 / 2 : ℝ)) (b := 1 - a)
      have heq1 : (1 : ℝ) - (1 - a) = a := by ring
      have heq2 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
      rwa [heq1, heq2] at h1
    rw [hsub, integral_inv_of_pos ha_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    congr 1
    dsimp only [a]
    have hdiv : (1 / 2 : ℝ) / (1 / (2 * (X : ℝ))) = (X : ℝ) := by field_simp [hX_pos.ne']
    rw [hdiv]
  linarith

end Ogp01PrimeMassProof.DirichletBounds
