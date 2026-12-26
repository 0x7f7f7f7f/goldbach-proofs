import Conjectures.Bsd.ClosureErFoundW28Reserve.G2C1Erh.StripGrowth_2

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open ErhDzBsd.NumberTheory.Transcendence
open ErhDzBsd.NumberTheory.Transcendence.Arith
open ErhDzBsd.NumberTheory.Transcendence.Arith.CFT
open ErhDzBsd.NumberTheory.Transcendence.Arith.Thesis
open ErhDzBsd.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical BigOperators Real

namespace G2C1Beal55Split

section BoundaryAndCrudeStrip
variable (K : Type) [Field K] [NumberField K]

/-- Bound on `‖(Complex.Gamma z)⁻¹‖` for `-1/2 ≤ z.re ≤ 3/2` and `1/4 ≤ ‖1 - z‖`. -/
lemma norm_inv_Gamma_le_of_strip {z : ℂ} (h1 : -1 / 2 ≤ z.re) (h2 : z.re ≤ 3 / 2)
    (h1z : 1 / 4 ≤ ‖1 - z‖) :
    ‖(Complex.Gamma z)⁻¹‖ ≤
      (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hsin_le : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    simp [abs_mul, abs_of_pos hpi]
  by_cases hgz : Complex.Gamma z = 0
  · rw [hgz, inv_zero, norm_zero]
    have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  · have href := Complex.Gamma_mul_Gamma_one_sub z
    have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
      intro hs0
      rw [hs0, div_zero] at href
      rcases mul_eq_zero.mp href with h0 | h0
      · exact hgz h0
      · have hpos : ∀ m : ℕ, 1 - z ≠ -m := by
          intro m hm
          have hre := congrArg Complex.re hm
          simp at hre
          rcases m with _ | m
          · simp at hre
            have him := congrArg Complex.im hm
            simp at him
            have hzeq : z = 1 := Complex.ext (by simp; linarith) (by simp; exact him)
            rw [hzeq, sub_self, norm_zero] at h1z
            norm_num at h1z
          · push_cast at hre; linarith
        exact Complex.Gamma_ne_zero hpos h0
    have hinv_eq : (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
      have h1' : Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi) = 1 := by
        calc
          Complex.Gamma z * (Complex.Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi)
            = (Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin (Real.pi * z) / Real.pi := by ring
          _ = (Real.pi / Complex.sin (Real.pi * z)) * Complex.sin (Real.pi * z) / Real.pi := by rw [href]
          _ = 1 := by field_simp [hsin_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      exact inv_eq_of_mul_eq_one_right h1'
    rw [hinv_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
    have hG_le : ‖Complex.Gamma (1 - z)‖ ≤ 4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) := by
      by_cases hre : z.re ≤ 1 / 2
      · have hle := norm_Gamma_le_on_strip (a := 1 / 4) (b := 3 / 2) (by norm_num) (by norm_num)
          (w := 1 - z) (by simp; linarith) (by simp; linarith)
        have : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
        have : 0 < Real.Gamma (3 / 2) := Real.Gamma_pos_of_pos (by norm_num)
        linarith
      · have hre' : 1 / 2 < z.re := lt_of_not_ge hre
        have h1z_ne : 1 - z ≠ 0 := norm_pos_iff.mp (by linarith)
        have hshift : Complex.Gamma (2 - z) = (1 - z) * Complex.Gamma (1 - z) := by
          rw [show (2 : ℂ) - z = (1 - z) + 1 by ring, Complex.Gamma_add_one _ h1z_ne]
        have hnorm_eq : ‖Complex.Gamma (1 - z)‖ = ‖Complex.Gamma (2 - z)‖ / ‖1 - z‖ := by
          rw [hshift, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr h1z_ne)]
        rw [hnorm_eq]
        have h2le := norm_Gamma_le_on_strip (a := 1 / 4) (b := 3 / 2) (by norm_num) (by norm_num)
          (w := 2 - z) (by simp; linarith) (by simp; linarith)
        calc
          ‖Complex.Gamma (2 - z)‖ / ‖1 - z‖
            ≤ (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / (1 / 4) :=
              div_le_div₀ (by positivity) h2le (by norm_num) h1z
          _ = 4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) := by ring
    calc
      ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (Real.pi * z)‖ / Real.pi
        ≤ (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2))) * Real.exp (Real.pi * |z.im|) / Real.pi := by
          gcongr
      _ = (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) * Real.exp (Real.pi * |z.im|) := by
          ring

/-- Exponential bound on `‖(1 : Hecke K).invArch z‖` on `-1/2 ≤ z.re ≤ 3/2` away from `z = 1`. -/
lemma norm_invArch_strip_bound :
    ∃ C > 0, ∃ A > 0, ∀ z : ℂ, -1 / 2 ≤ z.re → z.re ≤ 3 / 2 → 1 / 2 ≤ ‖1 - z‖ →
      ‖(1 : Hecke K).invArch z‖ ≤ C * Real.exp (A * |z.im|) := by
  let M₀ : ℝ := max 1 (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi)
  let Cw : ℝ := (2 * Real.pi) ^ (3 / 2 : ℝ) * M₀
  have hM₀ : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCw : 0 < Cw := by positivity
  refine ⟨Cw ^ Fintype.card (InfinitePlace K), by positivity,
    (Fintype.card (InfinitePlace K) : ℝ) * Real.pi + 1, by positivity, fun z h1 h2 h1z => ?_⟩
  unfold Hecke.invArch
  rw [norm_prod]
  have heach : ∀ w : InfinitePlace K,
      ‖((1 : Hecke K).gammaFactor w z)⁻¹‖ ≤ Cw * Real.exp (Real.pi * |z.im|) := by
    intro w
    by_cases hw : w.IsReal
    · simp only [Hecke.gammaFactor, hw, ite_true, Hecke.parityBit_one, Nat.cast_zero, add_zero,
        Complex.Gammaℝ_def, mul_inv, norm_mul]
      have hpi_inv : ‖((Real.pi : ℂ) ^ (-z / 2))⁻¹‖ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by
        rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, ← Real.rpow_neg Real.pi_pos.le]
        have hexp : -(-z / 2).re ≤ 3 / 2 := by simp; linarith
        calc
          Real.pi ^ (-(-z / 2).re) ≤ Real.pi ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hexp
          _ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow Real.pi_pos.le (by linarith [Real.pi_pos]) (by norm_num)
      have h1z2 : 1 / 4 ≤ ‖1 - z / 2‖ := by
        have hre := Complex.re_le_norm (1 - z / 2)
        simp at hre
        linarith
      have hG := norm_inv_Gamma_le_of_strip (z := z / 2) (by simp; linarith) (by simp; linarith) h1z2
      have him2 : |(z / 2).im| ≤ |z.im| := by
        have h : (z / 2).im = z.im / 2 := by simp
        rw [h, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_nonneg z.im]
      have hG' : ‖(Complex.Gamma (z / 2))⁻¹‖ ≤ M₀ * Real.exp (Real.pi * |z.im|) := by
        calc
          ‖(Complex.Gamma (z / 2))⁻¹‖
            ≤ (4 * (Real.Gamma (1 / 4) + Real.Gamma (3 / 2)) / Real.pi) *
                Real.exp (Real.pi * |(z / 2).im|) := hG
          _ ≤ M₀ * Real.exp (Real.pi * |z.im|) := by
              gcongr
              exact le_max_right _ _
      calc
        ‖((Real.pi : ℂ) ^ (-z / 2))⁻¹‖ * ‖(Complex.Gamma (z / 2))⁻¹‖
          ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) * (M₀ * Real.exp (Real.pi * |z.im|)) :=
            mul_le_mul hpi_inv hG' (norm_nonneg _) (by positivity)
        _ = Cw * Real.exp (Real.pi * |z.im|) := by ring
    · simp only [Hecke.gammaFactor, hw, ite_false, Complex.Gammaℂ_def, mul_inv, norm_mul]
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h2pi_inv : ‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) := by
        rw [norm_inv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, ← Real.rpow_neg h2pi_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by simp; linarith)
      have hG := norm_inv_Gamma_le_of_strip h1 h2 (by linarith)
      have hG' : ‖(Complex.Gamma z)⁻¹‖ ≤ M₀ * Real.exp (Real.pi * |z.im|) :=
        hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
      have hpref : ‖(Real.pi : ℂ)⁻¹‖ * ‖(2 : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
        have h1' : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
        have h2' : (2 : ℝ)⁻¹ ≤ 1 := by norm_num
        nlinarith [inv_nonneg.mpr Real.pi_pos.le]
      calc
        ‖(Real.pi : ℂ)⁻¹‖ * (‖(2 : ℂ)⁻¹‖ * ‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ * ‖(Complex.Gamma z)⁻¹‖)
          = (‖(Real.pi : ℂ)⁻¹‖ * ‖(2 : ℂ)⁻¹‖) *
              (‖((2 * (Real.pi : ℂ)) ^ (-z))⁻¹‖ * ‖(Complex.Gamma z)⁻¹‖) := by ring
        _ ≤ 1 * ((2 * Real.pi) ^ (3 / 2 : ℝ) * (M₀ * Real.exp (Real.pi * |z.im|))) :=
            mul_le_mul hpref (mul_le_mul h2pi_inv hG' (norm_nonneg _) (by positivity))
              (by positivity) zero_le_one
        _ = Cw * Real.exp (Real.pi * |z.im|) := by ring
  calc
    ∏ w : InfinitePlace K, ‖((1 : Hecke K).gammaFactor w z)⁻¹‖
      ≤ ∏ _w : InfinitePlace K, (Cw * Real.exp (Real.pi * |z.im|)) := by
        gcongr with w _
        exact heach w
    _ = Cw ^ Fintype.card (InfinitePlace K) *
          Real.exp ((Fintype.card (InfinitePlace K) : ℝ) * Real.pi * |z.im|) := by
        rw [Finset.prod_const, Finset.card_univ, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
    _ ≤ Cw ^ Fintype.card (InfinitePlace K) *
          Real.exp (((Fintype.card (InfinitePlace K) : ℝ) * Real.pi + 1) * |z.im|) := by
        gcongr
        nlinarith [abs_nonneg z.im]

/-- Helper 1: lower bound on `‖(1 - exp (-w)) * (1 - exp (1 - w))‖` on the boundary of each
periodic rectangle `[-1/2, 3/2] × [(2k-1)π, (2k+1)π]`. -/
lemma norm_periodic_denom_edge_ge (k : ℤ) (w : ℂ)
    (hedge : w.re = -1 / 2 ∨ w.re = 3 / 2 ∨
      w.im = (2 * k - 1 : ℝ) * Real.pi ∨ w.im = (2 * k + 1 : ℝ) * Real.pi) :
    (1 - Real.exp (-1 / 2)) ^ 2 ≤ ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w))‖ := by
  rw [norm_mul]
  have h1e : 0 < 1 - Real.exp (-1 / 2) := by
    have : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hhalf : 1 - Real.exp (-1 / 2) ≤ Real.exp (1 / 2) - 1 := by
    have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [sq_nonneg (Real.exp (1 / 2) - 1), Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (-1 / 2 : ℝ)]
  have hc0_le : (1 - Real.exp (-1 / 2)) ^ 2 ≤ 1 := by
    have : 1 - Real.exp (-1 / 2) ≤ 1 := by linarith [Real.exp_pos (-1 / 2 : ℝ)]
    nlinarith
  rcases hedge with hre | hre | him | him
  · have h1 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (-w)‖ := by
      have ht := norm_sub_norm_le (Complex.exp (-w)) 1
      rw [norm_sub_rev, norm_one, Complex.norm_exp, Complex.neg_re, hre] at ht
      norm_num at ht; linarith
    have h2 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have ht := norm_sub_norm_le (Complex.exp (1 - w)) 1
      rw [norm_sub_rev, norm_one, Complex.norm_exp, Complex.sub_re, Complex.one_re, hre] at ht
      have hexp : Real.exp (1 / 2) ≤ Real.exp (1 - -1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [sq]; exact mul_le_mul h1 h2 h1e.le (norm_nonneg _)
  · have h1 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (-w)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (Complex.exp (-w))
      rw [norm_one, Complex.norm_exp, Complex.neg_re, hre] at ht
      have hexp : Real.exp (-(3 / 2)) ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by norm_num)
      linarith
    have h2 : 1 - Real.exp (-1 / 2) ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have ht := norm_sub_norm_le (1 : ℂ) (Complex.exp (1 - w))
      rw [norm_one, Complex.norm_exp, Complex.sub_re, Complex.one_re, hre] at ht
      norm_num at ht; linarith
    rw [sq]; exact mul_le_mul h1 h2 h1e.le (norm_nonneg _)
  · have hexp_odd (r : ℝ) : Complex.exp (⟨r, -((2 * k - 1 : ℝ) * Real.pi)⟩ : ℂ) = -(Real.exp r : ℂ) := by
      have harg : (⟨r, -((2 * k - 1 : ℝ) * Real.pi)⟩ : ℂ) =
          (r : ℂ) + (Real.pi * Complex.I) - (k : ℤ) * (2 * Real.pi * Complex.I) := by
        apply Complex.ext <;> simp; ring
      rw [harg, Complex.exp_sub, Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.ofReal_exp]
      ring
    have h1 : 1 ≤ ‖1 - Complex.exp (-w)‖ := by
      have heq : -w = ⟨-w.re, -((2 * k - 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (-w.re) : ℂ) = ((1 + Real.exp (-w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-w.re)]
    have h2 : 1 ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have heq : 1 - w = ⟨1 - w.re, -((2 * k - 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (1 - w.re) : ℂ) = ((1 + Real.exp (1 - w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (1 - w.re)]
    exact hc0_le.trans (by nlinarith)
  · have hexp_odd (r : ℝ) : Complex.exp (⟨r, -((2 * k + 1 : ℝ) * Real.pi)⟩ : ℂ) = -(Real.exp r : ℂ) := by
      have harg : (⟨r, -((2 * k + 1 : ℝ) * Real.pi)⟩ : ℂ) =
          (r : ℂ) - (Real.pi * Complex.I) - (k : ℤ) * (2 * Real.pi * Complex.I) := by
        apply Complex.ext <;> simp; ring
      rw [harg, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I,
        Complex.exp_int_mul_two_pi_mul_I, div_one, Complex.ofReal_exp]
      ring
    have h1 : 1 ≤ ‖1 - Complex.exp (-w)‖ := by
      have heq : -w = ⟨-w.re, -((2 * k + 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (-w.re) : ℂ) = ((1 + Real.exp (-w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (-w.re)]
    have h2 : 1 ≤ ‖1 - Complex.exp (1 - w)‖ := by
      have heq : 1 - w = ⟨1 - w.re, -((2 * k + 1 : ℝ) * Real.pi)⟩ := Complex.ext (by simp) (by simp [him])
      rw [heq, hexp_odd, sub_neg_eq_add,
        show (1 : ℂ) + (Real.exp (1 - w.re) : ℂ) = ((1 + Real.exp (1 - w.re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Real.exp_pos (1 - w.re)]
    exact hc0_le.trans (by nlinarith)

/-- Helper 2a: explicit formula for `Tate.denom 1 a w` when `moduleCharacter a = exp 1`. -/
lemma denom_eq_periodic (a : Idele K) (ha_mc : Idele.moduleCharacter a = Real.exp 1) (w : ℂ) :
    Tate.denom 1 a w = (1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w)) := by
  have hdelta : ∀ u : ℂ, Tate.delta 1 a u = 1 - Complex.exp (-u) := by
    intro u
    rw [Tate.delta, Hecke.zetaTwist_apply, Hecke.one_apply, map_inv, ha_mc]
    change 1 - (1 : ℂ) * (((Real.exp 1)⁻¹ : ℝ) : ℂ) ^ u = 1 - Complex.exp (-u)
    rw [one_mul, ← Real.exp_neg, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp; exact Real.pi_pos.le), neg_one_mul]
  rw [Tate.denom, hdelta w, hdelta (w - 1), show -(w - 1) = 1 - w by ring]

/-- Helper 2b: global entire identity relating `denom 1 a * g` to the centered Tate integral. -/
lemma denom_mul_continuation_eq {g : ℂ → ℂ} (hg : IsContinuation K g)
    (a : Idele K) (ha_ne : Idele.moduleCharacter a ≠ 1) (w : ℂ) :
    Tate.denom 1 a w * g w =
      (w - 1) * (1 : Hecke K).invArch w *
        Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 w := by
  have _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  have hpair := (1 : Hecke K).test_standard.zetaPair
  have hL_ent : Differentiable ℂ (fun s => Tate.denom 1 a s * g s) := fun s =>
    (Tate.denom_analytic 1 a s).differentiableAt.mul (hg.entire s)
  have hR_ent : Differentiable ℂ (fun s => (s - 1) * (1 : Hecke K).invArch s *
      Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s) := fun s =>
    (((differentiableAt_id.sub (differentiableAt_const 1)).mul
      ((1 : Hecke K).analyticAt_invArch s).differentiableAt).mul
      (hpair.center_analytic 1 a s).differentiableAt)
  have heq := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
    (fun s _ => hL_ent.analyticAt s) (fun s _ => hR_ent.analyticAt s) (by
      filter_upwards [Complex.continuous_re.continuousAt.eventually
        (lt_mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num))] with s hs
      have hne1 : s ≠ 1 := by rintro rfl; simp at hs
      have hinv : (1 : Hecke K).invArch s ≠ 0 := (1 : Hecke K).invArch_ne (by linarith)
      have hL := congrFun hg.meromorphicZeta_eq_L s
      have hgs : g s = (s - 1) * (1 : Hecke K).L ∅ s := by
        rw [← hL, meromorphicZeta, mul_div_cancel₀ _ (sub_ne_zero.mpr hne1)]
      have hLs : (1 : Hecke K).L ∅ s = (1 : Hecke K).invArch s * Thesis.Z (1 : Hecke K).standard 1 s :=
        (1 : Hecke K).L_eq_arch_mul_Z hinv
      have hZs : Thesis.Z (1 : Hecke K).standard 1 s =
          Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 s / Tate.denom 1 a s := by
        have h1 := hpair.completed_eq 1 hs
        have h2 := hpair.left.raw_eq 1 ha_ne hs
        rw [Thesis.Z, h1, ← h2, Tate.raw, Pi.div_apply]
      have hdn : Tate.denom 1 a s ≠ 0 := Tate.denom_ne 1 ha_ne hs
      rw [hgs, hLs, hZs]
      field_simp [hdn])
  exact congrFun heq w

/-- Helper 2c: uniform bound on any centered Tate integral in the vertical strip `[-1/2, 3/2]`. -/
lemma norm_Tate_zeta_of_pair {F G : Idele K → ℂ} (hp : Tate.Pair F G 0 0)
    (hF : Tate.Regular F) (hG : Tate.Regular G) :
    ∃ M > 0, ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖Tate.zeta F 1 w‖ ≤ M := by
  have hint_hi : Integrable (Tate.twist F 1 (3 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable 1 hF hG (3 / 2 : ℂ)
  have hint_lo : Integrable (Tate.twist F 1 (-1 / 2 : ℂ)) (Idele.classSlice K) :=
    hp.center_integrable 1 hF hG (-1 / 2 : ℂ)
  let M : ℝ := (∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
    (∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) + 1
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    have h2 : 0 ≤ ∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K :=
      integral_nonneg fun _ => norm_nonneg _
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun w hw1 hw2 => ?_⟩
  unfold Tate.zeta
  calc
    ‖∫ t, Tate.twist F 1 w t ∂Idele.classSlice K‖
      ≤ ∫ t, ‖Tate.twist F 1 w t‖ ∂Idele.classSlice K :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t, (‖Tate.twist F 1 (3 / 2 : ℂ) t‖ + ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖)
          ∂Idele.classSlice K := by
        refine integral_mono (hp.center_integrable 1 hF hG w).norm (hint_hi.norm.add hint_lo.norm) fun t => ?_
        simp only [Tate.twist, norm_mul, Hecke.norm_zetaTwist, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hmt := Idele.moduleCharacter_pos t
        have hre_hi : ((3 / 2 : ℂ)).re = 3 / 2 := by norm_num
        have hre_lo : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
        rw [hre_hi, hre_lo]
        rcases le_total 1 (Idele.moduleCharacter t) with hge | hle
        · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hge hw2) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_ge hmt hle hw1)
    _ = (∫ t, ‖Tate.twist F 1 (3 / 2 : ℂ) t‖ ∂Idele.classSlice K) +
        (∫ t, ‖Tate.twist F 1 (-1 / 2 : ℂ) t‖ ∂Idele.classSlice K) :=
        integral_add hint_hi.norm hint_lo.norm
    _ ≤ M := by dsimp only [M]; linarith

/-- Helper 2: combine periodic denominator identity and centered-integral bound on `[-1/2, 3/2]`. -/
lemma exists_periodic_denom_bound {g : ℂ → ℂ} (hg : IsContinuation K g) :
    ∃ M > 0, ∀ w : ℂ, -1 / 2 ≤ w.re → w.re ≤ 3 / 2 →
      ‖(1 - Complex.exp (-w)) * (1 - Complex.exp (1 - w)) * g w‖ ≤
        M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := by
  obtain ⟨a, ha_mc, _⟩ := Tate.exists_exp (1 : Hecke K) 1
  have ha_ne : Idele.moduleCharacter a ≠ 1 := by
    rw [ha_mc]; exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne'
  have hpair := (1 : Hecke K).test_standard.zetaPair
  obtain ⟨u, v, hp⟩ := hpair.pair
  obtain ⟨M, hM, hbd⟩ := norm_Tate_zeta_of_pair K (hp.centered a) (hpair.left.centered a) (hpair.right.centered a⁻¹)
  refine ⟨M, hM, fun w hw1 hw2 => ?_⟩
  rw [← denom_eq_periodic K a ha_mc w, denom_mul_continuation_eq K hg a ha_ne w, norm_mul, norm_mul]
  calc
    ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ *
        ‖Tate.zeta (Tate.centered (thetaStar (1 : Hecke K).standard) a) 1 w‖
      ≤ ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ * M :=
        mul_le_mul_of_nonneg_left (hbd w hw1 hw2) (by positivity)
    _ = M * ‖w - 1‖ * ‖(1 : Hecke K).invArch w‖ := by ring

end BoundaryAndCrudeStrip

end G2C1Beal55Split
