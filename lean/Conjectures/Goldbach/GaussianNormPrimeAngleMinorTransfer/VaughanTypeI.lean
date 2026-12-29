import Mathlib
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.VinogradovGeomSum
import Conjectures.Goldbach.GaussianNormPrimeAngleMinorTransfer.VaughanTypeII
-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4C: Gaussian Vaughan Type I Exponential Sum Bound

Proves the unified Type I minor-arc bound for both `wt = 1` (Type I₂, `D = U * V ≤ X^(1/3)`)
and `wt = log` (Type I₁, `D = U ≤ X^(1/6)`):
1. Expresses `gAngChar (2 k) ⟨x, y⟩ = exp(8 k arctan(y / x) * I)` for `x ≥ 1, y ≥ 0` and bounds
   its total variation along `x ∈ Icc 1 L` by `4 π k ≤ 13 k`.
2. Discrete Abel summation in `x ∈ Icc 1 L` for `wt (x^2 + y^2) * gAngChar (2 k) ⟨x, y⟩`
   combined with Weyl squaring (`norm_quad_phase_sum_sq_le`), uniformly over `y ∈ Icc 0 L_d`.
3. Dyadic splitting of `d ∈ gPrimaryBall D` into `2^j ≤ gnorm d < 2^(j+1)` (so `√R` cancels
   in `(H_R / q') * L_R`), Cauchy–Schwarz over `d`, divisor multiplicity `≤ gTau (m : ℤ[i])`,
   and Vinogradov bound on `2 * α` (with reduced denominator `q' ∈ {q, q/2}`), yielding
   `‖vaughanTypeISum D X k α c wt‖ ≤ C_I * k * X^(96/100)`.
-/

namespace GaussianNormMinor

open scoped BigOperators Classical
open Finset GaussianChen Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

/-! ### Part 1: Total variation of `wt(x^2 + y^2) * gAngChar (2 k) ⟨x, y⟩` and Abel summation -/

/-- Lipchitz bound `‖exp(a * I) - exp(b * I)‖ ≤ |a - b|` on the unit circle. -/
private lemma norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have hfac : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set t := a - b
  have hnorm_sin : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (t / 2)| := by
    have hsq : ‖Complex.exp ((t : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
        Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
      have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (t / 2)
        have hsc := Real.sin_sq_add_cos_sq (t / 2)
        rw [show 2 * (t / 2) = t by ring] at h1
        linarith
      have hsc2 := Real.sin_sq_add_cos_sq t
      rw [mul_pow, sq_abs]
      nlinarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [hnorm_sin]
  have hsin := Real.abs_sin_le_abs (x := t / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

/-- Explicit polar formula `gAngChar (2 k) ⟨x, y⟩ = exp(8 k arctan(y / x) * I)` for `x ≥ 1`. -/
lemma gAngChar_mk_eq_exp_arctan (k : ℕ) {x : ℕ} (hx : 1 ≤ x) (y : ℕ) :
    gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ =
      Complex.exp (((8 * (k : ℝ) * Real.arctan ((y : ℝ) / (x : ℝ)) : ℝ) : ℂ) * Complex.I) := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  let z : GaussianInt := ⟨(x : ℤ), (y : ℤ)⟩
  have hzc : (z : ℂ) = ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z]
  have hzne : (z : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [hzc] at hre
    linarith
  unfold gAngChar gAngCharM gComplexAngCharM
  change (if (z : ℂ) = 0 then 0 else ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ (4 * (2 * (k : ℤ)))) = _
  rw [ite_eq_right hzne, hzc, unit_dir_eq_exp_arctan hx_pos,
    show (4 * (2 * (k : ℤ)) : ℤ) = ((8 * k : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Step difference bound for `gAngChar (2 k) ⟨x, y⟩` as `x` increases by `1`. -/
lemma norm_gAngChar_step_le (k : ℕ) {x : ℕ} (hx : 1 ≤ x) (y : ℕ) :
    ‖gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ -
      gAngChar (2 * (k : ℤ)) ⟨((x + 1 : ℕ) : ℤ), (y : ℤ)⟩‖ ≤
      8 * (k : ℝ) * (Real.arctan ((y : ℝ) / (x : ℝ)) - Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ))) := by
  rw [gAngChar_mk_eq_exp_arctan k hx y, gAngChar_mk_eq_exp_arctan k (by omega) y]
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx1_le : (x : ℝ) ≤ ((x + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : x ≤ x + 1)
  have hdiv_le : (y : ℝ) / ((x + 1 : ℕ) : ℝ) ≤ (y : ℝ) / (x : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg y) hx_pos hx1_le
  have harctan_le : Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ)) ≤ Real.arctan ((y : ℝ) / (x : ℝ)) :=
    Real.arctan_strictMono.monotone hdiv_le
  have hdiff_nn : 0 ≤ 8 * (k : ℝ) * Real.arctan ((y : ℝ) / (x : ℝ)) -
      8 * (k : ℝ) * Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ)) := by
    have : 0 ≤ 8 * (k : ℝ) := by positivity
    nlinarith only [this, harctan_le]
  calc ‖Complex.exp (((8 * (k : ℝ) * Real.arctan ((y : ℝ) / (x : ℝ)) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((8 * (k : ℝ) * Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I)‖
      ≤ |8 * (k : ℝ) * Real.arctan ((y : ℝ) / (x : ℝ)) -
          8 * (k : ℝ) * Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ))| :=
        norm_exp_I_sub_exp_I_le _ _
    _ = 8 * (k : ℝ) * (Real.arctan ((y : ℝ) / (x : ℝ)) - Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ))) := by
        rw [abs_of_nonneg hdiff_nn]; ring

/-- Telescoping sum identity on `Finset.Icc 1 (L - 1)`. -/
private lemma sum_Icc_sub_succ {α : Type*} [AddCommGroup α] (f : ℕ → α) {L : ℕ} (hL : 1 ≤ L) :
    (∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1))) = f 1 - f L := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [show m + 1 - 1 = m by omega, hsplit, Finset.sum_insert hnot, ih hm1]
      abel

/-- Discrete Abel summation on `Icc 1 L` (`1 ≤ L`). -/
private lemma abel_sum_Icc_one (f a : ℕ → ℂ) {L : ℕ} (hL : 1 ≤ L) :
    (∑ x ∈ Finset.Icc 1 L, f x * a x) =
      f L * (∑ x ∈ Finset.Icc 1 L, a x) +
        ∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1)) * (∑ j ∈ Finset.Icc 1 x, a j) := by
  induction L with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc_succ : ∀ n : ℕ, Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := fun n => by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_succ : ∀ n : ℕ, n + 1 ∉ Finset.Icc 1 n := fun n => by simp only [Finset.mem_Icc]; omega
      have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot_m : m ∉ Finset.Icc 1 (m - 1) := by simp only [Finset.mem_Icc]; omega
      have hR : (∑ x ∈ Finset.Icc 1 m, (f x - f (x + 1)) * (∑ j ∈ Finset.Icc 1 x, a j)) =
          (f m - f (m + 1)) * (∑ j ∈ Finset.Icc 1 m, a j) +
          ∑ x ∈ Finset.Icc 1 (m - 1), (f x - f (x + 1)) * (∑ j ∈ Finset.Icc 1 x, a j) := by
        conv_lhs => arg 1; rw [hIcc_m]
        exact Finset.sum_insert hnot_m
      rw [hIcc_succ m, Finset.sum_insert (hnot_succ m), Finset.sum_insert (hnot_succ m),
        ih hm1, show m + 1 - 1 = m by omega, hR]
      ring

/-- Inner `x`-sum bound via Abel summation + total variation of `wt(x^2 + y^2) * gAngChar (2 k) ⟨x, y⟩`. -/
lemma norm_inner_x_sum_le
    {k : ℕ} (hk : 1 ≤ k) (y L : ℕ) (θ : ℝ)
    (wt : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hwt_bd : ∀ x ∈ Finset.Icc 1 L, 0 ≤ wt (x ^ 2 + y ^ 2) ∧ wt (x ^ 2 + y ^ 2) ≤ W)
    (hwt_mono : ∀ x ∈ Finset.Icc 1 (L - 1), wt (x ^ 2 + y ^ 2) ≤ wt ((x + 1) ^ 2 + y ^ 2))
    {B : ℝ} (hB : 0 ≤ B)
    (hquad : ∀ M ∈ Finset.Icc 1 L, ‖∑ x ∈ Finset.Icc 1 M, phase θ (x ^ 2)‖ ≤ B) :
    ‖∑ x ∈ Finset.Icc 1 L,
      ((wt (x ^ 2 + y ^ 2) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ * phase θ (x ^ 2)‖ ≤
      15 * W * (k : ℝ) * B := by
  by_cases hL0 : L = 0
  · subst hL0; simp; positivity
  have hL1 : 1 ≤ L := by omega
  let g : ℕ → ℂ := fun x => gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩
  let f : ℕ → ℂ := fun x => ((wt (x ^ 2 + y ^ 2) : ℝ) : ℂ) * g x
  rw [abel_sum_Icc_one f (fun x => phase θ (x ^ 2)) hL1]
  have hfL : ‖f L‖ ≤ W := by
    dsimp only [f, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt_bd L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)).1]
    exact (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (hwt_bd L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)).1).trans
      (by rw [mul_one]; exact (hwt_bd L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)).2)
  have hTV_g : (∑ x ∈ Finset.Icc 1 (L - 1), ‖g x - g (x + 1)‖) ≤ 13 * (k : ℝ) := by
    calc (∑ x ∈ Finset.Icc 1 (L - 1), ‖g x - g (x + 1)‖)
        ≤ ∑ x ∈ Finset.Icc 1 (L - 1),
            8 * (k : ℝ) * (Real.arctan ((y : ℝ) / (x : ℝ)) - Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun x hx => norm_gAngChar_step_le k (Finset.mem_Icc.mp hx).1 y
      _ = 8 * (k : ℝ) * ∑ x ∈ Finset.Icc 1 (L - 1),
            (Real.arctan ((y : ℝ) / (x : ℝ)) - Real.arctan ((y : ℝ) / ((x + 1 : ℕ) : ℝ))) :=
          (Finset.mul_sum _ _ _).symm
      _ = 8 * (k : ℝ) * (Real.arctan ((y : ℝ) / (1 : ℕ)) - Real.arctan ((y : ℝ) / (L : ℝ))) := by
          rw [sum_Icc_sub_succ (fun x => Real.arctan ((y : ℝ) / (x : ℝ))) hL1]
      _ ≤ 8 * (k : ℝ) * (Real.pi / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h1 : Real.arctan ((y : ℝ) / (1 : ℕ)) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
          have h2 : 0 ≤ Real.arctan ((y : ℝ) / (L : ℝ)) := by
            rw [← Real.arctan_zero]
            exact Real.arctan_strictMono.monotone (by positivity)
          linarith
      _ ≤ 13 * (k : ℝ) := by
          have hpi := Real.pi_lt_d2
          have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
          nlinarith only [hpi, hk0]
  have hTV_f : (∑ x ∈ Finset.Icc 1 (L - 1), ‖f x - f (x + 1)‖) ≤ W + W * (13 * (k : ℝ)) := by
    have hstep : ∀ x ∈ Finset.Icc 1 (L - 1),
        ‖f x - f (x + 1)‖ ≤ (wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2)) + W * ‖g x - g (x + 1)‖ := by
      intro x hx
      have hx_mem : x ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩
      have hx1_mem : x + 1 ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hx).2; omega⟩
      have hdecomp : f x - f (x + 1) =
          (((wt (x ^ 2 + y ^ 2) - wt ((x + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) * g x) +
          (((wt ((x + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) * (g x - g (x + 1))) := by
        dsimp only [f]; push_cast; ring
      rw [hdecomp]
      have h1 : ‖(((wt (x ^ 2 + y ^ 2) - wt ((x + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) * g x)‖ ≤
          wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have hdiff : wt (x ^ 2 + y ^ 2) - wt ((x + 1) ^ 2 + y ^ 2) ≤ 0 := by linarith [hwt_mono x hx]
        rw [abs_of_nonpos hdiff, neg_sub]
        exact (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (by linarith)).trans (by rw [mul_one])
      have h2 : ‖(((wt ((x + 1) ^ 2 + y ^ 2) : ℝ) : ℂ) * (g x - g (x + 1)))‖ ≤ W * ‖g x - g (x + 1)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwt_bd (x + 1) hx1_mem).1]
        exact mul_le_mul_of_nonneg_right (hwt_bd (x + 1) hx1_mem).2 (norm_nonneg _)
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    have htele_wt : (∑ x ∈ Finset.Icc 1 (L - 1), (wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2))) ≤ W := by
      have hneg : (∑ x ∈ Finset.Icc 1 (L - 1), (wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2))) =
          -(∑ x ∈ Finset.Icc 1 (L - 1), (wt (x ^ 2 + y ^ 2) - wt ((x + 1) ^ 2 + y ^ 2))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hneg, sum_Icc_sub_succ (fun x => wt (x ^ 2 + y ^ 2)) hL1, neg_sub]
      have h1 := (hwt_bd 1 (Finset.mem_Icc.mpr ⟨le_rfl, hL1⟩)).1
      have h2 := (hwt_bd L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)).2
      linarith
    calc (∑ x ∈ Finset.Icc 1 (L - 1), ‖f x - f (x + 1)‖)
        ≤ ∑ x ∈ Finset.Icc 1 (L - 1),
            ((wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2)) + W * ‖g x - g (x + 1)‖) :=
          Finset.sum_le_sum hstep
      _ = (∑ x ∈ Finset.Icc 1 (L - 1), (wt ((x + 1) ^ 2 + y ^ 2) - wt (x ^ 2 + y ^ 2))) +
          W * (∑ x ∈ Finset.Icc 1 (L - 1), ‖g x - g (x + 1)‖) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ W + W * (13 * (k : ℝ)) := add_le_add htele_wt (mul_le_mul_of_nonneg_left hTV_g hW)
  have hterm1 : ‖f L * ∑ x ∈ Finset.Icc 1 L, phase θ (x ^ 2)‖ ≤ W * B := by
    rw [norm_mul]
    exact mul_le_mul hfL (hquad L (Finset.mem_Icc.mpr ⟨hL1, le_rfl⟩)) (norm_nonneg _) hW
  have hterm2 : ‖∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1)) * ∑ j ∈ Finset.Icc 1 x, phase θ (j ^ 2)‖ ≤
      (W + W * (13 * (k : ℝ))) * B := by
    calc ‖∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1)) * ∑ j ∈ Finset.Icc 1 x, phase θ (j ^ 2)‖
        ≤ ∑ x ∈ Finset.Icc 1 (L - 1), ‖(f x - f (x + 1)) * ∑ j ∈ Finset.Icc 1 x, phase θ (j ^ 2)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x ∈ Finset.Icc 1 (L - 1), ‖f x - f (x + 1)‖ * B := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul]
          have hxL : x ∈ Finset.Icc 1 L := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by have := (Finset.mem_Icc.mp hx).2; omega⟩
          exact mul_le_mul_of_nonneg_left (hquad x hxL) (norm_nonneg _)
      _ = (∑ x ∈ Finset.Icc 1 (L - 1), ‖f x - f (x + 1)‖) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ (W + W * (13 * (k : ℝ))) * B := mul_le_mul_of_nonneg_right hTV_f hB
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hWB_nn : 0 ≤ W * B := mul_nonneg hW hB
  calc ‖f L * (∑ x ∈ Finset.Icc 1 L, phase θ (x ^ 2)) +
        ∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1)) * (∑ j ∈ Finset.Icc 1 x, phase θ (j ^ 2))‖
      ≤ ‖f L * (∑ x ∈ Finset.Icc 1 L, phase θ (x ^ 2))‖ +
        ‖∑ x ∈ Finset.Icc 1 (L - 1), (f x - f (x + 1)) * (∑ j ∈ Finset.Icc 1 x, phase θ (j ^ 2))‖ :=
        norm_add_le _ _
    _ ≤ W * B + (W + W * (13 * (k : ℝ))) * B := add_le_add hterm1 hterm2
    _ ≤ 15 * W * (k : ℝ) * B := by nlinarith only [hk1R, hWB_nn]

/-! ### Part 2: 2D Primary Ball Bound via `y`-slicing + Uniform Weyl Squaring -/

/-- Exact decomposition of a sum over `gPrimaryBall N` into `y ∈ Icc 0 (Nat.sqrt N)` and
`x ∈ Icc 1 (Nat.sqrt (N - y^2))`. -/
lemma sum_gPrimaryBall_eq_sum_y_x {M : Type*} [AddCommMonoid M] (N : ℕ) (F : GaussianInt → M) :
    (∑ w ∈ gPrimaryBall N, F w) =
      ∑ y ∈ Finset.Icc 0 (Nat.sqrt N),
        ∑ x ∈ Finset.Icc 1 (Nat.sqrt (N - y ^ 2)), F ⟨(x : ℤ), (y : ℤ)⟩ := by
  let S := (Finset.Icc 0 (Nat.sqrt N)).sigma (fun y => Finset.Icc 1 (Nat.sqrt (N - y ^ 2)))
  have hsig : (∑ p ∈ S, F ⟨(p.2 : ℤ), (p.1 : ℤ)⟩) =
      ∑ y ∈ Finset.Icc 0 (Nat.sqrt N), ∑ x ∈ Finset.Icc 1 (Nat.sqrt (N - y ^ 2)), F ⟨(x : ℤ), (y : ℤ)⟩ :=
    Finset.sum_sigma _ _ _
  rw [← hsig]
  symm
  refine Finset.sum_bij (fun p _ => (⟨(p.2 : ℤ), (p.1 : ℤ)⟩ : GaussianInt)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨y, x⟩ hp
    rcases Finset.mem_sigma.mp hp with ⟨hy, hx⟩
    dsimp only at hy hx ⊢
    rw [Finset.mem_Icc] at hy hx
    have hy_sq : y ^ 2 ≤ N := by simpa [sq] using Nat.le_sqrt.mp hy.2
    have hx_sq : x ^ 2 ≤ N - y ^ 2 := by simpa [sq] using Nat.le_sqrt.mp hx.2
    refine mem_gPrimaryBall.mpr ⟨⟨by show (0 : ℤ) < (x : ℤ); exact_mod_cast (by omega : 0 < x),
      by show (0 : ℤ) ≤ (y : ℤ); exact_mod_cast Nat.zero_le y⟩, ?_⟩
    have hgn : (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 := gnorm_eq_int _
    have hgnN : gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) = x ^ 2 + y ^ 2 := by exact_mod_cast hgn
    omega
  · rintro ⟨y₁, x₁⟩ _ ⟨y₂, x₂⟩ _ heq
    dsimp only at heq
    have hre : (x₁ : ℤ) = (x₂ : ℤ) := congrArg Zsqrtd.re heq
    have him : (y₁ : ℤ) = (y₂ : ℤ) := congrArg Zsqrtd.im heq
    have hx : x₁ = x₂ := by exact_mod_cast hre
    have hy : y₁ = y₂ := by exact_mod_cast him
    subst hx; subst hy; rfl
  · intro w hw
    obtain ⟨hprim, hle⟩ := mem_gPrimaryBall.mp hw
    let x := w.re.toNat
    let y := w.im.toNat
    have hx_eq : (x : ℤ) = w.re := Int.toNat_of_nonneg hprim.1.le
    have hy_eq : (y : ℤ) = w.im := Int.toNat_of_nonneg hprim.2
    have hx1 : 1 ≤ x := by have := hprim.1; omega
    have hsq : x ^ 2 + y ^ 2 ≤ N := by
      have h1 := gnorm_eq_int w
      have h2 : ((x ^ 2 + y ^ 2 : ℕ) : ℤ) ≤ (N : ℤ) := by
        push_cast; rw [hx_eq, hy_eq]; linarith
      exact_mod_cast h2
    refine ⟨⟨y, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.le_sqrt.mpr (by nlinarith)⟩,
      Finset.mem_Icc.mpr ⟨hx1, Nat.le_sqrt.mpr (by dsimp only; rw [← sq]; exact Nat.le_sub_of_add_le hsq)⟩⟩, Zsqrtd.ext hx_eq hy_eq⟩

/-- Bound on the inner 2D primary-ball sum for fixed `d` and uniform cutoff `L_max ≥ Nat.sqrt N`. -/
lemma norm_primaryBall_quad_sum_le
    {k : ℕ} (hk : 1 ≤ k) (N L_max : ℕ) (hL_le : Nat.sqrt N ≤ L_max) (θ : ℝ)
    (wt : ℕ → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (hwt_bd : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ wt n ∧ wt n ≤ W)
    (hwt_mono : ∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ N → wt n₁ ≤ wt n₂) :
    ‖∑ w ∈ gPrimaryBall N,
      ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase θ (gnorm w)‖ ≤
      30 * W * (k : ℝ) * (L_max : ℝ) *
        Real.sqrt ((L_max : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 L_max, minGeom (L_max : ℝ) (2 * θ * (h : ℝ))) := by
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : gPrimaryBall 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨hprim, hle⟩ := mem_gPrimaryBall.mp hw
      have hpos := (gnorm_pos_iff w).mpr (isPrimary_ne_zero hprim)
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  have hsqrt_ge1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
  have hLmax_ge1 : 1 ≤ L_max := hsqrt_ge1.trans hL_le
  set B : ℝ := Real.sqrt ((L_max : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 L_max, minGeom (L_max : ℝ) (2 * θ * (h : ℝ)))
  have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
  have hquad_unif : ∀ M : ℕ, M ≤ L_max → ‖∑ x ∈ Finset.Icc 1 M, phase θ (x ^ 2)‖ ≤ B := by
    intro M hM
    have hsq := norm_quad_phase_sum_sq_le θ M
    have hsum_le : (∑ h ∈ Finset.Icc 1 M, minGeom (M : ℝ) (2 * θ * (h : ℝ))) ≤
        ∑ h ∈ Finset.Icc 1 L_max, minGeom (L_max : ℝ) (2 * θ * (h : ℝ)) := by
      calc (∑ h ∈ Finset.Icc 1 M, minGeom (M : ℝ) (2 * θ * (h : ℝ)))
          ≤ ∑ h ∈ Finset.Icc 1 M, minGeom (L_max : ℝ) (2 * θ * (h : ℝ)) :=
            Finset.sum_le_sum fun h _ => minGeom_mono_left (by exact_mod_cast hM) _
        _ ≤ ∑ h ∈ Finset.Icc 1 L_max, minGeom (L_max : ℝ) (2 * θ * (h : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM)
              fun _ _ _ => minGeom_nonneg (Nat.cast_nonneg L_max) _
    have hsq_le : ‖∑ x ∈ Finset.Icc 1 M, phase θ (x ^ 2)‖ ^ 2 ≤ B ^ 2 := by
      have hrad_nn : 0 ≤ (L_max : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 L_max, minGeom (L_max : ℝ) (2 * θ * (h : ℝ)) :=
        (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => minGeom_nonneg (Nat.cast_nonneg _) _)))
      dsimp only [B]
      rw [Real.sq_sqrt hrad_nn]
      have hMR : (M : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hM
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) hB_nn).mp hsq_le
  rw [sum_gPrimaryBall_eq_sum_y_x]
  calc ‖∑ y ∈ Finset.Icc 0 (Nat.sqrt N),
          ∑ x ∈ Finset.Icc 1 (Nat.sqrt (N - y ^ 2)),
            ((wt (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)) : ℝ) : ℂ) *
              gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ *
              phase θ (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt))‖
      ≤ ∑ y ∈ Finset.Icc 0 (Nat.sqrt N),
          ‖∑ x ∈ Finset.Icc 1 (Nat.sqrt (N - y ^ 2)),
            ((wt (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)) : ℝ) : ℂ) *
              gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ *
              phase θ (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt))‖ := norm_sum_le _ _
    _ ≤ ∑ _y ∈ Finset.Icc 0 (Nat.sqrt N), (15 * W * (k : ℝ) * B) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy_sq : y ^ 2 ≤ N := by simpa [sq] using Nat.le_sqrt.mp (Finset.mem_Icc.mp hy).2
        set L_y := Nat.sqrt (N - y ^ 2)
        have hLy_le : L_y ≤ L_max := (Nat.sqrt_le_sqrt (Nat.sub_le N (y ^ 2))).trans hL_le
        have hfactor : (∑ x ∈ Finset.Icc 1 L_y,
            ((wt (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt)) : ℝ) : ℂ) *
              gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ *
              phase θ (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt))) =
            phase θ (y ^ 2) * ∑ x ∈ Finset.Icc 1 L_y,
              ((wt (x ^ 2 + y ^ 2) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) ⟨(x : ℤ), (y : ℤ)⟩ *
                phase θ (x ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hgn : gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) = x ^ 2 + y ^ 2 := by
            have h1 : (gnorm (⟨(x : ℤ), (y : ℤ)⟩ : GaussianInt) : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 :=
              gnorm_eq_int _
            exact_mod_cast h1
          rw [hgn]
          have hph : phase θ (x ^ 2 + y ^ 2) = phase θ (y ^ 2) * phase θ (x ^ 2) := by
            unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring
          rw [hph]; ring
        rw [hfactor, norm_mul, norm_phase, one_mul]
        refine norm_inner_x_sum_le hk y L_y θ wt hW ?_ ?_ hB_nn
          (fun M hM => hquad_unif M ((Finset.mem_Icc.mp hM).2.trans hLy_le))
        · intro x hx
          have hx1 := (Finset.mem_Icc.mp hx).1
          have hx_sq : x ^ 2 ≤ N - y ^ 2 := by simpa [sq] using Nat.le_sqrt.mp (Finset.mem_Icc.mp hx).2
          exact hwt_bd (x ^ 2 + y ^ 2) (by nlinarith) (by omega)
        · intro x hx
          have hx1 := (Finset.mem_Icc.mp hx).1
          have hx1_le : x + 1 ≤ L_y := by have := (Finset.mem_Icc.mp hx).2; omega
          have hx1_sq : (x + 1) ^ 2 ≤ N - y ^ 2 := by simpa [sq] using Nat.le_sqrt.mp hx1_le
          exact hwt_mono (x ^ 2 + y ^ 2) ((x + 1) ^ 2 + y ^ 2) (by nlinarith) (by nlinarith) (by omega)
    _ = ((Finset.Icc 0 (Nat.sqrt N)).card : ℝ) * (15 * W * (k : ℝ) * B) := by simp
    _ ≤ (2 * (L_max : ℝ)) * (15 * W * (k : ℝ) * B) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (Finset.Icc 0 (Nat.sqrt N)).card ≤ 2 * L_max := by
          rw [Nat.card_Icc]; omega
        exact_mod_cast hcard
    _ = 30 * W * (k : ℝ) * (L_max : ℝ) * B := by ring

/-! ### Part 3: Reduced rational approximation for `2 * α` & dyadic Type I theorem -/

/-- If `2 ≤ q`, `Int.gcd a q = 1`, `|α - a/q| ≤ 1 / q^2`, then there exist `q', a'` with
`q / 2 ≤ q' ≤ q`, `1 ≤ q'`, `Int.gcd a' q' = 1`, and `|2 * α - a' / q'| ≤ 2 / q'^2`. -/
lemma two_mul_approx_reduced {α : ℝ} {q : ℕ} {a : ℤ} (hq2 : 2 ≤ q)
    (hcop : Int.gcd a q = 1) (happrox : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) :
    ∃ (q' : ℕ) (a' : ℤ), 1 ≤ q' ∧ q ≤ 2 * q' ∧ q' ≤ q ∧
      Int.gcd a' q' = 1 ∧ |2 * α - (a' : ℝ) / (q' : ℝ)| ≤ 2 / ((q' : ℝ) ^ 2) := by
  by_cases hev : 2 ∣ q
  · rcases hev with ⟨q', rfl⟩
    have hq'_ge1 : 1 ≤ q' := by omega
    have hcop' : Int.gcd a q' = 1 := by
      have h1 : (Int.gcd a q' : ℤ) ∣ a := Int.gcd_dvd_left a q'
      have h2 : (Int.gcd a q' : ℤ) ∣ ((2 * q' : ℕ) : ℤ) :=
        dvd_trans (Int.gcd_dvd_right a q') (by push_cast; exact dvd_mul_left _ _)
      have hd : Int.gcd a q' ∣ Int.gcd a ((2 * q' : ℕ) : ℤ) := Int.dvd_gcd h1 h2
      rw [hcop] at hd
      exact Nat.eq_one_of_dvd_one hd
    refine ⟨q', a, hq'_ge1, by omega, by omega, hcop', ?_⟩
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
    have hrew : 2 * α - (a : ℝ) / (q' : ℝ) = 2 * (α - (a : ℝ) / ((2 * q' : ℕ) : ℝ)) := by
      push_cast; field_simp [hq'_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |α - (a : ℝ) / ((2 * q' : ℕ) : ℝ)|
        ≤ 2 * (1 / (((2 * q' : ℕ) : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left happrox (by norm_num)
      _ = 1 / (2 * (q' : ℝ) ^ 2) := by push_cast; field_simp [hq'_pos.ne']
      _ ≤ 2 / ((q' : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [sq_pos_of_pos hq'_pos]
  · have hcop2 : Nat.Coprime 2 q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hev
    have hcop' : Int.gcd (2 * a) q = 1 := by
      simp only [Int.gcd, Int.natAbs_mul, Int.natAbs_natCast]
      change Nat.Coprime (2 * a.natAbs) q
      have hcop_a : Nat.Coprime a.natAbs q := by simpa [Int.gcd] using hcop
      exact hcop2.mul_left hcop_a
    refine ⟨q, 2 * a, by omega, by omega, le_rfl, hcop', ?_⟩
    have hrew : 2 * α - ((2 * a : ℤ) : ℝ) / (q : ℝ) = 2 * (α - (a : ℝ) / (q : ℝ)) := by
      push_cast; ring
    rw [hrew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |α - (a : ℝ) / (q : ℝ)| ≤ 2 * (1 / ((q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left happrox (by norm_num)
      _ = 2 / ((q : ℝ) ^ 2) := by ring

/-- General Gaussian Vaughan Type I sum with outer weight `c` on `gPrimaryBall D` and inner weight `wt`. -/
def vaughanTypeISum (D X k : ℕ) (α : ℝ) (c : GaussianInt → ℝ) (wt : ℕ → ℝ) : ℂ :=
  ∑ d ∈ gPrimaryBall D,
    ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
      ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
        ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))

/-- Elementary log bound: `Real.log u ≤ 200 * u ^ (1 / 200)` for `u > 0`. -/
private lemma log_le_200_rpow' {u : ℝ} (hu : 0 < u) :
    Real.log u ≤ 200 * u ^ (1 / 200 : ℝ) := by
  have hpos : 0 < u ^ (1 / 200 : ℝ) := Real.rpow_pos_of_pos hu _
  have h1 := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_rpow hu] at h1
  linarith

private lemma typeI_block_exponent_le {X R L_R q' : ℕ} {C_div S_Bd S_vino : ℝ}
    (hX : 1024 ≤ X) (hC_div_pos : 0 < C_div) (hR_pos : 1 ≤ R)
    (hRL2R : (R : ℝ) * (L_R : ℝ) ^ 2 ≤ 2 * (X : ℝ))
    (hHR_le : ((2 * R * L_R : ℕ) : ℝ) ≤ 4 * (X : ℝ) ^ (2 / 3 : ℝ))
    (hq'1 : 1 ≤ q')
    (hq'_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (q' : ℝ))
    (hq'_ub : (q' : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ))
    (hS_vino_nn : 0 ≤ S_vino)
    (hsum_Bd_sq : S_Bd ≤ 4 * (R : ℝ) * (L_R : ℝ) +
      2 * (C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ)) * S_vino)
    (hvino : S_vino ≤ 16 * (((2 * R * L_R : ℕ) : ℝ) / (q' : ℝ) + 1) *
      ((L_R : ℝ) + (q' : ℝ) * (Real.log (q' : ℝ) + 1))) :
    (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * S_Bd ≤
      (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt (Real.log (q' : ℝ) + 1)) ^ 2 := by
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024 : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  set H_R : ℕ := 2 * R * L_R
  set Lq : ℝ := Real.log (q' : ℝ) + 1
  have hLq1 : (1 : ℝ) ≤ Lq := by dsimp only [Lq]; linarith [Real.log_nonneg (by exact_mod_cast hq'1 : (1 : ℝ) ≤ q')]
  have hH_pow : (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 100 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hX_pos.le]
    have h4 : (4 : ℝ) ^ (1 / 100 : ℝ) ≤ 2 := by
      have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4eq, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : ((2 : ℕ) : ℝ) * (1 / 100) ≤ 1)).trans
        (by rw [Real.rpow_one])
    have hX_le : (X : ℝ) ^ ((2 / 3 : ℝ) * (1 / 100 : ℝ)) ≤ (X : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact mul_le_mul h4 hX_le (by positivity) (by norm_num)
  have hL_ub : (L_R : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : (L_R : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by
      have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
      nlinarith only [hRL2R, h1, sq_nonneg (L_R : ℝ)]
    have h2X : 2 * (X : ℝ) ≤ (2 * (X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [mul_pow, sq ((X : ℝ) ^ (1 / 2 : ℝ)), ← Real.rpow_add hX_pos]
      norm_num; linarith
    exact (sq_le_sq₀ (Nat.cast_nonneg L_R) (by positivity)).mp (hsq.trans h2X)
  have hX18 : (X : ℝ) ^ (5 / 3 : ℝ) ≤ (X : ℝ) ^ (9 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hX15 : (X : ℝ) ^ (3 / 2 : ℝ) ≤ (X : ℝ) ^ (9 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hterm_vino : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) *
        (((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq)) ≤
      120 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
    have hRL2_4 : 4 * (R : ℝ) * (L_R : ℝ) ^ 2 ≤ 8 * (X : ℝ) := by linarith
    have ht1 : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * (L_R : ℝ) ≤
        64 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
      have hHR_eq : (H_R : ℝ) = 2 * (R : ℝ) * (L_R : ℝ) := by dsimp only [H_R]; push_cast; ring
      have hrew : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * (L_R : ℝ) =
          8 * ((R : ℝ) * (L_R : ℝ) ^ 2) ^ 2 / (q' : ℝ) := by rw [hHR_eq]; ring
      rw [hrew]
      have hdiv : (X : ℝ) ^ (2 : ℕ) / (X : ℝ) ^ (1 / 5 : ℝ) = (X : ℝ) ^ (9 / 5 : ℝ) := by
        rw [← Real.rpow_natCast (X : ℝ) 2, ← Real.rpow_sub hX_pos]; norm_num
      calc 8 * ((R : ℝ) * (L_R : ℝ) ^ 2) ^ 2 / (q' : ℝ)
          ≤ 8 * (2 * (X : ℝ)) ^ 2 / ((1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRL2R 2) (by norm_num))
              (by positivity) hq'_lb
        _ = 64 * ((X : ℝ) ^ (2 : ℕ) / (X : ℝ) ^ (1 / 5 : ℝ)) := by ring
        _ = 64 * (X : ℝ) ^ (9 / 5 : ℝ) := by rw [hdiv]
        _ ≤ 64 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := le_mul_of_one_le_right (by positivity) hLq1
    have ht2 : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * ((q' : ℝ) * Lq) ≤
        32 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
      have hrew : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * ((q' : ℝ) * Lq) =
          (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (H_R : ℝ) * Lq := by field_simp [hq'_pos.ne']
      rw [hrew]
      have hX53 : (X : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (5 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (H_R : ℝ) * Lq
          ≤ (8 * (X : ℝ)) * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) * Lq :=
            mul_le_mul_of_nonneg_right (mul_le_mul hRL2_4 hHR_le (Nat.cast_nonneg _) (by positivity)) (by linarith)
        _ = 32 * ((X : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ)) * Lq := by ring
        _ = 32 * (X : ℝ) ^ (5 / 3 : ℝ) * Lq := by rw [hX53]
        _ ≤ 32 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
            have : 0 ≤ 32 * Lq := by linarith
            nlinarith only [hX18, this]
    have ht3 : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (L_R : ℝ) ≤ 16 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
      have hX32 : (X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ) = (X : ℝ) ^ (3 / 2 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (L_R : ℝ)
          ≤ (8 * (X : ℝ)) * (2 * (X : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul hRL2_4 hL_ub (Nat.cast_nonneg _) (by positivity)
        _ = 16 * ((X : ℝ) * (X : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = 16 * (X : ℝ) ^ (3 / 2 : ℝ) := by rw [hX32]
        _ ≤ 16 * (X : ℝ) ^ (9 / 5 : ℝ) := by linarith only [hX15]
        _ ≤ 16 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := le_mul_of_one_le_right (by positivity) hLq1
    have ht4 : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((q' : ℝ) * Lq) ≤ 8 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
      have hX95 : (X : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ) = (X : ℝ) ^ (9 / 5 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
        rw [← Real.rpow_add hX_pos]; norm_num
      calc (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((q' : ℝ) * Lq)
          ≤ (8 * (X : ℝ)) * ((X : ℝ) ^ (4 / 5 : ℝ) * Lq) :=
            mul_le_mul hRL2_4 (mul_le_mul_of_nonneg_right hq'_ub (by linarith)) (by positivity) (by positivity)
        _ = 8 * ((X : ℝ) * (X : ℝ) ^ (4 / 5 : ℝ)) * Lq := by ring
        _ = 8 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by rw [hX95]
    have hexp : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq)) =
        (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * (L_R : ℝ) +
        (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((H_R : ℝ) / (q' : ℝ)) * ((q' : ℝ) * Lq) +
        (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (L_R : ℝ) +
        (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ((q' : ℝ) * Lq) := by ring
    linarith only [hexp, ht1, ht2, ht3, ht4]
  have hdiag_tot : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (4 * (R : ℝ) * (L_R : ℝ)) ≤
      64 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := by
    have hHR_eq : (H_R : ℝ) = 2 * (R : ℝ) * (L_R : ℝ) := by dsimp only [H_R]; push_cast; ring
    have hX53 : (X : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ) = (X : ℝ) ^ (5 / 3 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (X : ℝ)]
      rw [← Real.rpow_add hX_pos]; norm_num
    have hRL2_4 : 4 * (R : ℝ) * (L_R : ℝ) ^ 2 ≤ 8 * (X : ℝ) := by linarith
    calc (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (4 * (R : ℝ) * (L_R : ℝ))
        = (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (2 * (H_R : ℝ)) := by rw [hHR_eq]; ring
      _ ≤ (8 * (X : ℝ)) * (2 * (4 * (X : ℝ) ^ (2 / 3 : ℝ))) :=
          mul_le_mul hRL2_4 (mul_le_mul_of_nonneg_left hHR_le (by norm_num)) (by positivity) (by positivity)
      _ = 64 * ((X : ℝ) * (X : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = 64 * (X : ℝ) ^ (5 / 3 : ℝ) := by rw [hX53]
      _ ≤ 64 * (X : ℝ) ^ (9 / 5 : ℝ) := by linarith only [hX18]
      _ ≤ 64 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq := le_mul_of_one_le_right (by positivity) hLq1
  have hX181 : (X : ℝ) ^ (9 / 5 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) ≤ (X : ℝ) ^ (91 / 50 : ℝ) := by
    rw [← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hX18_le : (X : ℝ) ^ (9 / 5 : ℝ) ≤ (X : ℝ) ^ (91 / 50 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hrhs : (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq) ^ 2 =
      10000 * (Real.sqrt C_div + 1) ^ 2 * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
    have hXsq : ((X : ℝ) ^ (91 / 100 : ℝ)) ^ 2 = (X : ℝ) ^ (91 / 50 : ℝ) := by
      rw [sq, ← Real.rpow_add hX_pos]; norm_num
    rw [mul_pow, mul_pow, mul_pow, hXsq, Real.sq_sqrt (by linarith)]
    ring
  rw [hrhs]
  have hC_sq : C_div + 1 ≤ (Real.sqrt C_div + 1) ^ 2 := by
    have h1 := Real.sq_sqrt hC_div_pos.le
    have h2 : 0 ≤ Real.sqrt C_div := Real.sqrt_nonneg C_div
    nlinarith only [h1, h2]
  have hsub1 : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * S_Bd ≤
      (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (4 * (R : ℝ) * (L_R : ℝ)) +
      2 * (C_div * (2 * (X : ℝ) ^ (1 / 100 : ℝ))) *
        ((4 * (R : ℝ) * (L_R : ℝ) ^ 2) *
          (16 * ((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq))) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_Bd_sq (show (0 : ℝ) ≤ 4 * (R : ℝ) * (L_R : ℝ) ^ 2 by positivity)
    have h2 : (C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ)) * S_vino ≤
        (C_div * (2 * (X : ℝ) ^ (1 / 100 : ℝ))) *
          (16 * ((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hH_pow hC_div_pos.le) hvino hS_vino_nn (by positivity)
    have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * (4 * (R : ℝ) * (L_R : ℝ) ^ 2) by positivity)
    linarith only [h1, h3]
  have hsub2 : 2 * (C_div * (2 * (X : ℝ) ^ (1 / 100 : ℝ))) *
        ((4 * (R : ℝ) * (L_R : ℝ) ^ 2) *
          (16 * ((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq))) ≤
      64 * C_div * 120 * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
    have hrew : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) *
          (16 * ((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq)) =
        16 * ((4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq))) := by ring
    rw [hrew]
    calc 2 * (C_div * (2 * (X : ℝ) ^ (1 / 100 : ℝ))) *
            (16 * ((4 * (R : ℝ) * (L_R : ℝ) ^ 2) * (((H_R : ℝ) / (q' : ℝ) + 1) * ((L_R : ℝ) + (q' : ℝ) * Lq))))
        ≤ 2 * (C_div * (2 * (X : ℝ) ^ (1 / 100 : ℝ))) * (16 * (120 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hterm_vino (by norm_num)) (by positivity)
      _ = 64 * C_div * 120 * ((X : ℝ) ^ (9 / 5 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ)) * Lq := by ring
      _ ≤ 64 * C_div * 120 * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
          have : 0 ≤ 64 * C_div * 120 * Lq := by positivity
          nlinarith only [hX181, this]
  have hdiag2 : 64 * (X : ℝ) ^ (9 / 5 : ℝ) * Lq ≤ 64 * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
    have : 0 ≤ 64 * Lq := by linarith
    nlinarith only [hX18_le, this]
  have hstep : (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * S_Bd ≤
      (64 + 64 * C_div * 120) * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
    linarith only [hsub1, hsub2, hdiag_tot, hdiag2]
  have hX_Lq_nn : 0 ≤ (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by positivity
  have hcoeff : 64 + 64 * C_div * 120 ≤ 10000 * (Real.sqrt C_div + 1) ^ 2 := by
    nlinarith only [hC_sq, hC_div_pos]
  calc (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * S_Bd
      ≤ (64 + 64 * C_div * 120) * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := hstep
    _ ≤ 10000 * (Real.sqrt C_div + 1) ^ 2 * (X : ℝ) ^ (91 / 50 : ℝ) * Lq := by
        have := mul_le_mul_of_nonneg_right hcoeff hX_Lq_nn
        linarith only [this]

/-- **Unified Vaughan Type I Bound** on large-`q` minor arcs (`X^(1/5) ≤ q ≤ X^(4/5)`):
for any `D ≤ X^(1/3)`, `|c d| ≤ B_c`, monotone `0 ≤ wt ≤ W`, `1 ≤ k`:
`‖vaughanTypeISum D X k α c wt‖ ≤ C_I * B_c * W * k * X^(93/100)`. -/
theorem vaughanTypeISum_bound :
    ∃ C_I : ℝ, 0 < C_I ∧ ∃ X_I : ℕ, 64 ≤ X_I ∧
      ∀ (X D k : ℕ) (α : ℝ) (q : ℕ) (a : ℤ)
        (c : GaussianInt → ℝ) (wt : ℕ → ℝ) (B_c W : ℝ),
        X_I ≤ X →
        1 ≤ k →
        (D : ℝ) ≤ Real.rpow (X : ℝ) (1 / 3 : ℝ) →
        1 ≤ q →
        Real.rpow (X : ℝ) (1 / 5 : ℝ) ≤ (q : ℝ) →
        (q : ℝ) ≤ Real.rpow (X : ℝ) (4 / 5 : ℝ) →
        Int.gcd a q = 1 →
        |α - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) →
        0 ≤ B_c → (∀ d ∈ gPrimaryBall D, |c d| ≤ B_c) →
        0 ≤ W →
        (∀ n, 1 ≤ n → n ≤ 2 * X → 0 ≤ wt n ∧ wt n ≤ W) →
        (∀ n₁ n₂, 1 ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ 2 * X → wt n₁ ≤ wt n₂) →
        ‖vaughanTypeISum D X k α c wt‖ ≤
          C_I * B_c * W * (k : ℝ) * Real.rpow (X : ℝ) (93 / 100 : ℝ) := by
  obtain ⟨C_div, hC_div_pos, hC_div⟩ := exists_gTau_rpow_bound
  refine ⟨10 ^ 10 * (Real.sqrt C_div + 1), by positivity, 1024, by norm_num,
    fun X D k α q a c wt B_c W hX hk hD_le hq hq_lb hq_ub hcop happrox hBc_nn hc_bd hW_nn hwt_bd hwt_mono => ?_⟩
  have hrpow_eq : ∀ x y : ℝ, Real.rpow x y = x ^ y := fun _ _ => rfl
  simp_rw [hrpow_eq] at hD_le hq_lb hq_ub ⊢
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1024 : (1024 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_cases hD0 : D = 0
  · subst hD0
    unfold vaughanTypeISum
    have hempty : gPrimaryBall 0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro d hd
      have hpos := (gnorm_pos_iff d).mpr (isPrimary_ne_zero (mem_gPrimaryBall.mp hd).1)
      have hle := (mem_gPrimaryBall.mp hd).2
      omega
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity
  have hD1 : 1 ≤ D := by omega
  have hq2 : 2 ≤ q := by
    have h32 : (2 : ℝ) ^ (5 : ℕ) ≤ (X : ℝ) := by norm_num; linarith
    have h1 := Real.rpow_le_rpow (by positivity) h32 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    have h2 : ((2 : ℝ) ^ (5 : ℕ)) ^ (1 / 5 : ℝ) = 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 5, ← Real.rpow_mul (by norm_num),
        show ((5 : ℕ) : ℝ) * (1 / 5 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hq2R : (2 : ℝ) ≤ (q : ℝ) := by linarith
    exact_mod_cast hq2R
  -- Reduce rational approximation for `2 * α`
  obtain ⟨q', a', hq'1, hq_le_2q', hq'_le_q, hcop', happrox'⟩ := two_mul_approx_reduced hq2 hcop happrox
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hq'_lb : (1 / 2 : ℝ) * (X : ℝ) ^ (1 / 5 : ℝ) ≤ (q' : ℝ) := by
    have : (q : ℝ) ≤ 2 * (q' : ℝ) := by exact_mod_cast hq_le_2q'
    linarith
  have hq'_ub : (q' : ℝ) ≤ (X : ℝ) ^ (4 / 5 : ℝ) :=
    (by exact_mod_cast hq'_le_q : (q' : ℝ) ≤ (q : ℝ)).trans hq_ub
  set Lq : ℝ := Real.log (q' : ℝ) + 1
  have hLq1 : (1 : ℝ) ≤ Lq := by dsimp only [Lq]; linarith [Real.log_nonneg (by exact_mod_cast hq'1 : (1 : ℝ) ≤ q')]
  -- Dyadic partition of `gPrimaryBall D` by `j = Nat.log 2 (gnorm d) ∈ range (Nat.log 2 D + 1)`
  let J : ℕ := Nat.log 2 D + 1
  let D_blk : ℕ → Finset GaussianInt := fun j =>
    (gPrimaryBall D).filter (fun d => Nat.log 2 (gnorm d) = j)
  have hmaps_j : ∀ d ∈ gPrimaryBall D, Nat.log 2 (gnorm d) ∈ Finset.range J := by
    intro d hd
    rw [Finset.mem_range]
    have hle := (mem_gPrimaryBall.mp hd).2
    have := Nat.log_mono_right (b := 2) hle
    dsimp only [J]; omega
  -- Bound each dyadic block `D_blk j`
  have hblk_bd : ∀ j ∈ Finset.range J,
      ‖∑ d ∈ D_blk j, ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
          ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
            ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖ ≤
        30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq) := by
    intro j hj
    set R : ℕ := 2 ^ j
    have hR_pos : 1 ≤ R := Nat.one_le_pow j 2 (by norm_num)
    have hR_le_D : R ≤ D := by
      have hj_le : j ≤ Nat.log 2 D := by rw [Finset.mem_range] at hj; dsimp only [J] at hj; omega
      exact (Nat.pow_le_pow_right (by norm_num) hj_le).trans (Nat.pow_log_le_self 2 (by omega))
    have hRR_le : (R : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := (by exact_mod_cast hR_le_D : (R : ℝ) ≤ D).trans hD_le
    set L_R : ℕ := Nat.sqrt (2 * X / R)
    have hRL2 : R * L_R ^ 2 ≤ 2 * X := by
      have h1 : L_R ^ 2 ≤ 2 * X / R := by simpa [sq] using Nat.sqrt_le (2 * X / R)
      exact (Nat.mul_le_mul_left R h1).trans (Nat.mul_div_le (2 * X) R)
    have hRL2R : (R : ℝ) * (L_R : ℝ) ^ 2 ≤ 2 * (X : ℝ) := by exact_mod_cast hRL2
    -- Per-`d` bound inside block `D_blk j`
    let B_d : GaussianInt → ℝ := fun d =>
      Real.sqrt ((L_R : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 L_R,
        minGeom (L_R : ℝ) (2 * (α * (gnorm d : ℝ)) * (h : ℝ)))
    have hper_d : ∀ d ∈ D_blk j,
        ‖((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
          ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
            ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖ ≤
          30 * B_c * W * (k : ℝ) * (L_R : ℝ) * B_d d := by
      intro d hd
      have hdb := (Finset.mem_filter.mp hd).1
      have hd_log := (Finset.mem_filter.mp hd).2
      have hdp := (mem_gPrimaryBall.mp hdb).1
      have hd_gn_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).mpr (isPrimary_ne_zero hdp)
      have hR_le_gn : R ≤ gnorm d := by dsimp only [R]; rw [← hd_log]; exact Nat.pow_log_le_self 2 (by omega)
      have hL_le : Nat.sqrt (2 * X / gnorm d) ≤ L_R :=
        Nat.sqrt_le_sqrt (Nat.div_le_div_left hR_le_gn (by omega))
      have hph_eq : ∀ w : GaussianInt, phase α (gnorm (d * w)) = phase (α * (gnorm d : ℝ)) (gnorm w) := by
        intro w; unfold phase; rw [gnorm_mul]; congr 1; push_cast; ring
      have hinner := norm_primaryBall_quad_sum_le hk (2 * X / gnorm d) L_R hL_le
        (α * (gnorm d : ℝ)) wt hW_nn
        (fun n hn1 hnle => hwt_bd n hn1 (hnle.trans (Nat.div_le_self _ _)))
        (fun n₁ n₂ h1 h12 h2 => hwt_mono n₁ n₂ h1 h12 (h2.trans (Nat.div_le_self _ _)))
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hrew_sum : (∑ w ∈ gPrimaryBall (2 * X / gnorm d),
          ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))) =
          ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
            ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase (α * (gnorm d : ℝ)) (gnorm w) :=
        Finset.sum_congr rfl fun w _ => by rw [hph_eq w]
      rw [hrew_sum]
      have hcd : |c d| * ‖gAngChar (2 * (k : ℤ)) d‖ ≤ B_c :=
        (mul_le_mul_of_nonneg_left (norm_gAngChar_le_one _ _) (abs_nonneg _)).trans
          (by rw [mul_one]; exact hc_bd d hdb)
      calc |c d| * ‖gAngChar (2 * (k : ℤ)) d‖ *
              ‖∑ w ∈ gPrimaryBall (2 * X / gnorm d),
                ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase (α * (gnorm d : ℝ)) (gnorm w)‖
          ≤ B_c * (30 * W * (k : ℝ) * (L_R : ℝ) * B_d d) :=
            mul_le_mul hcd hinner (norm_nonneg _) hBc_nn
        _ = 30 * B_c * W * (k : ℝ) * (L_R : ℝ) * B_d d := by ring
    -- Apply Cauchy–Schwarz over `d ∈ D_blk j` to bound `L_R * ∑ d ∈ D_blk j, B_d d`
    have hDblk_sub : D_blk j ⊆ gPrimaryBall (2 * R) := by
      intro d hd
      have hdb := (Finset.mem_filter.mp hd).1
      have hd_log := (Finset.mem_filter.mp hd).2
      have hlt : gnorm d < 2 ^ (j + 1) := by rw [← hd_log]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h2R : 2 ^ (j + 1) = 2 * R := by dsimp only [R]; rw [pow_succ]; ring
      exact mem_gPrimaryBall.mpr ⟨(mem_gPrimaryBall.mp hdb).1, by omega⟩
    have hDblk_card : (D_blk j).card ≤ 4 * R := by
      have h1 := Finset.card_le_card hDblk_sub
      have h2 := card_gPrimaryBall_le (2 * R)
      omega
    have hCS_blk : ((L_R : ℝ) * ∑ d ∈ D_blk j, B_d d) ^ 2 ≤
        (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ∑ d ∈ D_blk j, (B_d d) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (D_blk j) (fun _ => (1 : ℝ)) B_d
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
      have hcardR : ((D_blk j).card : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast hDblk_card
      calc ((L_R : ℝ) * ∑ d ∈ D_blk j, B_d d) ^ 2
          = (L_R : ℝ) ^ 2 * (∑ d ∈ D_blk j, B_d d) ^ 2 := by ring
        _ ≤ (L_R : ℝ) ^ 2 * (((D_blk j).card : ℝ) * ∑ d ∈ D_blk j, (B_d d) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ ≤ (L_R : ℝ) ^ 2 * ((4 * (R : ℝ)) * ∑ d ∈ D_blk j, (B_d d) ^ 2) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcardR (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
        _ = (4 * (R : ℝ) * (L_R : ℝ) ^ 2) * ∑ d ∈ D_blk j, (B_d d) ^ 2 := by ring
    -- Group `m = gnorm d * h ≤ H_R := 2 * R * L_R` in `∑ d ∈ D_blk j, (B_d d)^2`
    set H_R : ℕ := 2 * R * L_R
    have hHR_le : (H_R : ℝ) ≤ 4 * (X : ℝ) ^ (2 / 3 : ℝ) := by
      have hsq : (H_R : ℝ) ^ 2 ≤ 8 * (R : ℝ) * (X : ℝ) := by
        have h1 : (H_R : ℝ) = 2 * (R : ℝ) * (L_R : ℝ) := by dsimp only [H_R]; push_cast; ring
        rw [h1]; nlinarith [hRL2R, Nat.cast_nonneg (α := ℝ) R]
      have h8RX : 8 * (R : ℝ) * (X : ℝ) ≤ (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by
        have hX43 : (X : ℝ) ^ (1 / 3 : ℝ) * (X : ℝ) = (X : ℝ) ^ (4 / 3 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one (X : ℝ)]
          rw [← Real.rpow_add hX_pos]; norm_num
        have hsq23 : ((X : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (X : ℝ) ^ (4 / 3 : ℝ) := by
          rw [sq, ← Real.rpow_add hX_pos]; norm_num
        rw [mul_pow, hsq23]
        have h1 : (R : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ (4 / 3 : ℝ) := by
          rw [← hX43]; exact mul_le_mul_of_nonneg_right hRR_le hX_pos.le
        have : 0 ≤ (X : ℝ) ^ (4 / 3 : ℝ) := by positivity
        nlinarith only [h1, this]
      exact (sq_le_sq₀ (Nat.cast_nonneg H_R) (by positivity)).mp (hsq.trans h8RX)
    have hsum_Bd_sq : (∑ d ∈ D_blk j, (B_d d) ^ 2) ≤
        4 * (R : ℝ) * (L_R : ℝ) +
          2 * (C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ)) *
            ∑ m ∈ Finset.Icc 1 H_R, minGeom (L_R : ℝ) ((2 * α) * (m : ℝ)) := by
      have hsq_eq : ∀ d ∈ D_blk j, (B_d d) ^ 2 =
          (L_R : ℝ) + 2 * ∑ h ∈ Finset.Icc 1 L_R,
            minGeom (L_R : ℝ) ((2 * α) * ((gnorm d * h : ℕ) : ℝ)) := by
        intro d _
        dsimp only [B_d]
        rw [Real.sq_sqrt (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun _ _ => minGeom_nonneg (Nat.cast_nonneg _) _)))]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun h _ => ?_
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hsq_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hdiag : (∑ _d ∈ D_blk j, (L_R : ℝ)) ≤ 4 * (R : ℝ) * (L_R : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hDblk_card) (Nat.cast_nonneg L_R)
      -- Group pairs `(d, h) ∈ D_blk j ×ˢ Icc 1 L_R` by `m = gnorm d * h ∈ Icc 1 H_R`
      have hdouble : (∑ d ∈ D_blk j, ∑ h ∈ Finset.Icc 1 L_R,
            minGeom (L_R : ℝ) ((2 * α) * ((gnorm d * h : ℕ) : ℝ))) ≤
          (C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ)) *
            ∑ m ∈ Finset.Icc 1 H_R, minGeom (L_R : ℝ) ((2 * α) * (m : ℝ)) := by
        rw [← Finset.sum_product']
        have hmaps_m : ∀ p ∈ D_blk j ×ˢ Finset.Icc 1 L_R, gnorm p.1 * p.2 ∈ Finset.Icc 1 H_R := by
          intro ⟨d, h⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hd, hh⟩
          have hd_pos : 1 ≤ gnorm d := (gnorm_pos_iff d).mpr (isPrimary_ne_zero (mem_gPrimaryBall.mp (Finset.mem_filter.mp hd).1).1)
          have hd_le : gnorm d ≤ 2 * R := (mem_gPrimaryBall.mp (hDblk_sub hd)).2
          rw [Finset.mem_Icc] at hh ⊢
          exact ⟨Nat.mul_pos hd_pos hh.1, Nat.mul_le_mul hd_le hh.2⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_m, Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_le : m ≤ H_R := (Finset.mem_Icc.mp hm).2
        have hfib_card : (((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).card : ℝ) ≤
            C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ) := by
          have hinj : Set.InjOn Prod.fst
              (((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)) : Set (GaussianInt × ℕ)) := by
            intro ⟨d₁, h₁⟩ hp1 ⟨d₂, h₂⟩ hp2 hdeq
            dsimp only at hdeq
            subst hdeq
            have heq1 := (Finset.mem_filter.mp hp1).2
            have heq2 := (Finset.mem_filter.mp hp2).2
            have hd_pos : 0 < gnorm d₁ :=
              (gnorm_pos_iff d₁).mpr (isPrimary_ne_zero (mem_gPrimaryBall.mp
                (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).1).1).1)
            have hh_eq : h₁ = h₂ := Nat.eq_of_mul_eq_mul_left hd_pos (heq1.trans heq2.symm)
            exact Prod.ext rfl hh_eq
          have himg : ((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).image Prod.fst ⊆
              gDivisors (m : GaussianInt) := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨⟨d', h⟩, hp, rfl⟩
            have hp_f := Finset.mem_filter.mp hp
            have hd_p : IsPrimary d' := (mem_gPrimaryBall.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp_f.1).1).1).1
            refine mem_gDivisors.mpr ⟨by exact_mod_cast (by omega : m ≠ 0), hd_p, ?_⟩
            refine ⟨star d' * (h : GaussianInt), ?_⟩
            rw [← mul_assoc, mul_star_eq_gnorm, ← Nat.cast_mul, hp_f.2]
          have hcard_le : ((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).card ≤
              gTau (m : GaussianInt) := by
            unfold gTau
            calc ((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).card
                = (((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).image Prod.fst).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (gDivisors (m : GaussianInt)).card := Finset.card_le_card himg
          have htau := gTau_natCast_le_of_bound hC_div hm1
          rw [hrpow_eq] at htau
          have hmR_le : (m : ℝ) ≤ 4 * (X : ℝ) ^ (2 / 3 : ℝ) :=
            (by exact_mod_cast hm_le : (m : ℝ) ≤ (H_R : ℝ)).trans hHR_le
          calc (((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).card : ℝ)
              ≤ (gTau (m : GaussianInt) : ℝ) := by exact_mod_cast hcard_le
            _ ≤ C_div * (m : ℝ) ^ (1 / 100 : ℝ) := htau
            _ ≤ C_div * (4 * (X : ℝ) ^ (2 / 3 : ℝ)) ^ (1 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmR_le (by norm_num)) hC_div_pos.le
        have hconst : (∑ p ∈ (D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m),
            minGeom (L_R : ℝ) ((2 * α) * ((gnorm p.1 * p.2 : ℕ) : ℝ))) =
            (((D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m)).card : ℝ) *
              minGeom (L_R : ℝ) ((2 * α) * (m : ℝ)) := by
          have hval : ∀ p ∈ (D_blk j ×ˢ Finset.Icc 1 L_R).filter (fun p => gnorm p.1 * p.2 = m),
              minGeom (L_R : ℝ) ((2 * α) * ((gnorm p.1 * p.2 : ℕ) : ℝ)) =
                minGeom (L_R : ℝ) ((2 * α) * (m : ℝ)) := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        exact mul_le_mul_of_nonneg_right hfib_card (minGeom_nonneg (Nat.cast_nonneg L_R) _)
      rw [mul_assoc (2 : ℝ)]
      exact add_le_add hdiag (mul_le_mul_of_nonneg_left hdouble (by norm_num : (0 : ℝ) ≤ 2))
    -- Apply Vinogradov lemma on `2 * α` with `(a', q')` and combine exponents
    have hvino := vinogradov_minGeom_sum_le hq'1 hcop' happrox' H_R (Nat.cast_nonneg L_R)
    have hCS_final : ((L_R : ℝ) * ∑ d ∈ D_blk j, B_d d) ^ 2 ≤
        (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq) ^ 2 :=
      hCS_blk.trans (typeI_block_exponent_le hX hC_div_pos hR_pos hRL2R hHR_le hq'1 hq'_lb hq'_ub
        (Finset.sum_nonneg fun _ _ => minGeom_nonneg (Nat.cast_nonneg _) _) hsum_Bd_sq hvino)
    have hLS_bd : (L_R : ℝ) * ∑ d ∈ D_blk j, B_d d ≤
        100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq :=
      (sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _))
        (by positivity)).mp hCS_final
    calc ‖∑ d ∈ D_blk j, ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
            ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
              ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖
        ≤ ∑ d ∈ D_blk j, ‖((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
            ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
              ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ D_blk j, (30 * B_c * W * (k : ℝ) * (L_R : ℝ) * B_d d) := Finset.sum_le_sum hper_d
      _ = 30 * B_c * W * (k : ℝ) * ((L_R : ℝ) * ∑ d ∈ D_blk j, B_d d) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ 30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq) :=
          mul_le_mul_of_nonneg_left hLS_bd (by positivity)
  -- Sum over `J = Nat.log 2 D + 1` dyadic blocks and absorb `J * √Lq` into `X ^ (2 / 100)`
  unfold vaughanTypeISum
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_j]
  have hsum_J : ‖∑ j ∈ Finset.range J, ∑ d ∈ D_blk j,
        ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
          ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
            ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖ ≤
      (J : ℝ) * (30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq)) := by
    calc ‖_‖ ≤ ∑ j ∈ Finset.range J, ‖∑ d ∈ D_blk j,
            ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
              ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
                ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range J,
            (30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq)) :=
          Finset.sum_le_sum hblk_bd
      _ = (J : ℝ) * (30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq)) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hJ_le : (J : ℝ) ≤ 401 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have hD_leX : (D : ℝ) ≤ (X : ℝ) :=
      hD_le.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 3 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have hlogD : (Nat.log 2 D : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      by_cases hD2 : 2 ≤ D
      · exact (natLog2_le_two_log hD2).trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < D)) hD_leX) (by norm_num))
      · have hD1' : D = 1 := by omega
        subst hD1'
        simp only [Nat.log_one_right, Nat.cast_zero]
        exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg (by linarith))
    have hX200 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hlogX := log_le_200_rpow' hX_pos
    dsimp only [J]; push_cast; linarith
  have hsqrtLq : Real.sqrt Lq ≤ 201 * (X : ℝ) ^ (1 / 200 : ℝ) := by
    have hq'_leX : (q' : ℝ) ≤ (X : ℝ) :=
      hq'_ub.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (4 / 5 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]))
    have hLq_le : Lq ≤ 201 * (X : ℝ) ^ (1 / 200 : ℝ) := by
      have h1 : Real.log (q' : ℝ) ≤ Real.log (X : ℝ) := Real.log_le_log hq'_pos hq'_leX
      have h2 := log_le_200_rpow' hX_pos
      have hX200 : (1 : ℝ) ≤ (X : ℝ) ^ (1 / 200 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      dsimp only [Lq]; linarith
    have hsq : Real.sqrt Lq ≤ Lq := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    linarith
  have hX_comb : (X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ) ≤
      (X : ℝ) ^ (93 / 100 : ℝ) := by
    rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  calc ‖∑ j ∈ Finset.range J, ∑ d ∈ D_blk j,
          ((c d : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) d *
            ∑ w ∈ gPrimaryBall (2 * X / gnorm d),
              ((wt (gnorm w) : ℝ) : ℂ) * gAngChar (2 * (k : ℤ)) w * phase α (gnorm (d * w))‖
      ≤ (J : ℝ) * (30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) * Real.sqrt Lq)) :=
        hsum_J
    _ ≤ (401 * (X : ℝ) ^ (1 / 200 : ℝ)) *
          (30 * B_c * W * (k : ℝ) * (100 * (Real.sqrt C_div + 1) * (X : ℝ) ^ (91 / 100 : ℝ) *
            (201 * (X : ℝ) ^ (1 / 200 : ℝ)))) := by
        refine mul_le_mul hJ_le ?_ (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hsqrtLq (by positivity)
    _ = (401 * 30 * 100 * 201) * (Real.sqrt C_div + 1) * B_c * W * (k : ℝ) *
          ((X : ℝ) ^ (1 / 200 : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) * (X : ℝ) ^ (1 / 200 : ℝ)) := by ring
    _ ≤ (401 * 30 * 100 * 201) * (Real.sqrt C_div + 1) * B_c * W * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hX_comb (by positivity)
    _ ≤ 10 ^ 10 * (Real.sqrt C_div + 1) * B_c * W * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by
        have h1 : (401 * 30 * 100 * 201 : ℝ) ≤ 10 ^ 10 := by norm_num
        have hnn : 0 ≤ (Real.sqrt C_div + 1) * B_c * W * (k : ℝ) * (X : ℝ) ^ (93 / 100 : ℝ) := by positivity
        nlinarith only [h1, hnn]

end

end GaussianNormMinor
