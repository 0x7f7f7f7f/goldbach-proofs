import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Model3

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Cuts.Taskd7633dd858178f9bdbc49612。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

/-
Five-power theorem and proof due to Andrew D. Droll and contributors. Copyright 2026 the authors of goldbach-frontier.
Source https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/c4d6a49c122f7540282d9234887f505c7c3e7476
Apache License, Version 2.0. See https://www.apache.org/licenses/LICENSE-2.0
Upstream notices https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/c4d6a49c122f7540282d9234887f505c7c3e7476/NOTICE
Adaptations here cover version 4.36.0, real progression endpoints, the character estimate from short intervals, and the six-to-five implication.
The short-interval result is due to the FrontierSqrtModulusArcBand contributors in CGandGameEngineLearner/goldbach-proofs.
Dirichlet GRH is provided by Levent Alpöge and Claude, with the formalization from grh-lean.
-/

section

namespace Goldbach
open Finset GoldbachWindow GoldbachFivePower.Window
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem majorArc_log_one_le {q X : ℝ} (hq : 1 ≤ q) (hX : 2 ≤ X) :
    1 ≤ Real.log (2 * q * X) := by
  apply (Real.le_log_iff_exp_le (by positivity)).2
  exact Real.exp_one_lt_three.le.trans (by
    have h := mul_le_mul_of_nonneg_right hq (show 0 ≤ X by linarith)
    nlinarith only [h, hX])

set_option maxHeartbeats 4000000 in
theorem majorArc_log_product_bound (q N : ℕ) [NeZero q] (hN : 2 ≤ N) :
    (Nat.log 2 N : ℝ) * Real.log q ≤ 8 * Real.log (2 * q * N) ^ 2 := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let L := Real.log (2 * (q : ℝ) * N)
  have hL := majorArc_log_one_le hq hn
  have hqn : (q : ℝ) * N ≥ N := le_mul_of_one_le_left (Nat.cast_nonneg _) hq
  have hnq : (q : ℝ) * N ≥ q := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
  have hNlog : Real.log N ≤ L := Real.log_le_log (by positivity : 0 < (N : ℝ)) (by linarith)
  have hqlog : Real.log q ≤ L := Real.log_le_log (by positivity : 0 < (q : ℝ)) (by linarith)
  have hnat := natLog_two_mul_log_two_le N (by omega)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hs := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)
  have hk : (Nat.log 2 N : ℝ) ≤ 2 * L := by linarith only [hs, hnat, hNlog]
  calc
    _ ≤ (2 * L) * L := mul_le_mul hk hqlog (Real.log_natCast_nonneg _) (by
      change 0 ≤ 2 * Real.log (2 * (q : ℝ) * N)
      linarith)
    _ ≤ 8 * L ^ 2 := by nlinarith only [sq_nonneg L]

set_option maxHeartbeats 4000000 in
theorem majorArc_character_bound (_H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (N : ℕ) (β : ℝ),
      2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤
        K * Real.sqrt N * Real.sqrt (1 + (N : ℝ) * |β|) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨C,hC,hms⟩ := ms_all
  refine ⟨Real.sqrt (192*C) + 1, by positivity, ?_⟩
  intro q _ χ N β hN _
  let T := 1 + (N : ℝ) * |β|
  let L := Real.log (2 * (q : ℝ) * N)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hT : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have hL : 1 ≤ L := majorArc_log_one_le (by exact_mod_cast NeZero.pos q) hn
  obtain ⟨h,hh,hhN,hbox,hscale⟩ := choose_length hN β
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hbig : (↑(N + 1 + h) : ℝ) ≤ 3 * (N : ℝ) := by
    exact_mod_cast (show N + 1 + h ≤ 3 * N by omega)
  have hsum : (∑ m ∈ range (N + 1 + h), ‖moving (N+1) h (coeff χ) m‖ ^ 2) ≤
      C * (N : ℝ) * h * L ^ 4 := by
    have hw : (fun k : ℕ => (ArithmeticFunction.vonMangoldt k : ℂ)) = vM := rfl
    simpa only [moving_eq, hw, L] using hms N q h χ hN hh hhN
  have hmult := (poly_sq (moving (N+1) h (coeff χ)) (N+1+h) β).trans
    (mul_le_mul hbig hsum (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [poly_moving_mul, norm_mul, mul_pow] at hmult
  have hlower : (h : ℝ) / 2 ≤ ‖poly h (fun _ => 1) β‖ := by
    rcases hbox with Hone | Ht
    · subst h
      norm_num [poly, GoldbachFourthMoment.phase]
    · exact GoldbachFivePower.Window.box_lower Ht
  have h0 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlower 2)
    (sq_nonneg ‖poly (N+1) (coeff χ) β‖)).trans hmult
  have hu := window_algebra (norm_nonneg _) (Nat.cast_nonneg _) hhR
    (zero_le_one.trans hT) hC.le hscale h0
  have hbudget : 1 ≤ Real.sqrt N * Real.sqrt T * L ^ 2 := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (Real.one_le_sqrt.mpr hT))
      (one_le_pow₀ hL)
  rw [poly_centered]
  calc
    _ ≤ ‖poly (N+1) (coeff χ) β‖ + ‖coeff χ 0‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (192*C) * Real.sqrt N * Real.sqrt T * L ^ 2 + 1 := by
      exact add_le_add hu (coeff_zero_norm χ)
    _ ≤ Real.sqrt (192*C) * Real.sqrt N * Real.sqrt T * L ^ 2 +
          Real.sqrt N * Real.sqrt T * L ^ 2 := add_le_add le_rfl hbudget
    _ = _ := by change _ = (Real.sqrt (192*C)+1) * Real.sqrt N * Real.sqrt T * L^2; ring
end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem twisted_coprime_part_bound {q a : ℕ} [NeZero q] (ha : a.Coprime q)
    (N : ℕ) (β E : ℝ)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖expSum (fun n => vM n * χ (n : ZMod q)) N β -
        (if χ = 1 then expSum (fun _ => 1) N β else 0)‖ ≤ E) :
    ‖(∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))) -
      muOverPhi q * expSum (fun _ => 1) N β‖ ≤ Real.sqrt q.totient * E := by
  let w (x : ZMod q) := ZMod.stdAddChar ((a : ZMod q) * x)
  let U := ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * ((a : ℝ) / q + β))
  let V := expSum (fun _ => 1) N β
  let D (χ : DirichletCharacter ℂ q) :=
    expSum (fun n => vM n * χ (n : ZMod q)) N β - (if χ = 1 then V else 0)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hCoeff : gcoef w 1 = ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    simp only [gcoef, MulChar.one_apply_coe, one_mul, w]
    rw [← hu]
    exact sum_units_stdAddChar_mul q u
  have hMain : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * (if χ = 1 then V else 0)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) * V := by
    simp [mul_ite, hCoeff]
  have hExpand : (∑ χ : DirichletCharacter ℂ q,
      gcoef w χ * expSum (fun n => vM n * χ (n : ZMod q)) N β) = (q.totient : ℂ) * U := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ Icc 1 N,
          (vM n * e (n * β)) * (χ (n : ZMod q) * gcoef w χ) := by
        simp only [expSum, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ n ∈ Icc 1 N, (vM n * e (n * β)) *
          ∑ χ : DirichletCharacter ℂ q, χ (n : ZMod q) * gcoef w χ := by
        rw [sum_comm]
        simp only [mul_sum]
      _ = _ := by
        simp_rw [sum_char_natCast_mul_gcoef]
        dsimp only [U]
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun n _ => ?_
        by_cases hn : n.Coprime q
        · simp only [if_pos hn, w, stdAddChar_mul_natCast, mul_add, e_add]
          ring
        · simp [hn]
  have hCentered : (∑ χ : DirichletCharacter ℂ q, gcoef w χ * D χ) =
      (q.totient : ℂ) * (U - muOverPhi q * V) := by
    simp only [D, mul_sub, sum_sub_distrib, hExpand, hMain]
    unfold muOverPhi
    field_simp
  have h := norm_sum_gcoef_mul_le w (fun z => (norm_stdAddChar q _).le) D E hE
  rw [hCentered, norm_mul, Complex.norm_natCast, mul_assoc] at h
  exact (mul_le_mul_iff_right₀ hφ).mp h

set_option maxHeartbeats 4000000 in
theorem majorArcSqrtBound_log_sq (H : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q a N : ℕ) (β : ℝ), 0 < q → a.Coprime q → 2 ≤ N → |β| ≤ 1 / 2 →
      ‖expSum vM N ((a : ℝ) / q + β) - muOverPhi q * expSum (fun _ => 1) N β‖ ≤
        K * Real.sqrt (1 + (N : ℝ) * |β|) * Real.sqrt ((q : ℝ) * N) * Real.log (2 * q * N) ^ 2 := by
  obtain ⟨K, hK, hChar⟩ := majorArc_character_bound H
  refine ⟨K + 8, by positivity, ?_⟩
  intro q a N β hq ha hN hβ
  have : NeZero q := ⟨hq.ne'⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  let θ := (a : ℝ) / q + β
  let T := Real.sqrt (1 + (N : ℝ) * |β|)
  let Q := Real.sqrt ((q : ℝ) * N)
  let L := Real.log (2 * (q : ℝ) * N)
  let E := K * Real.sqrt N * T * L ^ 2
  let U := ∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vM n * e (n * θ)
  let V := muOverPhi q * expSum (fun _ => 1) N β
  let B := ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Coprime q), vM n * e (n * θ)
  have hU : ‖U - V‖ ≤ Real.sqrt q.totient * E :=
    twisted_coprime_part_bound ha N β E (fun χ => hChar q χ N β hN hβ)
  have hφ : Real.sqrt (q.totient : ℝ) * Real.sqrt (N : ℝ) ≤ Q := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le q))
      (Nat.cast_nonneg N))
  have hU' : ‖U - V‖ ≤ K * T * Q * L ^ 2 := by
    refine hU.trans ?_
    calc
      _ = (K * T * L ^ 2) * (Real.sqrt q.totient * Real.sqrt N) := by dsimp only [E]; ring
      _ ≤ (K * T * L ^ 2) * Q := mul_le_mul_of_nonneg_left hφ (by positivity)
      _ = _ := by ring
  have hB : ‖B‖ ≤ 8 * T * Q * L ^ 2 := by
    refine ((norm_noncoprime_part_le q hq N θ).trans (majorArc_log_product_bound q N hN)).trans ?_
    have hT : 1 ≤ T := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity))
    have hQ : 1 ≤ Q := Real.one_le_sqrt.mpr
      (one_le_mul_of_one_le_of_one_le hqR (by linarith only [hNR]))
    have h := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hT hQ)
      (show 0 ≤ 8 * L ^ 2 by positivity)
    nlinarith only [h]
  have hSplit : expSum vM N θ = U + B :=
    (sum_filter_add_sum_filter_not (Icc 1 N) (fun n => n.Coprime q) (fun n => vM n * e (n * θ))).symm
  change ‖expSum vM N θ - V‖ ≤ (K + 8) * T * Q * L ^ 2
  rw [hSplit, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hU' hB).trans_eq (by ring))

end Goldbach

end

section

namespace Goldbach

namespace ModelMajor

open Finset

set_option maxHeartbeats 4000000 in
theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem e_eq_exp_I_mul (x : ℝ) :
    e x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold e
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

set_option maxHeartbeats 4000000 in
theorem e_natCast (n : ℕ) : e (n : ℝ) = 1 := by
  have h : e (n : ℝ) = Complex.exp ((n : ℂ) * (2 * Real.pi * Complex.I)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_nat_mul_two_pi_mul_I]

set_option maxHeartbeats 4000000 in
theorem e_natCast_add (n : ℕ) (y : ℝ) : e ((n : ℝ) + y) = e y := by
  rw [e_add, e_natCast, one_mul]

set_option maxHeartbeats 4000000 in
theorem e_nat_mul (k : ℕ) (x : ℝ) : e ((k : ℝ) * x) = e x ^ k := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 4000000 in
theorem norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have e2 : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [e_eq_exp_I_mul, Complex.norm_exp_I_mul_ofReal_sub_one, e2, Real.norm_eq_abs, abs_mul,
    abs_two]

set_option maxHeartbeats 4000000 in
theorem norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [norm_e_sub_one]
  have h : |Real.sin (Real.pi * x)| ≤ |Real.pi * x| := Real.abs_sin_le_abs
  rw [abs_mul, abs_of_pos Real.pi_pos] at h
  linarith

set_option maxHeartbeats 4000000 in
theorem geom_Icc_mul (z : ℂ) (K : ℕ) :
    (∑ k ∈ Icc 1 K, z ^ k) * (z - 1) = z ^ (K + 1) - z := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1), add_mul, ih]
    ring

set_option maxHeartbeats 4000000 in
theorem norm_geom_mul_le (z : ℂ) (hz : ‖z‖ = 1) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, z ^ k‖ * ‖z - 1‖ ≤ 2 := by
  rw [← norm_mul, geom_Icc_mul]
  calc ‖z ^ (K + 1) - z‖ ≤ ‖z ^ (K + 1)‖ + ‖z‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, hz, one_pow]
        norm_num

set_option maxHeartbeats 4000000 in
theorem two_mul_le_sin_pi (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    2 * y ≤ Real.sin (Real.pi * y) := by
  have hpi := Real.pi_pos
  have h := Real.mul_le_sin (x := Real.pi * y) (mul_nonneg hpi.le hy0)
    (by have := mul_le_mul_of_nonneg_left hy1 hpi.le; linarith)
  have e1 : 2 / Real.pi * (Real.pi * y) = 2 * y := by
    rw [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [e1] at h
  exact h

set_option maxHeartbeats 4000000 in
theorem two_mul_mul_le_sin_pi (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    2 * x * (1 - x) ≤ Real.sin (Real.pi * x) := by
  rcases le_total x (1 / 2) with h | h
  · have hj := two_mul_le_sin_pi x h0 h
    nlinarith [mul_nonneg h0 h0]
  · have hj := two_mul_le_sin_pi (1 - x) (by linarith) (by linarith)
    have e2 : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [e2] at hj
    nlinarith [sq_nonneg (1 - x)]

set_option maxHeartbeats 4000000 in
theorem two_abs_le_abs_sin_pi (x : ℝ) (hx : |x| ≤ 1 / 2) :
    2 * |x| ≤ |Real.sin (Real.pi * x)| := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    exact (two_mul_le_sin_pi x h h2).trans (le_abs_self _)
  · rw [abs_of_nonpos h]
    have h3 := two_mul_le_sin_pi (-x) (by linarith) (by linarith)
    have e2 : Real.sin (Real.pi * -x) = -Real.sin (Real.pi * x) := by
      rw [mul_neg, Real.sin_neg]
    rw [e2] at h3
    exact h3.trans (neg_le_abs _)

set_option maxHeartbeats 4000000 in
theorem norm_geom_e_le (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, e x ^ k‖ ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
  have hS := norm_geom_mul_le (e x) (norm_e x) K
  rw [norm_e_sub_one] at hS
  have hJ := two_mul_mul_le_sin_pi x h0.le h1.le
  have h1x : 0 < 1 - x := by linarith
  have hpos : 0 < x * (1 - x) := mul_pos h0 h1x
  have habs : 2 * x * (1 - x) ≤ |Real.sin (Real.pi * x)| := hJ.trans (le_abs_self _)
  have hS0 : 0 ≤ ‖∑ k ∈ Icc 1 K, e x ^ k‖ := norm_nonneg _
  have key : ‖∑ k ∈ Icc 1 K, e x ^ k‖ * (4 * (x * (1 - x))) ≤ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left habs hS0]
  have hx : x ≠ 0 := h0.ne'
  have hx1 : 1 - x ≠ 0 := h1x.ne'
  have e3 : 1 / (2 * x) + 1 / (2 * (1 - x)) = 2 / (4 * (x * (1 - x))) := by
    field
  have h4 : (0 : ℝ) < 4 * (x * (1 - x)) := mul_pos (by norm_num) hpos
  rw [e3, le_div_iff₀ h4]
  exact key

set_option maxHeartbeats 4000000 in
theorem norm_geom_e_le_res (Qr R t : ℝ) (hQ : 0 < Qr) (hR1 : 1 ≤ R) (hR2 : R ≤ Qr - 1)
    (ht : |t| ≤ 1 / (2 * Qr)) (K : ℕ) :
    ‖∑ k ∈ Icc 1 K, e (R / Qr + t) ^ k‖ ≤ Qr / R + Qr / (Qr - R) := by
  have hR0 : 0 < R := by linarith
  have hQR : 0 < Qr - R := by linarith
  have hv : 1 / (2 * Qr) = 1 / Qr / 2 := by ring
  rw [hv] at ht
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have hinv : 0 < 1 / Qr := one_div_pos.mpr hQ
  have hu : 1 / Qr ≤ R / Qr := div_le_div_of_nonneg_right hR1 hQ.le
  have hu' : 1 / Qr ≤ (Qr - R) / Qr := div_le_div_of_nonneg_right (by linarith) hQ.le
  have he : (Qr - R) / Qr = 1 - R / Qr := by rw [sub_div, div_self hQ.ne']
  have hupos : 0 < R / Qr := div_pos hR0 hQ
  have hu'pos : 0 < (Qr - R) / Qr := div_pos hQR hQ
  have hx0 : 0 < R / Qr + t := by linarith
  have hx1 : R / Qr + t < 1 := by linarith
  have h2x : R / Qr ≤ 2 * (R / Qr + t) := by linarith
  have h2x' : (Qr - R) / Qr ≤ 2 * (1 - (R / Qr + t)) := by linarith
  have hgeom := norm_geom_e_le (R / Qr + t) hx0 hx1 K
  have b1 : 1 / (2 * (R / Qr + t)) ≤ Qr / R := by
    have h := one_div_le_one_div_of_le hupos h2x
    rwa [one_div_div] at h
  have b2 : 1 / (2 * (1 - (R / Qr + t))) ≤ Qr / (Qr - R) := by
    have h := one_div_le_one_div_of_le hu'pos h2x'
    rwa [one_div_div] at h
  linarith

set_option maxHeartbeats 4000000 in
theorem e_mul_major (d k a q : ℕ) (hq : 0 < q) (β : ℝ) :
    e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) =
      e (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) ^ k := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv : ((d * a : ℕ) : ℝ) =
      (q : ℝ) * ((d * a / q : ℕ) : ℝ) + ((d * a % q : ℕ) : ℝ) := by
    have h := Nat.div_add_mod (d * a) q
    exact_mod_cast h.symm
  have h1 : (d : ℝ) * (a : ℝ) / q =
      ((d * a / q : ℕ) : ℝ) + ((d * a % q : ℕ) : ℝ) / q := by
    rw [← Nat.cast_mul d a, hdiv, add_div, mul_div_cancel_left₀ _ hq']
  have h2 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
      ((k * (d * a / q) : ℕ) : ℝ) +
        (k : ℝ) * (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) := by
    have e1 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
        (k : ℝ) * ((d : ℝ) * (a : ℝ) / q) + (k : ℝ) * ((d : ℝ) * β) := by
      push_cast
      ring
    rw [e1, h1]
    push_cast
    ring
  rw [h2, e_natCast_add, e_nat_mul]

set_option maxHeartbeats 4000000 in
theorem norm_major_not_dvd (Q0 q a d K : ℕ) (β : ℝ) (hq : 0 < q) (hcop : Nat.Coprime a q)
    (hd1 : 1 ≤ d) (hdQ : d ≤ Q0) (hqd : ¬ q ∣ d) (hβ : |β| ≤ 1 / (2 * (q : ℝ) * Q0)) :
    ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β))‖ ≤
      (q : ℝ) / ((d * a % q : ℕ) : ℝ) + (q : ℝ) / ((q : ℝ) - ((d * a % q : ℕ) : ℝ)) := by
  have hrq : d * a % q < q := Nat.mod_lt _ hq
  have hr0 : 0 < d * a % q := by
    rcases Nat.eq_zero_or_pos (d * a % q) with h | h
    · exact absurd ((Nat.Coprime.symm hcop).dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h)) hqd
    · exact h
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hQ0' : (Q0 : ℝ) ≠ 0 := hQ0pos.ne'
  have hR1 : (1 : ℝ) ≤ ((d * a % q : ℕ) : ℝ) := Nat.one_le_cast.mpr hr0
  have hR2 : ((d * a % q : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
    have h : ((d * a % q + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hrq)
    push_cast at h
    linarith
  have ht : |(d : ℝ) * β| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    calc (d : ℝ) * |β| ≤ (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) :=
          mul_le_mul (Nat.cast_le.mpr hdQ) hβ (abs_nonneg β) hQ0pos.le
      _ = 1 / (2 * (q : ℝ)) := by
          rw [mul_one_div, mul_comm (2 * (q : ℝ)) (Q0 : ℝ), ← div_div, div_self hQ0']
  have hsum : ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) =
      ∑ k ∈ Icc 1 K, e (((d * a % q : ℕ) : ℝ) / q + (d : ℝ) * β) ^ k :=
    sum_congr rfl (fun k _ => e_mul_major d k a q hq β)
  rw [hsum]
  exact norm_geom_e_le_res (q : ℝ) _ _ hqpos hR1 hR2 ht K

set_option maxHeartbeats 4000000 in
theorem sum_Icc_add {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n t : ℕ) :
    ∑ m ∈ Icc 1 (n + t), g m = ∑ m ∈ Icc 1 n, g m + ∑ j ∈ range t, g (n + j + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, sum_Icc_succ_top (by omega : 1 ≤ n + t + 1), ih, sum_range_succ, add_assoc]

set_option maxHeartbeats 4000000 in
noncomputable def blockFactor (d : ℕ) (β : ℝ) : ℂ :=
  ∑ j ∈ range d, e (((j : ℝ) + 1 - (d : ℝ)) * β)

set_option maxHeartbeats 4000000 in
theorem sum_Icc_mul_eq (d : ℕ) (β : ℝ) (K : ℕ) :
    ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β) =
      blockFactor d β * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e1 : d * (K + 1) = d * K + d := by ring
    have hblock : ∑ j ∈ range d, e (((d * K + j + 1 : ℕ) : ℝ) * β) =
        blockFactor d β * e (((d * (K + 1) : ℕ) : ℝ) * β) := by
      unfold blockFactor
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      rw [← e_add]
      congr 1
      push_cast
      ring
    calc ∑ m ∈ Icc 1 (d * (K + 1)), e ((m : ℝ) * β)
        = ∑ m ∈ Icc 1 (d * K + d), e ((m : ℝ) * β) := by rw [e1]
      _ = ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β) +
            ∑ j ∈ range d, e (((d * K + j + 1 : ℕ) : ℝ) * β) :=
          sum_Icc_add (fun m : ℕ => e ((m : ℝ) * β)) (d * K) d
      _ = blockFactor d β * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) +
            blockFactor d β * e (((d * (K + 1) : ℕ) : ℝ) * β) := by rw [ih, hblock]
      _ = blockFactor d β * ∑ k ∈ Icc 1 (K + 1), e (((d * k : ℕ) : ℝ) * β) := by
          rw [sum_Icc_succ_top (by omega : 1 ≤ K + 1)]
          ring

set_option maxHeartbeats 4000000 in
theorem norm_sub_blockFactor_le (d : ℕ) (β : ℝ) :
    ‖(d : ℂ) - blockFactor d β‖ ≤ (d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|)) := by
  unfold blockFactor
  have e2 : (d : ℂ) = ∑ _j ∈ range d, (1 : ℂ) := by
    rw [sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [e2, ← sum_sub_distrib]
  calc ‖∑ j ∈ range d, ((1 : ℂ) - e (((j : ℝ) + 1 - (d : ℝ)) * β))‖
      ≤ ∑ j ∈ range d, ‖(1 : ℂ) - e (((j : ℝ) + 1 - (d : ℝ)) * β)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ range d, 2 * Real.pi * ((d : ℝ) * |β|) := by
        apply sum_le_sum
        intro j hj
        have hj' : j < d := mem_range.mp hj
        rw [norm_sub_rev]
        refine (norm_e_sub_one_le _).trans ?_
        have h1 : |((j : ℝ) + 1 - (d : ℝ)) * β| ≤ (d : ℝ) * |β| := by
          rw [abs_mul]
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg β)
          have hjd : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hj'
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          rw [abs_le]
          constructor <;> linarith
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|)) := by
        rw [sum_const, card_range, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
theorem block_compare_sharp (d : ℕ) (β : ℝ) (hdβ : |(d : ℝ) * β| ≤ 1 / 2) (K : ℕ) :
    ‖(d : ℂ) * ∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 (d * K), e ((m : ℝ) * β)‖ ≤ Real.pi * (d : ℝ) := by
  rw [sum_Icc_mul_eq, ← sub_mul, norm_mul]
  have hG := norm_sub_blockFactor_le d β
  have hT : ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ * ((d : ℝ) * |β|) ≤ 1 / 2 := by
    have hpow : ∀ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β) = e ((d : ℝ) * β) ^ k := by
      intro k _
      rw [← e_nat_mul]
      congr 1
      push_cast
      ring
    rw [sum_congr rfl hpow]
    have h1 := norm_geom_mul_le (e ((d : ℝ) * β)) (norm_e _) K
    rw [norm_e_sub_one] at h1
    have h2 := two_abs_le_abs_sin_pi ((d : ℝ) * β) hdβ
    have h3 : |(d : ℝ) * β| = (d : ℝ) * |β| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    rw [h3] at h2
    have hn := norm_nonneg (∑ k ∈ Icc 1 K, e ((d : ℝ) * β) ^ k)
    nlinarith [mul_le_mul_of_nonneg_left h2 hn]
  have hT0 := norm_nonneg (∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β))
  have hpi := Real.pi_pos
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  calc ‖(d : ℂ) - blockFactor d β‖ * ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖
      ≤ ((d : ℝ) * (2 * Real.pi * ((d : ℝ) * |β|))) *
          ‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ :=
        mul_le_mul_of_nonneg_right hG hT0
    _ = 2 * Real.pi * (d : ℝ) *
          (‖∑ k ∈ Icc 1 K, e (((d * k : ℕ) : ℝ) * β)‖ * ((d : ℝ) * |β|)) := by ring
    _ ≤ 2 * Real.pi * (d : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = Real.pi * (d : ℝ) := by ring

set_option maxHeartbeats 4000000 in
theorem block_compare_sharp_full (d : ℕ) (hd : 0 < d) (β : ℝ) (hdβ : |(d : ℝ) * β| ≤ 1 / 2)
    (N : ℕ) :
    ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖ ≤ (Real.pi + 1) * (d : ℝ) := by
  have h1 := block_compare_sharp d β hdβ (N / d)
  have hN : d * (N / d) + N % d = N := Nat.div_add_mod N d
  have h2 : ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) =
      ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β) +
        ∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β) := by
    have h := sum_Icc_add (fun m : ℕ => e ((m : ℝ) * β)) (d * (N / d)) (N % d)
    rw [hN] at h
    exact h
  have h3 : ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ ≤ (d : ℝ) := by
    calc ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖
        ≤ ∑ j ∈ range (N % d), ‖e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := norm_sum_le _ _
      _ = ∑ _j ∈ range (N % d), (1 : ℝ) := sum_congr rfl (fun j _ => norm_e _)
      _ = ((N % d : ℕ) : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.mod_lt N hd).le
  rw [h2]
  calc _ = ‖((d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
            ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β)) -
            ∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := by
          congr 1
          ring
    _ ≤ ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
            ∑ m ∈ Icc 1 (d * (N / d)), e ((m : ℝ) * β)‖ +
          ‖∑ j ∈ range (N % d), e (((d * (N / d) + j + 1 : ℕ) : ℝ) * β)‖ := norm_sub_le _ _
    _ ≤ Real.pi * (d : ℝ) + (d : ℝ) := add_le_add h1 h3
    _ = (Real.pi + 1) * (d : ℝ) := by ring

set_option maxHeartbeats 4000000 in
theorem norm_major_dvd (w : ℝ) (d q a N : ℕ) (β : ℝ) (hd : 0 < d) (hq : 0 < q) (hqd : q ∣ d)
    (hdβ : |(d : ℝ) * β| ≤ 1 / 2) :
    ‖(w : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) -
        ((w / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β‖ ≤ |w| * (Real.pi + 1) := by
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : ∀ k ∈ Icc 1 (N / d),
      e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) = e (((d * k : ℕ) : ℝ) * β) := by
    intro k _
    obtain ⟨c, hc⟩ := hqd
    have hqq : (q : ℝ) * ((a : ℝ) / q) = (a : ℝ) := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hq']
    have h2 : ((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β) =
        ((c * k * a : ℕ) : ℝ) + ((d * k : ℕ) : ℝ) * β := by
      rw [hc]
      push_cast
      linear_combination ((c : ℝ) * (k : ℝ)) * hqq
    rw [h2, e_natCast_add]
  have hE : expSum (fun _ => 1) N β = ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) := by
    unfold expSum
    exact sum_congr rfl (fun m _ => one_mul _)
  have hw : ((w / (d : ℝ) : ℝ) : ℂ) * (d : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_natCast d, ← Complex.ofReal_mul, div_mul_cancel₀ _ hd']
  have hfac : (w : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
      ((w / (d : ℝ) : ℝ) : ℂ) * ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) =
      ((w / (d : ℝ) : ℝ) : ℂ) * ((d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
        ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)) := by
    rw [mul_sub, ← mul_assoc, hw]
  rw [sum_congr rfl h1, hE, hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hdpos]
  have hC := block_compare_sharp_full d hd β hdβ N
  calc |w| / (d : ℝ) * ‖(d : ℂ) * ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * β) -
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖
      ≤ |w| / (d : ℝ) * ((Real.pi + 1) * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hC (div_nonneg (abs_nonneg w) hdpos.le)
    _ = |w| * (Real.pi + 1) := by field

end ModelMajor

end Goldbach

end

section

namespace Goldbach

namespace ModelMajor

open Finset

set_option maxHeartbeats 4000000 in
noncomputable def resBound (q r : ℕ) : ℝ :=
  (q : ℝ) / (r : ℝ) + (q : ℝ) / ((q : ℝ) - (r : ℝ))

set_option maxHeartbeats 4000000 in
theorem resBound_nonneg (q r : ℕ) (hr : r ≤ q) : 0 ≤ resBound q r := by
  unfold resBound
  have h : (r : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hr
  have h1 : 0 ≤ (q : ℝ) / (r : ℝ) := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg r)
  have h2 : 0 ≤ (q : ℝ) / ((q : ℝ) - (r : ℝ)) :=
    div_nonneg (Nat.cast_nonneg q) (by linarith)
  linarith

set_option maxHeartbeats 4000000 in
theorem sum_range_mul_mod {M : Type*} [AddCommMonoid M] (q a : ℕ) (hq : 0 < q)
    (hcop : Nat.Coprime a q) (g : ℕ → M) :
    ∑ d ∈ range q, g (d * a % q) = ∑ r ∈ range q, g r := by
  have hinj : Set.InjOn (fun d => d * a % q) (range q : Set ℕ) := by
    intro d1 h1 d2 h2 h
    have h1' : d1 < q := mem_range.mp (mem_coe.mp h1)
    have h2' : d2 < q := mem_range.mp (mem_coe.mp h2)
    have hmod : Nat.ModEq q (d1 * a) (d2 * a) := h
    have h3 : Nat.ModEq q d1 d2 :=
      Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm hcop) hmod
    have h4 : d1 % q = d2 % q := h3
    rwa [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at h4
  have himg : (range q).image (fun d => d * a % q) = range q := by
    apply eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨d, _, rfl⟩ := mem_image.mp hr
      exact mem_range.mpr (Nat.mod_lt _ hq)
    · exact (card_image_of_injOn hinj).ge
  calc ∑ d ∈ range q, g (d * a % q)
      = ∑ r ∈ (range q).image (fun d => d * a % q), g r := (sum_image hinj).symm
    _ = ∑ r ∈ range q, g r := by rw [himg]

set_option maxHeartbeats 4000000 in
theorem sum_range_mul_mod_periods (q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q)
    (g : ℕ → ℝ) (M : ℕ) :
    ∑ d ∈ range (M * q), g (d * a % q) = (M : ℝ) * ∑ r ∈ range q, g r := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e1 : (M + 1) * q = M * q + q := by ring
    have h : ∑ x ∈ range q, g ((M * q + x) * a % q) = ∑ x ∈ range q, g (x * a % q) := by
      apply sum_congr rfl
      intro x _
      have e2 : (M * q + x) * a = x * a + M * a * q := by ring
      rw [e2, Nat.add_mul_mod_self_right]
    rw [e1, sum_range_add, ih, h, sum_range_mul_mod q a hq hcop g]
    push_cast
    ring

set_option maxHeartbeats 4000000 in
theorem sum_inv_succ_le (n : ℕ) : ∑ i ∈ range n, ((i : ℝ) + 1)⁻¹ ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  simpa [harmonic] using h

set_option maxHeartbeats 4000000 in
theorem sum_resBound_le (q : ℕ) :
    ∑ r ∈ range q, resBound q r ≤ 2 * (q : ℝ) * (1 + Real.log q) := by
  have hH := sum_inv_succ_le q
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have h1 : ∑ r ∈ range q, (r : ℝ)⁻¹ ≤ ∑ i ∈ range q, ((i : ℝ) + 1)⁻¹ := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
      rw [sum_range_succ', sum_range_succ]
      simp only [Nat.cast_zero, inv_zero, add_zero, Nat.cast_add, Nat.cast_one]
      have hn : (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ := by positivity
      linarith
  have h2 : ∑ r ∈ range q, ((q : ℝ) - (r : ℝ))⁻¹ = ∑ j ∈ range q, ((j : ℝ) + 1)⁻¹ := by
    rw [← sum_range_reflect (fun j : ℕ => ((j : ℝ) + 1)⁻¹) q]
    apply sum_congr rfl
    intro r hr
    have hr' : r < q := mem_range.mp hr
    have h3 : q - 1 - r + 1 + r = q := by omega
    have h4 : ((q - 1 - r + 1 + r : ℕ) : ℝ) = (q : ℝ) := by rw [h3]
    push_cast at h4
    have e : ((q - 1 - r : ℕ) : ℝ) + 1 = (q : ℝ) - (r : ℝ) := by linarith
    rw [e]
  have e1 : ∑ r ∈ range q, resBound q r =
      (q : ℝ) * ∑ r ∈ range q, (r : ℝ)⁻¹ +
        (q : ℝ) * ∑ r ∈ range q, ((q : ℝ) - (r : ℝ))⁻¹ := by
    unfold resBound
    rw [sum_add_distrib, mul_sum, mul_sum]
    simp only [div_eq_mul_inv]
  rw [e1, h2]
  have h5 := mul_le_mul_of_nonneg_left (h1.trans hH) hq0
  have h6 := mul_le_mul_of_nonneg_left hH hq0
  linarith

set_option maxHeartbeats 4000000 in
theorem sum_resBound_mod_le (Q0 q a : ℕ) (hq : 0 < q) (hcop : Nat.Coprime a q) :
    ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) ≤
      ((Q0 / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log q)) := by
  have hsub : Icc 1 Q0 ⊆ range ((Q0 / q + 1) * q) := by
    intro d hd
    have hdQ := (mem_Icc.mp hd).2
    have h1 := Nat.div_add_mod Q0 q
    have h2 := Nat.mod_lt Q0 hq
    have h3 : (Q0 / q + 1) * q = q * (Q0 / q) + q := by ring
    rw [mem_range, h3]
    omega
  calc ∑ d ∈ Icc 1 Q0, resBound q (d * a % q)
      ≤ ∑ d ∈ range ((Q0 / q + 1) * q), resBound q (d * a % q) :=
        sum_le_sum_of_subset_of_nonneg hsub
          (fun d _ _ => resBound_nonneg q _ (Nat.mod_lt _ hq).le)
    _ = ((Q0 / q + 1 : ℕ) : ℝ) * ∑ r ∈ range q, resBound q r :=
        sum_range_mul_mod_periods q a hq hcop (resBound q) (Q0 / q + 1)
    _ ≤ ((Q0 / q + 1 : ℕ) : ℝ) * (2 * (q : ℝ) * (1 + Real.log q)) :=
        mul_le_mul_of_nonneg_left (sum_resBound_le q) (Nat.cast_nonneg _)

end ModelMajor

end Goldbach

end

section

namespace Goldbach

open Finset
open scoped Classical

namespace ModelMajor

set_option maxHeartbeats 4000000 in
theorem expSum_model (Q0 N : ℕ) (α : ℝ) :
    expSum (model Q0) N α =
      ∑ d ∈ Icc 1 Q0, ((modelWeight Q0 d : ℝ) : ℂ) *
        ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * α) := by
  have h1 : ∀ m ∈ Icc 1 N, model Q0 m * e ((m : ℝ) * α) =
      ∑ d ∈ (Icc 1 Q0).filter (fun d => d ∣ m),
        ((modelWeight Q0 d : ℝ) : ℂ) * e ((m : ℝ) * α) := by
    intro m _
    unfold model modelR
    rw [Complex.ofReal_sum, sum_mul]
  unfold expSum
  refine (sum_congr rfl h1).trans ?_
  rw [sum_comm' (t' := Icc 1 Q0) (s' := fun d => (Icc 1 N).filter (fun m => d ∣ m))
    (h := by
      intro m d
      simp only [mem_filter]
      tauto)]
  apply sum_congr rfl
  intro d hd
  have hd1 : 0 < d := (mem_Icc.mp hd).1
  rw [sum_filter_dvd_Icc d N hd1, mul_sum]

set_option maxHeartbeats 4000000 in
theorem mainTerm_eq (Q0 q N : ℕ) (hq : 0 < q) (β : ℝ) :
    (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β =
      ∑ d ∈ Icc 1 Q0, if q ∣ d then
        ((modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β else 0 := by
  have hc : (if q ≤ Q0 then muOverPhi q else 0) =
      ((∑ d ∈ (Icc 1 Q0).filter (fun d => q ∣ d), modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) := by
    rw [modelWeight_key Q0 q hq]
    split_ifs
    · simp [muOverPhi]
    · simp
  rw [hc, Complex.ofReal_sum, sum_mul, sum_filter]

end ModelMajor

open ModelMajor

set_option maxHeartbeats 4000000 in
def ModelMajorArcBoundSharp : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Q0 q a N : ℕ) (β Wm : ℝ), 1 ≤ Q0 → 0 < q → a.Coprime q → 1 ≤ N →
    (∀ d, |modelWeight Q0 d| ≤ Wm) → |β| ≤ 1 / (2 * (q : ℝ) * Q0) →
    ‖expSum (model Q0) N ((a : ℝ) / q + β) -
        (if q ≤ Q0 then muOverPhi q else 0) * expSum (fun _ => 1) N β‖ ≤
      C * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q))

set_option maxHeartbeats 4000000 in
theorem modelMajorArcBoundSharp : ModelMajorArcBoundSharp := by
  refine ⟨Real.pi + 1, by positivity, ?_⟩
  intro Q0 q a N β Wm hQ0 hq hcop _hN hW hβ
  have hWm : 0 ≤ Wm := (abs_nonneg _).trans (hW 0)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hL : 0 ≤ 1 + Real.log (q : ℝ) := by linarith
  
  have hdβ : ∀ d : ℕ, d ≤ Q0 → |(d : ℝ) * β| ≤ 1 / 2 := by
    intro d hdQ
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ))]
    have h1 : (d : ℝ) * |β| ≤ (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) :=
      mul_le_mul (Nat.cast_le.mpr hdQ) hβ (abs_nonneg β) hQ0pos.le
    have h2 : (Q0 : ℝ) * (1 / (2 * (q : ℝ) * Q0)) = 1 / (2 * (q : ℝ)) := by
      rw [mul_one_div, mul_comm (2 * (q : ℝ)) (Q0 : ℝ), ← div_div, div_self hQ0pos.ne']
    have h3 : 1 / (2 * (q : ℝ)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  
  have hterm : ∀ d ∈ Icc 1 Q0,
      ‖((modelWeight Q0 d : ℝ) : ℂ) *
            ∑ k ∈ Icc 1 (N / d), e (((d * k : ℕ) : ℝ) * ((a : ℝ) / q + β)) -
          (if q ∣ d then ((modelWeight Q0 d / (d : ℝ) : ℝ) : ℂ) * expSum (fun _ => 1) N β
            else 0)‖ ≤
        (if q ∣ d then Wm * (Real.pi + 1) else 0) + Wm * resBound q (d * a % q) := by
    intro d hd
    obtain ⟨hd1, hdQ⟩ := mem_Icc.mp hd
    have hres : 0 ≤ resBound q (d * a % q) := resBound_nonneg q _ (Nat.mod_lt _ hq).le
    by_cases hqd : q ∣ d
    · rw [if_pos hqd, if_pos hqd]
      have h1 := norm_major_dvd (modelWeight Q0 d) d q a N β hd1 hq hqd (hdβ d hdQ)
      have h2 : |modelWeight Q0 d| * (Real.pi + 1) ≤ Wm * (Real.pi + 1) :=
        mul_le_mul_of_nonneg_right (hW d) (by linarith)
      have h3 : 0 ≤ Wm * resBound q (d * a % q) := mul_nonneg hWm hres
      linarith
    · rw [if_neg hqd, if_neg hqd, sub_zero, zero_add, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have h1 := norm_major_not_dvd Q0 q a d (N / d) β hq hcop hd1 hdQ hqd hβ
      exact mul_le_mul (hW d) h1 (norm_nonneg _) hWm
  
  have hcard : ((Icc 1 Q0).filter (fun d => q ∣ d)).card = Q0 / q :=
    card_filter_dvd_Icc q Q0 hq
  have hconst : ∑ d ∈ Icc 1 Q0, (if q ∣ d then Wm * (Real.pi + 1) else 0) =
      ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) := by
    rw [← sum_filter (fun d => q ∣ d) (fun _ => Wm * (Real.pi + 1)), sum_const, hcard,
      nsmul_eq_mul]
  have hstep : ∑ d ∈ Icc 1 Q0,
      ((if q ∣ d then Wm * (Real.pi + 1) else 0) + Wm * resBound q (d * a % q)) =
      ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) +
        Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) := by
    rw [sum_add_distrib, hconst, mul_sum]
  have hres := sum_resBound_mod_le Q0 q a hq hcop
  push_cast at hres
  have hcnt : ((Q0 / q : ℕ) : ℝ) ≤ (Q0 : ℝ) / q := Nat.cast_div_le
  have hcq : ((Q0 / q : ℕ) : ℝ) * (q : ℝ) ≤ (Q0 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self Q0 q
  have hT1 : ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) ≤
      (Q0 : ℝ) / q * (Wm * (Real.pi + 1)) :=
    mul_le_mul_of_nonneg_right hcnt (mul_nonneg hWm (by linarith))
  have hT3 : (((Q0 / q : ℕ) : ℝ) + 1) * (2 * (q : ℝ) * (1 + Real.log q)) ≤
      (Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q)) := by
    have h1 : (((Q0 / q : ℕ) : ℝ) + 1) * (q : ℝ) ≤ (Q0 : ℝ) + q := by linarith
    have h2 : 0 ≤ ((Q0 : ℝ) + q) * (1 + Real.log q) := mul_nonneg (by linarith) hL
    nlinarith [mul_le_mul_of_nonneg_right h1 hL,
      mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) h2]
  have hT2 : Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q) ≤
      Wm * ((Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q))) :=
    mul_le_mul_of_nonneg_left (hres.trans hT3) hWm
  rw [expSum_model, mainTerm_eq Q0 q N hq β, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum hterm).trans ?_
  rw [hstep]
  calc ((Q0 / q : ℕ) : ℝ) * (Wm * (Real.pi + 1)) +
        Wm * ∑ d ∈ Icc 1 Q0, resBound q (d * a % q)
      ≤ (Q0 : ℝ) / q * (Wm * (Real.pi + 1)) +
          Wm * ((Real.pi + 1) * (((Q0 : ℝ) + q) * (1 + Real.log q))) := add_le_add hT1 hT2
    _ = (Real.pi + 1) * Wm * ((Q0 : ℝ) / q + ((Q0 : ℝ) + q) * (1 + Real.log q)) := by ring

end Goldbach

end

section

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
lemma arc_scale {X : ℕ} {α : ℝ} {d : ArcData} (hd : Arc (Q X) α d) :
    1 ≤ B X d ∧ B X d ≤ 2 * Real.sqrt (x X) := by
  obtain ⟨hq, hqQ, _, hβ, _⟩ := hd
  have hx : 0 ≤ x X := Nat.cast_nonneg X
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hQle : (Q X : ℝ) ≤ Real.sqrt (x X) := Nat.floor_le (Real.sqrt_nonneg _)
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hQpos : (0 : ℝ) < (Q X : ℝ) + 1 := by positivity
  have hqβ : (d.q : ℝ) * |d.β| ≤ 1 / ((Q X : ℝ) + 1) := by
    calc
      _ ≤ (d.q : ℝ) * (1 / (((Q X : ℝ) + 1) * d.q)) :=
        mul_le_mul_of_nonneg_left hβ hqR.le
      _ = _ := by field_simp [hqR.ne', hQpos.ne']
  have htail : x X * (1 / ((Q X : ℝ) + 1)) ≤ Real.sqrt (x X) := by
    rw [mul_one_div, div_le_iff₀ hQpos]
    calc
      _ = Real.sqrt (x X) * Real.sqrt (x X) := (Real.mul_self_sqrt hx).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hQlt.le (Real.sqrt_nonneg _)
  have hB : B X d = (d.q : ℝ) + x X * ((d.q : ℝ) * |d.β|) := by
    unfold B
    ring
  rw [hB]
  constructor
  · exact (Nat.one_le_cast.mpr hq).trans (le_add_of_nonneg_right
      (mul_nonneg hx (mul_nonneg hqR.le (abs_nonneg _))))
  · calc
      _ ≤ Real.sqrt (x X) + x X * (1 / ((Q X : ℝ) + 1)) := by
        exact add_le_add ((Nat.cast_le.mpr hqQ).trans hQle) (mul_le_mul_of_nonneg_left hqβ hx)
      _ ≤ Real.sqrt (x X) + Real.sqrt (x X) := add_le_add_right htail _
      _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma model_arc_width {X : ℕ} {d : ArcData} (hX : 1 ≤ X) (hq : 0 < d.q)
    (hcut : 2 ≤ x X ^ (1 / 6 : ℝ))
    (hβ : |d.β| ≤ 1 / (((Q X : ℝ) + 1) * d.q)) :
    |d.β| ≤ 1 / (2 * (d.q : ℝ) * Q₀ X) := by
  have hx : 0 < x X := zero_lt_one.trans_le (one_le_x hX)
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hQ₀ := cutoff_pos hX
  have htwice : 2 * (Q₀ X : ℝ) ≤ Real.sqrt (x X) := by
    calc
      _ ≤ 2 * x X ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left (cutoff_le X) (by norm_num)
      _ ≤ x X ^ (1 / 6 : ℝ) * x X ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hcut (Real.rpow_nonneg hx.le _)
      _ = _ := by
        rw [← Real.rpow_add hx, Real.sqrt_eq_rpow]
        norm_num
  have hQlt : Real.sqrt (x X) < (Q X : ℝ) + 1 := Nat.lt_floor_add_one _
  refine hβ.trans (one_div_le_one_div_of_le (by positivity) ?_)
  calc
    _ = (2 * (Q₀ X : ℝ)) * (d.q : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (htwice.trans hQlt.le) hqR.le

set_option maxHeartbeats 4000000 in
lemma geometric_sum_le {X : ℕ} (hx : 0 < x X) {β : ℝ} (hβ : |β| ≤ 1 / 2) :
    ‖expSum (fun _ => 1) (Y X) β‖ ≤ 4 * x X / (1 + x X * |β|) := by
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  have hden : 0 < 1 + x X * |β| := by positivity
  by_cases ht : x X * |β| ≤ 1
  · refine ((Exc.norm_expSum_one_le (Y X) β).trans_eq hY).trans ?_
    rw [le_div_iff₀ hden]
    calc
      _ ≤ (2 * x X) * 2 := mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
      _ = _ := by ring
  · have hb : 0 < |β| := by
      by_contra! h
      have hz := le_antisymm h (abs_nonneg β)
      simp [hz] at ht
    have hphase (n : ℕ) : e ((n : ℝ) * β) = e β ^ n := by
      rw [mul_comm, Fourier.e_mul_nat]
    have hprod : ‖expSum (fun _ => 1) (Y X) β‖ * ‖e β - 1‖ ≤ 2 := by
      simpa only [expSum, one_mul, hphase] using
        ModelMajor.norm_geom_mul_le (e β) (Exc.norm_e β) (Y X)
    have hsin : 4 * |β| ≤ ‖e β - 1‖ := by
      rw [ModelMajor.norm_e_sub_one]
      linarith only [ModelMajor.two_abs_le_abs_sin_pi β hβ]
    have hinv : ‖expSum (fun _ => 1) (Y X) β‖ ≤ 1 / (2 * |β|) := by
      rw [le_div_iff₀ (by positivity : 0 < 2 * |β|)]
      have h := mul_le_mul_of_nonneg_left hsin (norm_nonneg (expSum (fun _ => 1) (Y X) β))
      nlinarith only [h, hprod]
    refine hinv.trans ((div_le_div_iff₀ (by positivity) hden).mpr ?_)
    nlinarith only [lt_of_not_ge ht]

set_option maxHeartbeats 4000000 in
lemma main_term_le {X : ℕ} {d : ArcData} (hx : 0 < x X) (hq : 0 < d.q)
    (hqX : (d.q : ℝ) ≤ x X) (hβ : |d.β| ≤ 1 / 2) :
    ‖muOverPhi d.q * expSum (fun _ => 1) (Y X) d.β‖ ≤ 12 * L X * (x X / B X d) := by
  have hqR : (0 : ℝ) < d.q := Nat.cast_pos.mpr hq
  have hden : 0 < 1 + x X * |d.β| := by positivity
  have hL : 0 ≤ L X := zero_le_one.trans (one_le_L (Nat.cast_pos.mp hx))
  have hlog := one_add_log_le_L hq (hqX.trans (by linarith only [hx]))
  have hratio : Progression.rowScale d.q ≤ 3 * L X :=
    (Progression.rowScale_le d.q hq).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
  have hmu : ‖muOverPhi d.q‖ ≤ 3 * L X / (d.q : ℝ) := by
    refine (Exc.norm_muOverPhi_le d.q).trans ?_
    calc
      _ = Progression.rowScale d.q / (d.q : ℝ) := by
        rw [Progression.rowScale, div_right_comm, div_self hqR.ne']
      _ ≤ _ := div_le_div_of_nonneg_right hratio hqR.le
  rw [norm_mul]
  calc
    _ ≤ (3 * L X / (d.q : ℝ)) * (4 * x X / (1 + x X * |d.β|)) :=
      mul_le_mul hmu (geometric_sum_le hx hβ) (norm_nonneg _) (by positivity)
    _ = _ := by
      unfold B
      field_simp [hqR.ne', hden.ne']
      ring

set_option maxHeartbeats 4000000 in
lemma missing_main_scale {X : ℕ} {d : ArcData} (hx : 0 < x X) (hB : 1 ≤ B X d)
    (hq : Q₀ X < d.q) : x X / B X d ≤ Real.sqrt (x X * B X d) := by
  have hfloor : x X ^ (1 / 3 : ℝ) < (Q₀ X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hqB : (d.q : ℝ) ≤ B X d := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_right (by positivity))
  have hq' : (Q₀ X : ℝ) + 1 ≤ d.q := by
    exact_mod_cast hq
  have hcube : x X ≤ B X d ^ 3 := calc
    _ = (x X ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) ((hfloor.le.trans hq').trans hqB) 3
  have hBpos : 0 < B X d := zero_lt_one.trans_le hB
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity : 0 < B X d ^ 2)]
  calc
    _ = x X * x X := by ring
    _ ≤ x X * B X d ^ 3 := mul_le_mul_of_nonneg_left hcube hx.le
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma prime_error_scale {X : ℕ} {d : ArcData} (hx : 1 ≤ x X)
    (hq : 0 < d.q) (hqX : (d.q : ℝ) ≤ x X) :
    Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
      Real.log (2 * (d.q : ℝ) * Y X) ^ 2 ≤
      8 * L X ^ 2 * Real.sqrt (x X * B X d) := by
  have hx0 : 0 ≤ x X := zero_le_one.trans hx
  have hqR : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hq
  have hY : (Y X : ℝ) = 2 * x X := by simp [Y, x]
  rw [hY]
  have hsqrt : Real.sqrt (1 + 2 * x X * |d.β|) * Real.sqrt ((d.q : ℝ) * (2 * x X)) ≤
      2 * Real.sqrt (x X * B X d) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc
      _ ≤ Real.sqrt (4 * (x X * B X d)) := by
        apply Real.sqrt_le_sqrt
        unfold B
        nlinarith only [mul_nonneg hx0 (Nat.cast_nonneg d.q : (0 : ℝ) ≤ d.q)]
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by
            rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.sqrt_mul_self (by norm_num)]]
  have harg : 2 * (d.q : ℝ) * (2 * x X) ≤ (2 * x X) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hqX hx0]
  have harg1 : 1 ≤ 2 * (d.q : ℝ) * (2 * x X) := by
    calc
      1 = 2 * (1 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := by
        gcongr
        linarith only [hx]
  have hlog : Real.log (2 * (d.q : ℝ) * (2 * x X)) ≤ 2 * L X := by
    have h := Real.log_le_log (zero_lt_one.trans_le harg1) harg
    rw [Real.log_pow] at h
    norm_num at h
    unfold L
    linarith only [h]
  have hlog2 := pow_le_pow_left₀ (Real.log_nonneg harg1) hlog 2
  calc
    _ ≤ (2 * Real.sqrt (x X * B X d)) * (2 * L X) ^ 2 :=
      mul_le_mul hsqrt hlog2 (sq_nonneg _) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma model_error_scale {X q : ℕ} (hX : 1 ≤ X) (hq : 0 < q)
    (hqQ : q ≤ Q X) :
    W X * ((Q₀ X : ℝ) / q + ((Q₀ X : ℝ) + q) * (1 + Real.log q)) ≤
      9 * L X ^ 3 * Real.sqrt (x X) := by
  have hqR : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq
  have hqS : (q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hqX : (q : ℝ) ≤ x X := hqS.trans (Real.sqrt_le_self_iff.mpr (Or.inr (one_le_x hX)))
  have hlog := one_add_log_le_L hq (hqX.trans (by linarith only [one_le_x hX]))
  have hR := cutoff_le_sqrt hX
  have hquot : (Q₀ X : ℝ) / q ≤ Real.sqrt (x X) := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact hR.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hqR)
  have hsum : (Q₀ X : ℝ) + q ≤ 2 * Real.sqrt (x X) := by linarith only [hR, hqS]
  have hl := one_le_L hX
  have hlog0 := Real.log_natCast_nonneg q
  have hbracket : (Q₀ X : ℝ) / q + ((Q₀ X : ℝ) + q) * (1 + Real.log q) ≤
      3 * L X * Real.sqrt (x X) := by
    calc
      _ ≤ Real.sqrt (x X) * L X + (2 * Real.sqrt (x X)) * L X := by
        exact add_le_add (hquot.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hl))
          (mul_le_mul hsum hlog (by linarith only [hlog0]) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (3 * L X ^ 2) * (3 * L X * Real.sqrt (x X)) :=
      mul_le_mul (weight_le hX) hbracket (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma centered_eq (X : ℕ) (α : ℝ) : F X α = S X α - Sg X α := by
  simp only [F, S, Sg, f, expSum, sub_mul, sum_sub_distrib]

set_option maxHeartbeats 4000000 in
lemma sqrt_arc_le {X : ℕ} {d : ArcData} (hx : 0 < x X)
    (hB : B X d ≤ 2 * Real.sqrt (x X)) :
    Real.sqrt (x X * B X d) ≤ 2 * x X ^ (3 / 4 : ℝ) := by
  have hxS : x X * Real.sqrt (x X) = x X ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hx, Real.rpow_one]
  calc
    _ ≤ Real.sqrt (2 * (x X * Real.sqrt (x X))) := by
      apply Real.sqrt_le_sqrt
      rw [show 2 * (x X * Real.sqrt (x X)) = x X * (2 * Real.sqrt (x X)) by ring]
      exact mul_le_mul_of_nonneg_left hB hx.le
    _ = Real.sqrt 2 * x X ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), hxS, Real.sqrt_eq_rpow (x X ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul hx.le]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_left (by norm_num)).mpr (by norm_num))
      (Real.rpow_nonneg hx.le _)

set_option maxHeartbeats 4000000 in
theorem arc_bounds (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_arc_bounds := by
  intro H p
  obtain ⟨K, hK, hPrime⟩ := majorArcSqrtBound_log_sq H
  obtain ⟨C, hC, hModel⟩ := modelMajorArcBoundSharp
  let E : ℝ := 8 * K + 9 * C + 12
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨Xc, hXc, hCut⟩ := hLog 2 (1 / 6) 0 (by norm_num)
  obtain ⟨Xl, hXl, hLoss⟩ := hLog (2 * E) (ξ p) 3 (xi_pos p)
  refine ⟨max Xc Xl, hXc.trans (le_max_left _ _), ?_⟩
  intro X hX α d hd
  have hX1 : 1 ≤ X := by omega
  have hx := one_le_x hX1
  have hxpos : 0 < x X := zero_lt_one.trans_le hx
  have hL := one_le_L hX1
  have hL2 : L X ^ 2 ≤ L X ^ 3 := by
    rw [pow_succ (L X) 2]
    exact le_mul_of_one_le_right (sq_nonneg _) hL
  have hL3 : L X ≤ L X ^ 3 := by
    exact (by simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ 3)))
  have hcut : 2 ≤ x X ^ (1 / 6 : ℝ) := by
    simpa using hCut X ((le_max_left _ _).trans hX)
  have h2E : 0 < 2 * E := by positivity
  have hloss : 2 * E * L X ^ 3 ≤ x X ^ ξ p := by
    simpa only [abs_of_pos h2E] using hLoss X ((le_max_right _ _).trans hX)
  have hloss' : E * L X ^ 3 ≤ x X ^ ξ p := by
    nlinarith only [hloss, mul_nonneg hE.le (pow_nonneg (zero_le_one.trans hL) 3)]
  obtain ⟨hBlo, hBhi⟩ := arc_scale hd
  obtain ⟨hq, hqQ, hcop, hβ, hα⟩ := hd
  have hqR : (1 : ℝ) ≤ d.q := Nat.one_le_cast.mpr hq
  have hqX : (d.q : ℝ) ≤ x X :=
    ((Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hβhalf : |d.β| ≤ 1 / 2 := by
    refine hβ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have hQ : (1 : ℝ) ≤ Q X := Nat.one_le_cast.mpr (hq.trans hqQ)
    have hBase : 2 ≤ (Q X : ℝ) + 1 := by linarith only [hQ]
    exact hBase.trans (le_mul_of_one_le_right (by positivity) hqR)
  have hY : 2 ≤ Y X := by unfold Y; omega
  let M := muOverPhi d.q * expSum (fun _ => 1) (Y X) d.β
  let M₀ := (if d.q ≤ Q₀ X then muOverPhi d.q else 0) * expSum (fun _ => 1) (Y X) d.β
  have hTrunc : M₀ = if d.q ≤ Q₀ X then M else 0 := by
    by_cases h : d.q ≤ Q₀ X <;> simp [M₀, M, h]
  have hmain : ‖M‖ ≤ 12 * L X * (x X / B X d) := main_term_le hxpos hq hqX hβhalf
  have hprime : ‖S X α - M‖ ≤ 8 * K * L X ^ 2 * Real.sqrt (x X * B X d) := by
    rw [hα, S, Exc.expSum_add_int]
    refine (hPrime d.q d.num (Y X) d.β hq hcop hY hβhalf).trans ?_
    calc
      _ = K * (Real.sqrt (1 + (Y X : ℝ) * |d.β|) * Real.sqrt ((d.q : ℝ) * Y X) *
          Real.log (2 * (d.q : ℝ) * Y X) ^ 2) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (prime_error_scale hx hq hqX) hK.le).trans_eq (by ring)
  have hmodel : ‖Sg X α - M₀‖ ≤ 9 * C * L X ^ 3 * Real.sqrt (x X) := by
    have hR := cutoff_pos hX1
    rw [hα, Sg, Exc.expSum_add_int]
    refine (hModel (Q₀ X) d.q d.num (Y X) d.β (W X) hR hq hcop (by omega)
      (hWeights (Q₀ X) hR).1 (model_arc_width hX1 hq hcut hβ)).trans ?_
    calc
      _ = C * (W X * ((Q₀ X : ℝ) / d.q + ((Q₀ X : ℝ) + d.q) *
          (1 + Real.log d.q))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (model_error_scale hX1 hq hqQ) hC.le).trans_eq (by ring)
  have hBpos : 0 < B X d := zero_lt_one.trans_le hBlo
  have hMiss : ‖M - M₀‖ ≤ 12 * L X * Real.sqrt (x X * B X d) := by
    by_cases h : d.q ≤ Q₀ X
    · rw [hTrunc, if_pos h, sub_self, norm_zero]
      positivity
    · rw [hTrunc, if_neg h, sub_zero]
      exact hmain.trans (mul_le_mul_of_nonneg_left (missing_main_scale hxpos hBlo (lt_of_not_ge h))
        (by positivity))
  have hSqrt : Real.sqrt (x X) ≤ Real.sqrt (x X * B X d) :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hxpos.le hBlo)
  have hF : ‖F X α‖ ≤ E * L X ^ 3 * Real.sqrt (x X * B X d) := by
    calc
      _ = ‖(S X α - M) - (Sg X α - M₀) + (M - M₀)‖ := by
        rw [centered_eq]
        congr 1
        ring
      _ ≤ ‖S X α - M‖ + ‖Sg X α - M₀‖ + ‖M - M₀‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ (8 * K * L X ^ 3 * Real.sqrt (x X * B X d)) +
          (9 * C * L X ^ 3 * Real.sqrt (x X * B X d)) +
          (12 * L X ^ 3 * Real.sqrt (x X * B X d)) := by
        gcongr
        · exact hprime.trans (by gcongr)
        · exact hmodel.trans (by gcongr)
        · exact hMiss.trans (by gcongr)
      _ = _ := by dsimp only [E]; ring
  have hMainTrunc : ‖M₀‖ ≤ ‖M‖ := by
    by_cases h : d.q ≤ Q₀ X
    · rw [hTrunc, if_pos h]
    · rw [hTrunc, if_neg h, norm_zero]
      exact norm_nonneg _
  let U := max (Real.sqrt (x X)) (x X / B X d)
  have hU : 0 ≤ U := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hSg : ‖Sg X α‖ ≤ (9 * C + 12) * L X ^ 3 * U := by
    calc
      _ = ‖(Sg X α - M₀) + M₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖Sg X α - M₀‖ + ‖M₀‖ := norm_add_le _ _
      _ ≤ 9 * C * L X ^ 3 * U + 12 * L X ^ 3 * U := by
        gcongr
        · exact hmodel.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        · exact (hMainTrunc.trans hmain).trans (by
            gcongr
            exact le_max_right _ _)
      _ = _ := by ring
  refine ⟨hBlo, hBhi, hF.trans (mul_le_mul_of_nonneg_right hloss' (Real.sqrt_nonneg _)), ?_, ?_⟩
  · calc
      _ ≤ E * L X ^ 3 * (2 * x X ^ (3 / 4 : ℝ)) :=
        hF.trans (mul_le_mul_of_nonneg_left (sqrt_arc_le hxpos hBhi) (by positivity))
      _ = (2 * E * L X ^ 3) * x X ^ (3 / 4 : ℝ) := by ring
      _ ≤ x X ^ ξ p * x X ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hloss (by positivity)
      _ = _ := by rw [← Real.rpow_add hxpos, add_comm]
  · calc
      _ ≤ (9 * C + 12) * L X ^ 3 * U := hSg
      _ ≤ E * L X ^ 3 * U := by
        gcongr
        dsimp only [E]
        linarith only [hK]
      _ ≤ _ := mul_le_mul_of_nonneg_right hloss' hU

end Goldbach.PowerSavingShell

end

section

namespace Goldbach.PowerSavingShell

open Finset
open scoped Classical

set_option maxHeartbeats 4000000 in
lemma twice_Y_lt_P (X : ℕ) : 2 * Y X < P X := by
  have h := Nat.le_self_pow (by decide : 2 ≠ 0) X
  unfold Y P
  omega

end Goldbach.PowerSavingShell

end

section

namespace Goldbach

open Finset PowerSavingShell
open scoped Classical

set_option maxHeartbeats 4000000 in
theorem ps_arc_bounds_of (hLog : ps_log_budget) (hWeights : ps_model_weights) : ps_arc_bounds :=
  arc_bounds hLog hWeights

end Goldbach

end

section

namespace Goldbach.TypeI

open Finset
open scoped Classical

noncomputable section

set_option maxHeartbeats 4000000 in
theorem B₀_le_sqrt (p : PSExponents) {X : ℕ} (hx : 1 ≤ x X) :
    B₀ X p ≤ Real.sqrt (x X) := by
  rw [B₀, Real.sqrt_eq_rpow]
  apply Real.rpow_le_rpow_of_exponent_le hx
  unfold a c
  linarith [p.c_pos, p.s_pos]

set_option maxHeartbeats 4000000 in
def liftedNum (d : ArcData) : ℤ :=
  (d.num : ℤ) + (d.q : ℤ) * d.shift

set_option maxHeartbeats 4000000 in
theorem liftedNum_div (d : ArcData) (hq : 0 < (d.q : ℝ)) :
    (liftedNum d : ℝ) / d.q = (d.num : ℝ) / d.q + d.shift := by
  unfold liftedNum
  push_cast
  rw [add_div]
  field_simp

set_option maxHeartbeats 4000000 in
theorem den_dvd_of_cross_eq (d d' : ArcData) (hc : d.num.Coprime d.q)
    (he : liftedNum d * (d'.q : ℤ) = liftedNum d' * (d.q : ℤ)) : d.q ∣ d'.q := by
  have hcop : IsCoprime (d.num : ℤ) (d.q : ℤ) := Nat.isCoprime_iff_coprime.mpr hc
  have hcop' : IsCoprime (liftedNum d) (d.q : ℤ) := hcop.add_mul_left_left d.shift
  have hdvd : (d.q : ℤ) ∣ liftedNum d * (d'.q : ℤ) := by
    rw [he, mul_comm]
    exact dvd_mul_right _ _
  exact Int.natCast_dvd_natCast.mp (hcop'.symm.dvd_of_dvd_mul_left hdvd)

set_option maxHeartbeats 4000000 in
theorem mul_error_le {q order : ℕ} {β : ℝ} (hq : 0 < (q : ℝ))
    (hβ : |β| ≤ 1 / (((order : ℝ) + 1) * q)) :
    (q : ℝ) * |β| ≤ 1 / ((order : ℝ) + 1) := by
  calc
    _ ≤ (q : ℝ) * (1 / (((order : ℝ) + 1) * q)) :=
      mul_le_mul_of_nonneg_left hβ hq.le
    _ = _ := by field_simp

set_option maxHeartbeats 4000000 in
theorem second_arc : ps_second_arc := by
  intro p
  refine ⟨3, le_rfl, ?_⟩
  intro X hX α d hd hshell
  have hx : 1 ≤ x X := by unfold x; exact_mod_cast (show 1 ≤ X by omega)
  have hx0 : 0 < x X := zero_lt_one.trans_le hx
  have hB : 0 < B₀ X p := Real.rpow_pos_of_pos hx0 _
  have hBs := B₀_le_sqrt p hx
  have hBx : B₀ X p ≤ x X := hBs.trans (Real.sqrt_le_self_iff.mpr (Or.inr hx))
  have hh : 4 * x X / B₀ X p ≤ (H₀ X p : ℝ) := Nat.le_ceil _
  have hhB : 4 * x X ≤ (H₀ X p : ℝ) * B₀ X p := (div_le_iff₀ hB).mp hh
  have hH : 0 < H₀ X p := by
    have hpos : 0 < (H₀ X p : ℝ) := (div_pos (by positivity) hB).trans_le hh
    exact Nat.cast_pos.mp hpos
  obtain ⟨t, num, γ, i, ht, htH, hc', hγ, hα'⟩ := Exc.exists_approx α hH
  let d' : ArcData := ⟨t, num, γ, i⟩
  obtain ⟨hq, hqQ, hc, hβ, hα⟩ := hd
  have hqR : 0 < (d.q : ℝ) := Nat.cast_pos.mpr hq
  have htR : 0 < (t : ℝ) := Nat.cast_pos.mpr ht
  have hqS : (d.q : ℝ) ≤ Real.sqrt (x X) :=
    (Nat.cast_le.mpr hqQ).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hQS : Real.sqrt (x X) ≤ (Q X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hqB : (d.q : ℝ) * B₀ X p ≤ x X :=
    (mul_le_mul hqS hBs hB.le (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hx0.le)
  have horder : 0 < (H₀ X p : ℝ) + 1 := by positivity
  have hqH : (d.q : ℝ) / ((H₀ X p : ℝ) + 1) ≤ 1 / 4 := by
    rw [div_le_iff₀ horder]
    apply le_of_mul_le_mul_right _ hB
    nlinarith only [hqB, hhB, hB.le]
  have hxH : x X / ((H₀ X p : ℝ) + 1) ≤ B₀ X p / 4 := by
    rw [div_le_iff₀ horder]
    nlinarith only [hhB, hB.le]
  have htUpper : (t : ℝ) ≤ 5 * x X / B₀ X p := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 4 * x X / B₀ X p by positivity)
    change (H₀ X p : ℝ) < 4 * x X / B₀ X p + 1 at hc
    have hone : 1 ≤ x X / B₀ X p := (le_div_iff₀ hB).mpr (by simpa using hBx)
    have htH' : (t : ℝ) ≤ (H₀ X p : ℝ) := Nat.cast_le.mpr htH
    rw [mul_div_assoc] at hc ⊢
    linarith only [hc, hone, htH']
  have htError : |γ| ≤ 1 / (t : ℝ) ^ 2 := by
    refine hγ.trans (one_div_le_one_div_of_le (by positivity) ?_)
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr htH).trans (by linarith)) htR.le
  refine ⟨d', ⟨ht, htH, hc', hγ, hα'⟩, ?_, htUpper, htError⟩
  let det : ℤ := liftedNum d * (t : ℤ) - liftedNum d' * (d.q : ℤ)
  have hdiff : (liftedNum d : ℝ) / d.q - (liftedNum d' : ℝ) / t = γ - d.β := by
    rw [liftedNum_div d hqR, liftedNum_div d' htR]
    change (d.num : ℝ) / d.q + d.shift - ((num : ℝ) / t + i) = γ - d.β
    linarith only [hα, hα']
  have hdet : (det : ℝ) = (d.q : ℝ) * t * (γ - d.β) := by
    rw [← hdiff]
    unfold det
    push_cast
    change (liftedNum d : ℝ) * t - (liftedNum d' : ℝ) * d.q =
      (d.q : ℝ) * t * ((liftedNum d : ℝ) / d.q - (liftedNum d' : ℝ) / t)
    field_simp
  by_cases hzero : det = 0
  · have heq := sub_eq_zero.mp hzero
    have hden : d.q = t :=
      Nat.dvd_antisymm (den_dvd_of_cross_eq d d' hc heq) (den_dvd_of_cross_eq d' d hc' heq.symm)
    have herr : d.β = γ := by
      rw [hzero, Int.cast_zero, eq_comm, mul_eq_zero] at hdet
      exact (sub_eq_zero.mp (hdet.resolve_left (mul_ne_zero hqR.ne' htR.ne'))).symm
    have hsmall : (t : ℝ) * (x X * |γ|) ≤ B₀ X p / 4 := by
      calc
        _ = x X * ((t : ℝ) * |γ|) := by ring
        _ ≤ x X * (1 / ((H₀ X p : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_error_le htR hγ) hx0.le
        _ = x X / ((H₀ X p : ℝ) + 1) := by ring
        _ ≤ _ := hxH
    change B₀ X p ≤ (d.q : ℝ) * (1 + x X * |d.β|) at hshell
    rw [hden, herr, mul_add, mul_one] at hshell
    change 3 * B₀ X p / 4 ≤ (t : ℝ)
    linarith only [hshell, hsmall]
  · have hsep : (1 : ℝ) ≤ |(det : ℝ)| := by exact_mod_cast Int.one_le_abs hzero
    have hsum : (1 : ℝ) ≤ (t : ℝ) / ((Q X : ℝ) + 1) + (d.q : ℝ) / ((H₀ X p : ℝ) + 1) := by
      calc
        _ ≤ |(det : ℝ)| := hsep
        _ = (d.q : ℝ) * t * |γ - d.β| := by rw [hdet, abs_mul, abs_of_pos (mul_pos hqR htR)]
        _ ≤ (d.q : ℝ) * t * (|γ| + |d.β|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (mul_pos hqR htR).le
        _ = (t : ℝ) * ((d.q : ℝ) * |d.β|) + (d.q : ℝ) * ((t : ℝ) * |γ|) := by ring
        _ ≤ (t : ℝ) * (1 / ((Q X : ℝ) + 1)) + (d.q : ℝ) * (1 / ((H₀ X p : ℝ) + 1)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left (mul_error_le hqR hβ) htR.le)
            (mul_le_mul_of_nonneg_left (mul_error_le htR hγ) hqR.le)
        _ = _ := by ring
    have htQ : (3 : ℝ) / 4 ≤ (t : ℝ) / ((Q X : ℝ) + 1) := by linarith only [hsum, hqH]
    rw [le_div_iff₀ (by positivity)] at htQ
    have hbQ := hBs.trans hQS
    change 3 * B₀ X p / 4 ≤ (t : ℝ)
    linarith only [htQ, hbQ]

end
end Goldbach.TypeI

end

section

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 4000000 in
theorem count_budget {X : ℕ} (p : PSExponents) (hX : 3 ≤ X)
    (hc : (boxes X).card ≤ 4*(1+Nat.log 2 (Y X))^8)
    (hlog : 65536 * L X^8 ≤ x X ^ ξ p) : 64 * ((boxes X).card : ℝ) ≤ x X ^ ξ p := by
  have hx : (3:ℝ) ≤ x X := by unfold x; exact_mod_cast hX
  have hly : (0:ℝ) ≤ Real.log (2*x X) := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_gt_d9
  have hd := Real.natLog_le_logb (Y X) 2
  have hly' : ((Nat.log 2 (Y X) : ℕ) : ℝ) ≤ 2 * Real.log (2*x X) := by
    apply hd.trans
    rw [Real.logb, div_le_iff₀ (by norm_num; linarith)]
    simp only [Y, Nat.cast_mul, Nat.cast_ofNat, x]
    change Real.log (2*x X) ≤ 2*Real.log (2*x X)*Real.log 2
    nlinarith [mul_nonneg hly (show 0 ≤ Real.log 2 - 1/2 by linarith)]
  have hlv : 1 + ((Nat.log 2 (Y X) : ℕ) : ℝ) ≤ 2 * L X := by unfold L; linarith
  have hcr : ((boxes X).card : ℝ) ≤ 4*(1+((Nat.log 2 (Y X):ℕ):ℝ))^8 := by exact_mod_cast hc
  calc
    _ ≤ 64*(4*(2*L X)^8) := by gcongr; exact hcr.trans (by gcongr)
    _ = 65536 * L X^8 := by ring
    _ ≤ _ := hlog

set_option maxHeartbeats 4000000 in
theorem z_bound {X : ℕ} (p : PSExponents) (hx : 0 < x X)
    (hs : 2 ≤ x X ^ (b p - 1/4)) : (z X : ℝ) ≤ x X ^ b p := by
  have h2 : (2:ℝ)^(1/4:ℝ) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
      (by norm_num : (1/4:ℝ) ≤ 1)
  calc
    _ ≤ (2*x X)^(1/4:ℝ) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    _ = (2:ℝ)^(1/4:ℝ)*x X^(1/4:ℝ) := Real.mul_rpow (by norm_num) hx.le
    _ ≤ x X ^ (b p - 1/4) * x X ^ (1/4:ℝ) :=
      mul_le_mul_of_nonneg_right (h2.trans hs) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

set_option maxHeartbeats 4000000 in
theorem val_zero_of_mobius {X : ℕ} (B : Box X) (i : Fin (B.j+B.j))
    (hi : i.val < B.j) (hz : z X < B.D i) (α : ℝ) : B.val α = 0 := by
  let a : Fin B.j := ⟨i.val, hi⟩
  have he : Fin.castAdd B.j a = i := Fin.ext rfl
  have hempty (q : ℕ) : B.tuples q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    have hlo := (mem_Ico.mp (hs (Fin.castAdd B.j a))).1
    rw [Fin.append_left, he] at hlo
    exact hz.not_ge (hlo.trans ((mem_heathBrownFactorizations.mp ht).2.2 a))
  simp [Box.val, hempty]

set_option maxHeartbeats 4000000 in
theorem centered_eq (X : ℕ) (α : ℝ) : F X α = S X α - Sg X α := by
  simp only [F, S, Sg, expSum, f, sub_mul, sum_sub_distrib]

end
end Goldbach.Boxes

end

section

namespace Goldbach.Boxes
open Finset
open scoped Classical
noncomputable section

variable {X : ℕ} (B : Box X)

set_option maxHeartbeats 4000000 in
theorem side_pos (i : Fin (B.j+B.j)) : 0 < B.D i := by unfold Box.D; positivity

set_option maxHeartbeats 4000000 in
theorem slot_count : B.j + B.j ≤ 8 := by
  have h := B.level.isLt
  unfold kHB at h
  unfold Box.j
  omega

set_option maxHeartbeats 4000000 in
def raw : Fin (B.j+B.j) → ℕ → ℝ :=
  Fin.append (fun _ n => if n ≤ z X then (ArithmeticFunction.moebius n : ℝ) else 0)
    (fun i n => if i = 0 then Real.log n else 1)

set_option maxHeartbeats 4000000 in
def slot (i : Fin (B.j+B.j)) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ J_N (B.D i) then raw B i n else 0, by
    rw [if_neg]
    intro h
    exact Nat.not_le_of_gt (side_pos B i) (mem_Ico.mp h).1⟩

set_option maxHeartbeats 4000000 in
def signedBinom : ℂ := (-1 : ℂ)^B.level.val * (kHB.choose B.j : ℂ)

set_option maxHeartbeats 4000000 in
theorem signedBinom_bound : ‖signedBinom B‖ ≤ 16 := by
  simp only [signedBinom, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  exact_mod_cast Nat.choose_le_two_pow kHB B.j

set_option maxHeartbeats 4000000 in
theorem box_coeff (q : ℕ) :
    (∑ t ∈ B.tuples q, B.weight t) = (∏ i, slot B i) q := by
  rw [prod_arithmeticFunction_apply]
  simp only [Box.tuples, sum_filter, heathBrownFactorizations, sum_map, Equiv.toEmbedding_apply,
    Fin.appendEquiv, Equiv.coe_fn_symm_mk, Box.weight]
  apply sum_congr rfl
  intro t ht
  have hre : Fin.append (fun i => t (Fin.castAdd B.j i)) (fun i => t (Fin.natAdd B.j i)) = t := by
    ext i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;> simp only [Fin.append_left, Fin.append_right]
  simp only [hre]
  by_cases hd : ∀ i, t i ∈ J_N (B.D i)
  · simp only [hd, if_true, slot, ArithmeticFunction.coe_mk]
    conv_rhs => rw [Fin.prod_univ_add]
    simp only [raw, Fin.append_left, Fin.append_right]
    by_cases hz : ∀ i, t (Fin.castAdd B.j i) ≤ z X
    · simp [hz, Finset.prod_ite_eq']
    · obtain ⟨i, hi⟩ := not_forall.mp hz
      rw [if_neg hz, prod_eq_zero (mem_univ i) (if_neg hi), zero_mul]
  · obtain ⟨i, hi⟩ := not_forall.mp hd
    simp only [hd, if_false, ite_self]
    exact (prod_eq_zero (mem_univ i) (show slot B i (t i) = 0 from if_neg hi)).symm

set_option maxHeartbeats 4000000 in
theorem val_convolution (I : Finset (Fin (B.j + B.j))) (α : ℝ) :
    B.val α = signedBinom B * ∑ q ∈ Icc 1 (Y X),
      ((((∏ i ∈ Iᶜ, slot B i) * (∏ i ∈ I, slot B i)) q : ℝ) : ℂ) * e ((q:ℝ)*α) := by
  rw [mul_comm (∏ i ∈ Iᶜ, slot B i), prod_mul_prod_compl]
  simp only [Box.val, signedBinom, box_coeff]

set_option maxHeartbeats 4000000 in
theorem L_one (hX : 1 ≤ X) : 1 ≤ L X := by
  have h : (1 : ℝ) ≤ 2 * x X := by unfold x; exact_mod_cast (show 1 ≤ 2*X by omega)
  unfold L
  linarith [Real.log_nonneg h]

set_option maxHeartbeats 4000000 in
lemma slot_bound (hX : 1 ≤ X) (i : Fin (B.j + B.j)) {n : ℕ}
    (hn : 1 ≤ n) (hnY : n ≤ Y X) : |slot B i n| ≤ L X := by
  have hL := L_one hX
  change |if n ∈ J_N (B.D i) then raw B i n else 0| ≤ L X
  split_ifs
  · refine Fin.addCases (motive := fun i => |raw B i n| ≤ L X) (fun j => ?_) (fun j => ?_) i
    · simp only [raw, Fin.append_left]
      split_ifs
      · exact le_trans (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) hL
      · simpa using (zero_le_one.trans hL)
    · simp only [raw, Fin.append_right]
      split_ifs
      · have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [abs_of_nonneg (Real.log_nonneg hn')]
        have hle : (n : ℝ) ≤ 2*x X := by unfold x; exact_mod_cast hnY
        unfold L
        linarith [Real.log_le_log (by positivity : (0:ℝ) < n) hle]
      · simpa using hL
  · simpa using (zero_le_one.trans hL)

variable {ι : Type*}

set_option maxHeartbeats 4000000 in
def enumerate (I : Finset ι) : Fin I.card ≃ I :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm

set_option maxHeartbeats 4000000 in
theorem prod_enumerate {R : Type*} [CommMonoid R] (I : Finset ι) (f : ι → R) :
    (∏ i ∈ I, f i) = ∏ j : Fin I.card, f (enumerate I j) := by
  rw [prod_subtype I (p := (· ∈ I)) (fun _ => Iff.rfl)]
  exact (Fintype.prod_equiv (enumerate I) _ _ fun _ => rfl).symm

set_option maxHeartbeats 4000000 in
def base (I : Finset (Fin (B.j+B.j))) := ∏ i ∈ I, B.D i

set_option maxHeartbeats 4000000 in
theorem base_pos (I : Finset (Fin (B.j+B.j))) : 0 < base B I := prod_pos fun i _ => side_pos B i

set_option maxHeartbeats 4000000 in
theorem card_le_eight (I : Finset (Fin (B.j+B.j))) : I.card ≤ 8 :=
  (I.card_le_univ.trans_eq (Fintype.card_fin _)).trans (slot_count B)

set_option maxHeartbeats 4000000 in
theorem group_support (I : Finset (Fin (B.j+B.j))) (hI : I.Nonempty) {q : ℕ}
    (hq : (∏ i ∈ I, slot B i) q ≠ 0) : q ∈ Ico (base B I) (2^8 * base B I) := by
  rw [prod_enumerate, prod_arithmeticFunction_apply] at hq
  obtain ⟨t, ht, hne⟩ := exists_ne_zero_of_sum_ne_zero hq
  have hprod := (mem_orderedFactorizations.mp ht).1
  let D := fun j : Fin I.card => B.D (enumerate I j)
  have hd (j : Fin I.card) : t j ∈ J_N (D j) := by
    by_contra h
    exact hne (prod_eq_zero (mem_univ j)
      (show slot B (enumerate I j) (t j) = 0 from if_neg h))
  have hbase : base B I = ∏ j, D j := prod_enumerate I B.D
  rw [mem_Ico, ← hprod, hbase]
  have hi : (univ : Finset (Fin I.card)).Nonempty := ⟨⟨0, hI.card_pos⟩, mem_univ _⟩
  refine ⟨prod_le_prod' fun i _ => (mem_Ico.mp (hd i)).1, ?_⟩
  calc
    (∏ j, t j) < ∏ j, (2 * D j) := prod_lt_prod_of_nonempty₀
      (fun i _ => (side_pos B _).trans_le (mem_Ico.mp (hd i)).1)
      (fun i _ => (mem_Ico.mp (hd i)).2) hi
    _ = 2^I.card * ∏ j, D j := by simp [prod_mul_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (card_le_eight B I))

set_option maxHeartbeats 4000000 in
theorem group_bound (I : Finset (Fin (B.j+B.j))) (hI : I.Nonempty) (p : PSExponents)
    (hX : 1 ≤ X) (q : ℕ) (hqY : q ≤ Y X)
    (hdiv : ∀ j, 1 ≤ j → j ≤ 8 → ((orderedFactorizations j q).card : ℝ) ≤ x X ^ (ξ p/2)) :
    |(∏ i ∈ I, slot B i) q| ≤ x X ^ (ξ p/2) * L X ^ 8 := by
  rw [prod_enumerate, prod_arithmeticFunction_apply]
  calc
    _ ≤ ∑ t ∈ orderedFactorizations I.card q, |∏ j, slot B (enumerate I j) (t j)| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ orderedFactorizations I.card q, L X ^ 8 := by
      apply sum_le_sum
      intro t ht
      rw [abs_prod]
      calc
        _ ≤ ∏ _j : Fin I.card, L X := by
          apply prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro j _
          have hj := mem_divisors_of_mem_orderedFactorizations ht j
          exact slot_bound B hX _ (Nat.pos_of_mem_divisors hj) ((Nat.divisor_le hj).trans hqY)
        _ ≤ _ := by simpa using pow_le_pow_right₀ (L_one hX) (card_le_eight B I)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hdiv _ hI.card_pos (card_le_eight B I))
        (pow_nonneg (zero_le_one.trans (L_one hX)) _)

end
end Goldbach.Boxes

end

end RoughShiftExceptionalLibrary
