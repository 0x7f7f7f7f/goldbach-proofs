import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvImpossibleV1
import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.PriceFull

/-!
`ShaAccessExact.A01ParamAndBounds`:
Elementary `ParamV` scale inequalities (replacing upstream `money`), plus
`SmallIntegral`, `proxyV`, `proxy_smallV`, `AheadV`, `aheadV`, `discrepancyV`,
and `narrowV` over `ClosureShaAvImpossibleV1` and `p653` (`SupportsExact`).
Zero `p647` / blacklisted imports.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAccessExact

open Filter Topology Set MeasureTheory
open scoped BigOperators
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvCoarseV1.SAV
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvImpossibleV1.Terminal
open Conjectures.Bsd.ShaOpsExactSupportsFull

/-! ## 1. Elementary `ParamV` Scale Bounds -/

theorem param_t_pos (u : Param) : 0 < (u.t : ℝ) :=
  lt_of_lt_of_le (Real.exp_pos _) u.t_big

theorem param_X_eq_two_pow (u : Param) : u.X = (2 : ℝ) ^ u.t := by
  simp [Param.X, Param.r, Param.pow2Aux]

theorem param_one_lt_X (u : Param) : 1 < u.X := by
  rw [param_X_eq_two_pow]
  have ht : 0 < u.t := by
    by_contra h
    have ht0 : u.t = 0 := Nat.eq_zero_of_not_pos h
    have := u.t_big; simp [ht0] at this
    linarith [Real.exp_pos (1e100 : ℝ)]
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) ht.ne'

theorem param_X_pos (u : Param) : 0 < u.X := zero_lt_one.trans (param_one_lt_X u)

theorem param_h_eq (u : Param) : u.h = (u.t : ℝ) * Real.log 2 := by
  rw [Param.h, param_X_eq_two_pow, Real.log_pow]

theorem param_h_pos (u : Param) : 0 < u.h :=
  Real.log_pos (param_one_lt_X u)

theorem param_L_pos (u : Param) : 0 < u.L := by
  unfold Param.L; linarith [param_h_pos u]

theorem param_exp_le_t (u : Param) : Real.exp 1e100 ≤ (u.t : ℝ) := u.t_big

theorem param_const_le_t {u : Param} {c : ℝ} (hc : c ≤ 1e100) : c ≤ (u.t : ℝ) := by
  have h1 : 1 + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  linarith [u.t_big]

theorem param_exp_le_L (u : Param) : Real.exp 1e100 ≤ u.L := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this; exact this
  rw [Param.L, param_h_eq]
  nlinarith [u.t_big, Real.exp_pos (1e100 : ℝ)]

theorem param_L_pos_V (u : ParamV) : 0 < u.L := param_L_pos u.base

theorem param_X_pos_V (u : ParamV) : 0 < u.X := param_X_pos u.base

theorem param_P_eq (u : ParamV) : u.P = u.X ^ (100 * (1 + u.dim)) := by
  unfold ParamV.P Param.P ParamV.big ParamV.X ParamV.t
  rw [param_X_eq_two_pow, param_X_eq_two_pow, ← pow_mul, ← pow_mul]
  congr 1; ring

theorem param_X_pow100_le_P (u : ParamV) : u.X ^ 100 ≤ u.P := by
  rw [param_P_eq]
  refine pow_le_pow_right₀ (param_one_lt_X u.base).le ?_
  nlinarith [u.dim_pos]

theorem param_X_pow_le_P (u : ParamV) {m : ℕ} (hm : m ≤ 100) : u.X ^ m ≤ u.P :=
  (pow_le_pow_right₀ (param_one_lt_X u.base).le hm).trans (param_X_pow100_le_P u)

theorem param_P_eq_rpow (u : ParamV) : u.P = u.big.X ^ (100 : ℝ) :=
  (Real.rpow_natCast u.big.X 100).symm

theorem param_P_pos (u : ParamV) : 0 < u.P := by
  rw [param_P_eq_rpow]; exact Real.rpow_pos_of_pos (param_X_pos u.big) 100

theorem param_Y_ge_exp (u : ParamV) : Real.exp 1e100 ≤ (u.Y : ℝ) := u.y_big

theorem param_Y_pos (u : ParamV) : 0 < (u.Y : ℝ) :=
  lt_of_lt_of_le (Real.exp_pos _) u.y_big

theorem param_const_le_Y {u : ParamV} {c : ℝ} (hc : c ≤ 1e100) : c ≤ (u.Y : ℝ) := by
  have h1 : 1 + 1e100 ≤ Real.exp 1e100 := by linarith [Real.add_one_le_exp (1e100 : ℝ)]
  linarith [u.y_big]

theorem param_Y_le_X_rpow (u : ParamV) : (u.Y : ℝ) ≤ u.X := by
  have ht : (u.t : ℝ) ≥ 1 := by linarith [param_const_le_t (u := u.base) (c := 1) (by norm_num)]
  have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) :=
    u.y_small.trans (by
      calc (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
        _ = (u.t : ℝ) := Real.rpow_one _)
  have h2 : (u.t : ℝ) ≤ (2 : ℝ) ^ u.t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
  exact h1.trans (by change (u.t : ℝ) ≤ u.base.X; rw [param_X_eq_two_pow]; exact h2)

theorem param_const_le_X {u : ParamV} {c : ℝ} (hc : c ≤ 1e100) : c ≤ u.X :=
  (param_const_le_Y hc).trans (param_Y_le_X_rpow u)

theorem param_Y_pow_le_X {u : ParamV} (m : ℕ) (hm : m ≤ 1000) : (u.Y : ℝ) ^ m ≤ u.X := by
  have ht_pos : 0 < (u.t : ℝ) := param_t_pos u.base
  have ht1 : (1 : ℝ) ≤ (u.t : ℝ) := by
    linarith [param_const_le_t (u := u.base) (c := 1) (by norm_num)]
  have h1 : (u.Y : ℝ) ^ m ≤ (u.t : ℝ) := by
    calc (u.Y : ℝ) ^ m ≤ ((u.t : ℝ) ^ (1e-8 : ℝ)) ^ m :=
          pow_le_pow_left₀ (param_Y_pos u).le u.y_small m
      _ = (u.t : ℝ) ^ ((1e-8 : ℝ) * m) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
      _ ≤ (u.t : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1 (by
            have hm' : (m : ℝ) ≤ 1000 := by exact_mod_cast hm
            linarith)
      _ = (u.t : ℝ) := Real.rpow_one _
  have h2 : (u.t : ℝ) ≤ (2 : ℝ) ^ u.t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
  exact h1.trans (by change (u.t : ℝ) ≤ u.base.X; rw [param_X_eq_two_pow]; exact h2)

theorem param_steps_le_Y (u : ParamV) : (pSteps u : ℝ) ≤ (u.Y : ℝ) := by
  exact_mod_cast u.steps_bound

theorem param_steps_pos (u : ParamV) : 0 < (pSteps u : ℝ) := by
  have h1 : 0 < pSteps u := by
    unfold pSteps Param.B
    have := u.dim_pos
    positivity
  exact_mod_cast h1

theorem param_width_eq : Terminal.width = 2e90 := by
  unfold Terminal.width; norm_num

/-! ## 2. `SmallIntegral`, `proxyV`, `AheadV`, `discrepancyV`, `narrowV` -/

variable {I : Set ℝ}

def SmallIntegral (I : Set ℝ) (f : ℝ → ℝ) (C : ℝ) : Prop :=
  IntegrableOn f I volume ∧ ∫ t in I, f t ≤ C

def proxyV (u : ParamV) (s g a c₀ c D : ℝ) : ℝ :=
  (2 * g * ((c₀ + s) + (c + s)) + D) / (a * u.P)

private theorem proxy_smallV_alg {P X Y s g a c₀ c D v : ℝ}
    (hPpos : 0 < P) (hXpos : 0 < X) (hX1 : 1 ≤ X) (hX52 : 1e21 ≤ X ^ 52)
    (h32 : 32 ≤ X) (hYpos : 0 < Y) (hY1 : 1 ≤ Y) (hY2 : 2 ≤ Y)
    (hY15_X : Y ^ 15 ≤ X) (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hv : v ≤ 1e21) (hga : g ≤ a * (2 * P / X ^ 60))
    (hc₀ : c₀ ≤ X ^ 52 * s) (hc : c ≤ X ^ 52 * s) (hD : D ≤ a * (s * P / Y ^ 20)) :
    (2 * g * ((c₀ + v * s) + (c + v * s)) + D) / (a * P) ≤ s / Y ^ 15 := by
  have hap : 0 < a * P := mul_pos ha hPpos
  rw [div_le_iff₀ hap]
  have hY15 : 0 < Y ^ 15 := pow_pos hYpos 15
  have hY20 : 0 < Y ^ 20 := pow_pos hYpos 20
  have hc_sum : c₀ + v * s + (c + v * s) ≤ 4 * X ^ 52 * s := by
    have hvs : v * s ≤ 1e21 * s := mul_le_mul_of_nonneg_right hv hs.le
    nlinarith
  have ht1 : 2 * g * (c₀ + v * s + (c + v * s)) ≤ a * P * (16 / X ^ 8 * s) := by
    have h1 : 2 * g * (c₀ + v * s + (c + v * s)) ≤ 2 * g * (4 * X ^ 52 * s) :=
      mul_le_mul_of_nonneg_left hc_sum (by positivity)
    have h2 : g * (8 * X ^ 52 * s) ≤ (a * (2 * P / X ^ 60)) * (8 * X ^ 52 * s) :=
      mul_le_mul_of_nonneg_right hga (by positivity)
    have h3 : (a * (2 * P / X ^ 60)) * (8 * X ^ 52 * s) = a * P * (16 / X ^ 8 * s) := by
      field_simp [hXpos.ne']; ring
    linarith
  have h16 : 16 / X ^ 8 ≤ 1 / (2 * Y ^ 15) := by
    rw [div_le_div_iff₀ (pow_pos hXpos 8) (by positivity)]
    have hX2_8 : X ^ 2 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    nlinarith [mul_le_mul h32 hY15_X (by positivity) (by positivity)]
  have hD_le : D ≤ a * P * (1 / (2 * Y ^ 15) * s) := by
    refine hD.trans ?_
    have hY5 : (2 : ℝ) ≤ Y ^ 5 := hY2.trans (by simpa using pow_le_pow_right₀ hY1 (by norm_num : 1 ≤ 5))
    have hfrac : 1 / Y ^ 20 ≤ 1 / (2 * Y ^ 15) := by
      rw [div_le_div_iff₀ hY20 (by positivity)]
      rw [show Y ^ 20 = Y ^ 15 * Y ^ 5 by ring]; nlinarith
    have heq1 : a * (s * P / Y ^ 20) = a * P * (s * (1 / Y ^ 20)) := by ring
    have heq2 : a * P * (1 / (2 * Y ^ 15) * s) = a * P * (s * (1 / (2 * Y ^ 15))) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac hs.le) hap.le
  have ht1' : 2 * g * (c₀ + v * s + (c + v * s)) ≤ a * P * (1 / (2 * Y ^ 15) * s) :=
    ht1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h16 hs.le) hap.le)
  have hsum_eq : a * P * (1 / (2 * Y ^ 15) * s) + a * P * (1 / (2 * Y ^ 15) * s) =
      s / Y ^ 15 * (a * P) := by
    field_simp [hY15.ne']; ring
  linarith

theorem proxy_smallV [IsFiniteMeasure (volume.restrict I)] (hi : volume.real I ≤ 1e21)
    {u : ParamV} {s g a : ℝ} (hs : 0 < s) (hg : 0 < g) (ha : 0 < a)
    (hga : g ≤ a * (2 * u.P / u.X ^ 60))
    {c₀ c D : ℝ → ℝ} (h₀ : SmallIntegral I c₀ (u.X ^ 52 * s))
    (hc : SmallIntegral I c (u.X ^ 52 * s))
    (hd : SmallIntegral I D (a * (s * u.P / (u.Y : ℝ) ^ 20))) :
    SmallIntegral I (fun t => proxyV u s g a (c₀ t) (c t) (D t)) (s / (u.Y : ℝ) ^ 15) := by
  have k : Integrable (fun _ => s) (volume.restrict I) := integrable_const _
  have i₀ : Integrable (fun t => c₀ t + s) (volume.restrict I) := h₀.1.add k
  have i : Integrable (fun t => c t + s) (volume.restrict I) := hc.1.add k
  have j : Integrable (fun t => 2 * g * ((c₀ t + s) + (c t + s))) (volume.restrict I) :=
    (i₀.add i).const_mul _
  refine ⟨(j.add hd.1).div_const _, ?_⟩
  unfold proxyV
  rw [integral_div, integral_add j hd.1, integral_const_mul, integral_add i₀ i,
    integral_add h₀.1 k, integral_add hc.1 k, setIntegral_const, smul_eq_mul]
  have hP_rpow : u.P = u.big.X ^ (100 : ℝ) := param_P_eq_rpow u
  have hPpos : 0 < u.big.X ^ (100 : ℝ) := Real.rpow_pos_of_pos (param_X_pos u.big) 100
  have hd2 := hd.2
  rw [hP_rpow] at hga hd2 ⊢
  exact proxy_smallV_alg (P := u.big.X ^ (100 : ℝ)) (X := u.X) (Y := (u.Y : ℝ))
    hPpos (param_X_pos_V u) (param_one_lt_X u.base).le
    ((param_const_le_X (u := u) (c := 1e21) (by norm_num)).trans
      (by simpa using pow_le_pow_right₀ (param_one_lt_X u.base).le (by norm_num : 1 ≤ 52)))
    (param_const_le_X (u := u) (c := 32) (by norm_num))
    (param_Y_pos u) (param_const_le_Y (u := u) (c := 1) (by norm_num))
    (param_const_le_Y (u := u) (c := 2) (by norm_num))
    (param_Y_pow_le_X 15 (by norm_num))
    hs hg ha hi hga h₀.2 hc.2 hd2

def AheadV {n k : ℕ} (v s z : ℝ) (c : Terminal.Step n k → Bool → ℝ) : Prop :=
  v * s ≤ n * z - Terminal.width * ∑ i, ∑ b, c i b

theorem aheadV [IsFiniteMeasure (volume.restrict I)]
    {u : ParamV} {n k : ℕ} {s : ℝ}
    (hm : MeasurableSet I) (hi : volume.real I ≤ 1e21)
    (hd : DimensionsV u n k) (hs : 0 < s)
    {z : ℝ → ℝ} (zi : IntegrableOn z I volume)
    (hz : s / (u.Y : ℝ) ^ 7 ≤ ∫ t in I, z t)
    {c : Terminal.Step n k → Bool → ℝ → ℝ}
    (hc : ∀ i b, SmallIntegral I (c i b) (s / (u.Y : ℝ) ^ 15)) :
    ∃ t ∈ I, AheadV (targetV u) s (z t) (fun i b => c i b t) := by
  have j (i) : Integrable (fun t => ∑ b, c i b t) (volume.restrict I) :=
    integrable_finsetSum _ (fun _ _ => (hc i _).1)
  have js := integrable_finsetSum Finset.univ (fun i _ => j i)
  by_contra! h
  have h' (t) (ht : t ∈ I) : n * z t ≤
      targetV u * s + Terminal.width * ∑ i, ∑ b, c i b t := by
    specialize h t ht; unfold AheadV at h; linarith
  have k₁ := setIntegral_mono_on (zi.const_mul n)
    ((integrable_const _).add (js.const_mul Terminal.width)) hm h'
  simp only [Pi.add_apply] at k₁
  rw [integral_const_mul, integral_add (integrable_const _) (js.const_mul Terminal.width),
    setIntegral_const, smul_eq_mul, integral_const_mul,
    integral_finsetSum _ (fun i _ => j i)] at k₁
  have k₂ : (∑ i, ∫ t in I, ∑ b, c i b t) ≤
      ∑ _ : Terminal.Step n k, ∑ _ : Bool, s / (u.Y : ℝ) ^ 15 := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_finsetSum _ (fun b _ => (hc i b).1)]
    exact Finset.sum_le_sum fun b _ => (hc i b).2
  simp only [Terminal.Step, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, hd.blocks, hd.digits] at k₂
  have hYpos : 0 < (u.Y : ℝ) := param_Y_pos u
  have hY1 : 1 ≤ (u.Y : ℝ) := param_const_le_Y (u := u) (c := 1) (by norm_num)
  have hYbig : (1e92 : ℝ) ≤ (u.Y : ℝ) := param_const_le_Y (u := u) (c := 1e92) (by norm_num)
  have hwidth_nn : 0 ≤ Terminal.width := by rw [param_width_eq]; norm_num
  have h₃ := k₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k₂ hwidth_nn))
  have hlhs : (u.Y : ℝ) ^ 33 * s ≤ (n : ℝ) * ∫ t in I, z t := by
    rw [hd.blocks]
    calc (u.Y : ℝ) ^ 33 * s = (u.Y : ℝ) ^ 40 * (s / (u.Y : ℝ) ^ 7) := by
          field_simp [hYpos.ne']
      _ ≤ (u.Y : ℝ) ^ 40 * ∫ t in I, z t :=
          mul_le_mul_of_nonneg_left hz (pow_nonneg hYpos.le 40)
  have hterm1 : volume.real I * (targetV u * s) ≤ 1e21 * (u.Y : ℝ) ^ 31 * s := by
    unfold targetV
    have := mul_le_mul_of_nonneg_right hi (show 0 ≤ (u.Y : ℝ) ^ 31 * s by positivity)
    linarith
  have hterm2 : Terminal.width * ((u.Y : ℝ) ^ 40 * (pSteps u : ℝ) * (2 * (s / (u.Y : ℝ) ^ 15))) ≤
      4e90 * (u.Y : ℝ) ^ 26 * s := by
    rw [param_width_eq]
    have hstep := param_steps_le_Y u
    have h1 : (u.Y : ℝ) ^ 40 * (pSteps u : ℝ) * (2 * (s / (u.Y : ℝ) ^ 15)) ≤
        (u.Y : ℝ) ^ 40 * (u.Y : ℝ) * (2 * (s / (u.Y : ℝ) ^ 15)) := by
      gcongr
    have h2 : (u.Y : ℝ) ^ 40 * (u.Y : ℝ) * (2 * (s / (u.Y : ℝ) ^ 15)) = 2 * (u.Y : ℝ) ^ 26 * s := by
      field_simp [hYpos.ne']
    nlinarith
  have hbad : 1e21 * (u.Y : ℝ) ^ 31 * s + 4e90 * (u.Y : ℝ) ^ 26 * s < (u.Y : ℝ) ^ 33 * s := by
    have hp1 : 1e21 * (u.Y : ℝ) ^ 31 < (1 / 2) * (u.Y : ℝ) ^ 33 := by
      have : (2e21 : ℝ) < (u.Y : ℝ) ^ 2 := by nlinarith
      nlinarith [pow_pos hYpos 31]
    have hp2 : 4e90 * (u.Y : ℝ) ^ 26 < (1 / 2) * (u.Y : ℝ) ^ 33 := by
      have : (8e90 : ℝ) < (u.Y : ℝ) := by linarith
      have : (u.Y : ℝ) ≤ (u.Y : ℝ) ^ 7 := by
        simpa using pow_le_pow_right₀ hY1 (by norm_num : 1 ≤ 7)
      nlinarith [pow_pos hYpos 26]
    nlinarith
  linarith

private theorem youngV {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    a * b ≤ a ^ 2 / r + r * b ^ 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  nlinarith [sq_nonneg (a - r * b / 2), sq_nonneg (r * b)]

private theorem discrepancyV_alg {P L Y s c S : ℝ}
    (hPpos : 0 < P) (hLpos : 0 < L) (hYpos : 0 < Y) (h2Y : 2 ≤ Y)
    (hs : 0 < s) (hc : 0 < c) (hYL : 2 * Y ^ 41 ≤ L ^ (0.01 : ℝ))
    (h : S ≤ s * P / L ^ (0.01 : ℝ) * c) :
    c * (s * P / Y ^ 21) + Y ^ 21 * S ≤ c * (s * P / Y ^ 20) := by
  have hr : 0 < Y ^ 21 := pow_pos hYpos 21
  have hterm1 : c * (s * P / Y ^ 21) ≤ c * (s * P / (2 * Y ^ 20)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (mul_pos hs hPpos).le
      (by positivity) ?_) hc.le
    rw [show Y ^ 21 = Y * Y ^ 20 by ring]
    nlinarith [pow_pos hYpos 20]
  have hterm2 : Y ^ 21 * S ≤ c * (s * P / (2 * Y ^ 20)) := by
    have h1 := mul_le_mul_of_nonneg_left h hr.le
    refine h1.trans ?_
    have heq : Y ^ 21 * (s * P / L ^ (0.01 : ℝ) * c) =
        c * (s * P * (Y ^ 21 / L ^ (0.01 : ℝ))) := by ring
    rw [heq, show c * (s * P / (2 * Y ^ 20)) = c * (s * P * (1 / (2 * Y ^ 20))) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (mul_pos hs hPpos).le) hc.le
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (by positivity)]
    linarith [show Y ^ 21 * (2 * Y ^ 20) = 2 * Y ^ 41 by ring]
  have hadd : c * (s * P / (2 * Y ^ 20)) + c * (s * P / (2 * Y ^ 20)) = c * (s * P / Y ^ 20) := by ring
  linarith

theorem discrepancyV [FlagTheory.{1}] {ι : Type*} {e : Finset ι} (he : e.Nonempty)
    {u : ParamV} {s : ℝ} (hs : 0 < s) (I : Set ℝ)
    {X : ι → Type 1} [∀ i, Flags (X i)]
    (bound : ∀ i, rate (X i) ≤ s * u.P)
    {x y : (i : ι) → X i}
    (h : (𝔼 i ∈ e, dist (x i) (y i) ^ 2) ≤ s * u.P / u.L ^ (0.01 : ℝ)) :
    SmallIntegral I (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t))
      (e.card * (s * u.P / (u.Y : ℝ) ^ 20)) := by
  have hint_d : ∀ i, Integrable (fun t => dist (cut (x i) t) (cut (y i) t)) := fun i =>
    CutTheory.integrable_dist_cut (x i) (y i)
  have j := integrable_finsetSum e (fun i _ => hint_d i)
  refine ⟨j.integrableOn, (setIntegral_le_integral j (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => dist_nonneg)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => hint_d i)]
  have hYpos : 0 < (u.Y : ℝ) := param_Y_pos u
  have hr : 0 < (u.Y : ℝ) ^ 21 := pow_pos hYpos 21
  have hstep : ∑ i ∈ e, (∫ t, dist (cut (x i) t) (cut (y i) t)) ≤
      ∑ i ∈ e, (s * u.P / (u.Y : ℝ) ^ 21 + (u.Y : ℝ) ^ 21 * dist (x i) (y i) ^ 2) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [CutTheory.integral_dist_cut (x i) (y i)]
    refine (d1_le (x i) (y i)).trans ((youngV hr _ _).trans ?_)
    rw [Real.sq_sqrt rate_nonneg]
    exact add_le_add (div_le_div_of_nonneg_right (bound i) hr.le) le_rfl
  refine hstep.trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (e.card : ℝ) := by exact_mod_cast he.card_pos
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ hcard] at h
  have hYL : 2 * (u.Y : ℝ) ^ 41 ≤ u.L ^ (0.01 : ℝ) := by
    have ht_pos : 0 < (u.t : ℝ) := param_t_pos u.base
    have ht_ge : Real.exp 1e100 ≤ (u.t : ℝ) := u.base.t_big
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at this; exact this
    have hL_ge : 50 * (u.t : ℝ) ≤ u.L := by
      rw [ParamV.L, Param.L, param_h_eq]; nlinarith
    have hL_rpow : (u.t : ℝ) ^ (0.01 : ℝ) ≤ u.L ^ (0.01 : ℝ) :=
      Real.rpow_le_rpow ht_pos.le (by linarith) (by norm_num)
    have hY42 : (u.Y : ℝ) ^ 42 ≤ (u.t : ℝ) ^ (0.01 : ℝ) := by
      calc (u.Y : ℝ) ^ 42 ≤ ((u.t : ℝ) ^ (1e-8 : ℝ)) ^ 42 :=
            pow_le_pow_left₀ hYpos.le u.y_small 42
        _ = (u.t : ℝ) ^ ((1e-8 : ℝ) * (42 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]; norm_num
        _ ≤ (u.t : ℝ) ^ (0.01 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [param_const_le_t (u := u.base) (c := 1) (by norm_num)])
              (by norm_num)
    have h2Y : 2 ≤ (u.Y : ℝ) := param_const_le_Y (u := u) (c := 2) (by norm_num)
    have h2_41 : 2 * (u.Y : ℝ) ^ 41 ≤ (u.Y : ℝ) ^ 42 := by
      rw [show (u.Y : ℝ) ^ 42 = (u.Y : ℝ) * (u.Y : ℝ) ^ 41 by ring]
      nlinarith [pow_pos hYpos 41]
    exact h2_41.trans (hY42.trans hL_rpow)
  have hP_rpow : u.P = u.big.X ^ (100 : ℝ) := param_P_eq_rpow u
  have hPpos : 0 < u.big.X ^ (100 : ℝ) := Real.rpow_pos_of_pos (param_X_pos u.big) 100
  rw [hP_rpow] at h ⊢
  exact discrepancyV_alg (P := u.big.X ^ (100 : ℝ)) (L := u.L) (Y := (u.Y : ℝ))
    hPpos (param_L_pos_V u) hYpos
    (param_const_le_Y (u := u) (c := 2) (by norm_num)) hs hcard hYL h

theorem narrowV (s : Finset ℚ) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ s, d ≤ scale t / 10 := by
  refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
  refine Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr fun t _ => ?_)
  exact eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (div_pos (scale_pos t) (by norm_num : (0 : ℝ) < 10)))

end Conjectures.Bsd.ShaAccessExact
