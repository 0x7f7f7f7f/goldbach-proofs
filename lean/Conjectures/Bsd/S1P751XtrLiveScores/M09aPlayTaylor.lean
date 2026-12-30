import Conjectures.Bsd.S1P751XtrLiveScores.M06fGrade
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Gaussian hinge Taylor/heat expansion (`Taylor.lean`), `Sigma` stability (`Sigma.lean`),
   and `Ray.tail2` / `displacement` (`Lab/Tail.lean`) for S1P751XtrLiveScores. -/

noncomputable section

namespace Conjectures.Bsd.S1P751XtrLiveScores_aux

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ErXtrClean.XTR
open Conjectures.Bsd.ErXtrClean.XTR.Player
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.R12EngineLift
open Filter GermKit W2 ScaleExt
open W1 (Scale)
open W1.ScaleSeq (Q QN)
open W2.HX (Obs Knobs Sig)
open W3.XTR (Packet Tape Menu Preserves Pure hpermApply Bit accuracy Temp htail)
open HXSysGlobal.Obj
open SubOps HomOps PiOps SectorOps FrameMetric FlagCombine
open LabCore LabCore.Lab LabChannels GradeOps
open scoped Classical

namespace PlayTaylor

/-! ## 1. Gaussian Hinge Profile, `taylor`, and `heat` (`Taylor.lean`) -/

section NormalTaylor
open ProbabilityTheory MeasureTheory
open W3.Normal (owe tail owe_nonneg tail_nonneg tail_sq owe_zero tail_zero)

private abbrev gaussNu : Measure ℝ := gaussianReal 0 1

private theorem gaussNu_univ : gaussNu.real Set.univ = 1 := by
  rw [Measure.real_def, measure_univ]; simp

theorem hinge_mem (s a : ℝ) : MemLp (fun x : ℝ => max (s * x + a) 0) 2 gaussNu := by
  have hm_id : MemLp (fun x : ℝ => x) 2 gaussNu := by
    change MemLp id 2 (gaussianReal 0 1)
    exact memLp_id_gaussianReal 2
  have hbound : MemLp (fun x : ℝ => |s| * |x| + |a|) 2 gaussNu :=
    (hm_id.norm.const_mul |s|).add (memLp_const |a|)
  refine hbound.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rcases le_total (s * x + a) 0 with h | h
  · rw [max_eq_right h]; positivity
  · rw [max_eq_left h]
    calc s * x + a ≤ |s * x + a| := le_abs_self _
      _ ≤ |s * x| + |a| := abs_add_le _ _
      _ = |s| * |x| + |a| := by rw [abs_mul]

theorem hinge_integrable (s a : ℝ) : Integrable (fun x : ℝ => max (s * x + a) 0) gaussNu :=
  (hinge_mem s a).integrable (by norm_num)

theorem owe_mono (s : ℝ) : Monotone (owe s) := fun _ _ h =>
  integral_mono (hinge_integrable s _) (hinge_integrable s _) fun x =>
    max_le_max (add_le_add_right h _) le_rfl

theorem tail_mono (s : ℝ) : Monotone (tail s) := fun _ _ h => by
  unfold tail
  exact Real.sqrt_le_sqrt (integral_mono (hinge_mem s _).integrable_sq (hinge_mem s _).integrable_sq fun x =>
    pow_le_pow_left₀ (le_max_right _ _) (max_le_max (add_le_add_right h _) le_rfl) 2)

private theorem norm_id_l1 : ∫ x : ℝ, |x| ∂gaussNu ≤ 1 := by
  have hm : MemLp (fun x : ℝ => x) 2 gaussNu := by
    change MemLp id 2 (gaussianReal 0 1); exact memLp_id_gaussianReal 2
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussNu = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  have hcs : (∫ x : ℝ, |x| ∂gaussNu) ^ 2 ≤ ∫ x : ℝ, x ^ 2 ∂gaussNu := by
    set c := ∫ x : ℝ, |x| ∂gaussNu
    have h0 : 0 ≤ ∫ x : ℝ, (|x| - c) ^ 2 ∂gaussNu := integral_nonneg fun _ => sq_nonneg _
    have h1 : Integrable (fun x : ℝ => x ^ 2) gaussNu := hm.integrable_sq
    have h2 : Integrable (fun x : ℝ => 2 * c * |x|) gaussNu := (hm.norm.integrable (by norm_num)).const_mul _
    have h3 : Integrable (fun _ : ℝ => c ^ 2) gaussNu := integrable_const _
    have hexp : (fun x : ℝ => (|x| - c) ^ 2) = fun x => (x ^ 2 - 2 * c * |x|) + c ^ 2 :=
      funext fun x => by rw [sub_sq, sq_abs]; ring
    rw [hexp] at h0
    have ha := integral_add (h1.sub h2) h3
    have hs := integral_sub h1 h2
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha hs
    rw [ha, hs, integral_const_mul, integral_const] at h0
    simp only [gaussNu_univ, one_smul] at h0
    linarith
  nlinarith [integral_nonneg (μ := gaussNu) (f := fun x : ℝ => |x|) (fun _ => abs_nonneg _)]

theorem owe_lip (s a t b : ℝ) : |owe s a - owe t b| ≤ |s - t| + |a - b| := by
  unfold owe
  rw [← integral_sub (hinge_integrable s a) (hinge_integrable t b)]
  refine (abs_integral_le_integral_abs).trans ?_
  have hpt (x : ℝ) : |max (s * x + a) 0 - max (t * x + b) 0| ≤ |s - t| * |x| + |a - b| := by
    have h1 : |max (s * x + a) 0 - max (t * x + b) 0| ≤ |(s * x + a) - (t * x + b)| := by
      rcases le_total (s * x + a) 0 with h1 | h1 <;> rcases le_total (t * x + b) 0 with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
      · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
        exact (by linarith : t * x + b ≤ -((s * x + a) - (t * x + b))).trans (neg_le_abs _)
      · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
        exact (by linarith : s * x + a ≤ (s * x + a) - (t * x + b)).trans (le_abs_self _)
      · rw [max_eq_left h1, max_eq_left h2]
    refine h1.trans ?_
    have heq : (s * x + a) - (t * x + b) = (s - t) * x + (a - b) := by ring
    rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_mul])
  have hm_id : MemLp (fun x : ℝ => x) 2 gaussNu := by
    change MemLp id 2 (gaussianReal 0 1)
    exact memLp_id_gaussianReal 2
  have hi1 : Integrable (fun x : ℝ => |s - t| * |x|) gaussNu := (hm_id.norm.integrable (by norm_num)).const_mul _
  have hi2 : Integrable (fun _ : ℝ => |a - b|) gaussNu := integrable_const _
  have hle : (∫ x : ℝ, |max (s * x + a) 0 - max (t * x + b) 0| ∂gaussNu) ≤
      ∫ x : ℝ, (|s - t| * |x| + |a - b|) ∂gaussNu :=
    integral_mono ((hinge_integrable s a).sub (hinge_integrable t b)).abs (hi1.add hi2) hpt
  have ha := integral_add hi1 hi2
  rw [ha, integral_const_mul, integral_const] at hle
  simp only [gaussNu_univ, one_smul] at hle
  linarith [hle, mul_le_of_le_one_right (abs_nonneg (s - t)) norm_id_l1]

theorem tail_lip (s a t b : ℝ) : |tail s a - tail t b| ≤ |s - t| + |a - b| := by
  have hsq_id : ∫ x : ℝ, x ^ 2 ∂gaussNu = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  -- Triangle inequality in `L^2(gaussNu)` via quadratic nonnegativity!
  let f (x : ℝ) := max (s * x + a) 0
  let g (x : ℝ) := max (t * x + b) 0
  have hf := hinge_mem s a
  have hg := hinge_mem t b
  have hd_sq : ∫ x, (f x - g x) ^ 2 ∂gaussNu ≤ (|s - t| + |a - b|) ^ 2 := by
    have hm_id : MemLp (fun x : ℝ => x) 2 gaussNu := by
      change MemLp id 2 (gaussianReal 0 1)
      exact memLp_id_gaussianReal 2
    have hpt (x : ℝ) : (f x - g x) ^ 2 ≤ (|s - t| * |x| + |a - b|) ^ 2 := by
      rw [← sq_abs (f x - g x)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have h1 : |max (s * x + a) 0 - max (t * x + b) 0| ≤ |(s * x + a) - (t * x + b)| := by
        rcases le_total (s * x + a) 0 with h1 | h1 <;> rcases le_total (t * x + b) 0 with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
        · rw [max_eq_right h1, max_eq_left h2, zero_sub, abs_neg, abs_of_nonneg h2]
          exact (by linarith : t * x + b ≤ -((s * x + a) - (t * x + b))).trans (neg_le_abs _)
        · rw [max_eq_left h1, max_eq_right h2, sub_zero, abs_of_nonneg h1]
          exact (by linarith : s * x + a ≤ (s * x + a) - (t * x + b)).trans (le_abs_self _)
        · rw [max_eq_left h1, max_eq_left h2]
      refine h1.trans ?_
      have heq : (s * x + a) - (t * x + b) = (s - t) * x + (a - b) := by ring
      rw [heq]; exact (abs_add_le _ _).trans (by rw [abs_mul])
    have hi_rhs : Integrable (fun x : ℝ => (|s - t| * |x| + |a - b|) ^ 2) gaussNu :=
      ((hm_id.norm.const_mul |s - t|).add (memLp_const |a - b|)).integrable_sq
    have hle := integral_mono (hf.sub hg).integrable_sq hi_rhs hpt
    have hexp : (fun x : ℝ => (|s - t| * |x| + |a - b|) ^ 2) =
        fun x => |s - t| ^ 2 * x ^ 2 + (2 * |s - t| * |a - b|) * |x| + |a - b| ^ 2 :=
      funext fun x => by rw [add_sq, mul_pow, sq_abs, sq_abs]; ring
    rw [hexp] at hle
    dsimp only [Pi.sub_apply] at hle
    have hia : Integrable (fun x : ℝ => |s - t| ^ 2 * x ^ 2) gaussNu := hm_id.integrable_sq.const_mul _
    have hib : Integrable (fun x : ℝ => (2 * |s - t| * |a - b|) * |x|) gaussNu := (hm_id.norm.integrable (by norm_num)).const_mul _
    have hic : Integrable (fun _ : ℝ => |a - b| ^ 2) gaussNu := integrable_const _
    have ha1 := integral_add (hia.add hib) hic
    have ha2 := integral_add hia hib
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [ha1, ha2, integral_const_mul, integral_const_mul,
      integral_const, hsq_id, mul_one] at hle
    simp only [gaussNu_univ, one_smul] at hle
    have hlin : (2 * |s - t| * |a - b|) * (∫ x : ℝ, |x| ∂gaussNu) ≤ 2 * |s - t| * |a - b| :=
      mul_le_of_le_one_right (by positivity) norm_id_l1
    nlinarith
  -- Minkowski: `(tail s a - tail t b)^2 ≤ ∫ (f - g)^2`!
  have hmink : (tail s a - tail t b) ^ 2 ≤ ∫ x, (f x - g x) ^ 2 ∂gaussNu := by
    have hfg : Integrable (fun x => f x * g x) gaussNu := hf.integrable_mul hg
    have hquad (c : ℝ) :
        0 ≤ tail s a ^ 2 - 2 * c * (∫ x, f x * g x ∂gaussNu) + c ^ 2 * tail t b ^ 2 := by
      have h0 : 0 ≤ ∫ x, (f x - c * g x) ^ 2 ∂gaussNu := integral_nonneg fun _ => sq_nonneg _
      have hexp : (fun x => (f x - c * g x) ^ 2) = fun x => (f x ^ 2 - 2 * c * (f x * g x)) + c ^ 2 * g x ^ 2 :=
        funext fun x => by ring
      rw [hexp] at h0
      have ha1 := integral_add (hf.integrable_sq.sub (hfg.const_mul (2 * c))) (hg.integrable_sq.const_mul (c ^ 2))
      have hs1 := integral_sub hf.integrable_sq (hfg.const_mul (2 * c))
      dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1
      rw [ha1, hs1, integral_const_mul, integral_const_mul, ← tail_sq s a, ← tail_sq t b] at h0
      exact h0
    have hcs : ∫ x, f x * g x ∂gaussNu ≤ tail s a * tail t b := by
      by_cases ht0 : tail t b = 0
      · rw [ht0, mul_zero]
        by_contra hgt; push Not at hgt
        have hbad := hquad ((tail s a ^ 2 + 1) / (2 * ∫ x, f x * g x ∂gaussNu))
        rw [ht0, zero_pow (by norm_num), mul_zero, add_zero] at hbad
        have hne : 2 * ∫ x, f x * g x ∂gaussNu ≠ 0 := by linarith
        rw [show 2 * ((tail s a ^ 2 + 1) / (2 * ∫ x, f x * g x ∂gaussNu)) * ∫ x, f x * g x ∂gaussNu =
            tail s a ^ 2 + 1 by field_simp [hne]] at hbad
        linarith
      · have hpos : 0 < tail t b := lt_of_le_of_ne (tail_nonneg t b) (Ne.symm ht0)
        have hbad := hquad ((∫ x, f x * g x ∂gaussNu) / tail t b ^ 2)
        have hne : tail t b ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
        have hsimp : tail s a ^ 2 - 2 * ((∫ x, f x * g x ∂gaussNu) / tail t b ^ 2) * ∫ x, f x * g x ∂gaussNu +
            ((∫ x, f x * g x ∂gaussNu) / tail t b ^ 2) ^ 2 * tail t b ^ 2 =
            tail s a ^ 2 - (∫ x, f x * g x ∂gaussNu) ^ 2 / tail t b ^ 2 := by field_simp [hne]; ring
        rw [hsimp] at hbad
        have hsq' : (∫ x, f x * g x ∂gaussNu) ^ 2 ≤ (tail s a * tail t b) ^ 2 := by
          rw [mul_pow, ← div_le_iff₀ (pow_pos hpos 2)]; linarith
        have hnn := mul_nonneg (tail_nonneg s a) (tail_nonneg t b)
        nlinarith only [hsq', hnn]
    have hexp : (fun x => (f x - g x) ^ 2) = fun x => (f x ^ 2 - 2 * (f x * g x)) + g x ^ 2 :=
      funext fun x => by ring
    rw [hexp]
    have ha1 := integral_add (hf.integrable_sq.sub (hfg.const_mul 2)) hg.integrable_sq
    have hs1 := integral_sub hf.integrable_sq (hfg.const_mul 2)
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 hs1
    rw [ha1, hs1, integral_const_mul, ← tail_sq s a, ← tail_sq t b]
    linarith [hcs, show (tail s a - tail t b) ^ 2 = tail s a ^ 2 - 2 * (tail s a * tail t b) + tail t b ^ 2 by ring]
  have hsq_le : |tail s a - tail t b| ^ 2 ≤ (|s - t| + |a - b|) ^ 2 := by
    rw [sq_abs]; exact hmink.trans hd_sq
  nlinarith [abs_nonneg (tail s a - tail t b), abs_nonneg (s - t), abs_nonneg (a - b)]

def curve (s x : ℝ) : ℝ := gaussNu.real (Set.Ici (-x / s))

theorem curve_bounds (s x : ℝ) : 0 ≤ curve s x ∧ curve s x ≤ 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

theorem curve_mono {s : ℝ} (hs : 0 < s) : Monotone (curve s) :=
  fun _ _ h => measureReal_mono (Set.Ici_subset_Ici.mpr (div_le_div_of_nonneg_right (neg_le_neg h) hs.le))

private theorem gaussNu_le_volume : gaussNu ≤ volume := by
  rw [gaussNu, gaussianReal_of_var_ne_zero _ one_ne_zero]
  refine le_trans (b := volume.withDensity 1) (withDensity_mono ?_) (by simp)
  refine Filter.Eventually.of_forall fun x => ?_
  change ENNReal.ofReal (gaussianPDFReal 0 1 x) ≤ 1
  rw [ENNReal.ofReal_le_one, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have h1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))]
    exact Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)).trans (by simpa using h2)

private theorem gauss_strip {a b : ℝ} (h : a ≤ b) :
    gaussNu.real (Set.Icc a b) ≤ min 1 (b - a) := by
  apply le_min measureReal_le_one
  rw [← Real.volume_real_Icc_of_le h]
  exact ENNReal.toReal_mono (by simp) (gaussNu_le_volume _)

/-- Hinge-square Taylor expansion (`Taylor.lean`). -/
theorem taylor {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |tail s (x + y) ^ 2 - tail s x ^ 2 - (2 * y) * owe s x - curve s x * y ^ 2| ≤
      min 1 (2 * |y| / s) * y ^ 2 := by
  have i := (hinge_mem s (x + y)).integrable_sq
  have j := (hinge_mem s x).integrable_sq
  have k := (hinge_integrable s x).const_mul (2 * y)
  have l := (integrable_const (μ := gaussNu) (y ^ 2)).indicator (measurableSet_Ici (a := -x / s))
  rw [tail_sq, tail_sq, owe, curve, ← integral_const_mul, ← smul_eq_mul _ (y ^ 2),
    ← integral_indicator_const _ measurableSet_Ici]
  have hsub1 : (∫ a, max (s * a + (x + y)) 0 ^ 2 ∂gaussNu) - (∫ a, max (s * a + x) 0 ^ 2 ∂gaussNu) =
      ∫ a, (max (s * a + (x + y)) 0 ^ 2 - max (s * a + x) 0 ^ 2) ∂gaussNu := (integral_sub i j).symm
  have hsub2 : (∫ a, (max (s * a + (x + y)) 0 ^ 2 - max (s * a + x) 0 ^ 2) ∂gaussNu) -
      (∫ a, 2 * y * max (s * a + x) 0 ∂gaussNu) =
      ∫ a, ((max (s * a + (x + y)) 0 ^ 2 - max (s * a + x) 0 ^ 2) - 2 * y * max (s * a + x) 0) ∂gaussNu :=
    (integral_sub (i.sub j) k).symm
  have hsub3 : (∫ a, ((max (s * a + (x + y)) 0 ^ 2 - max (s * a + x) 0 ^ 2) - 2 * y * max (s * a + x) 0) ∂gaussNu) -
      (∫ a, (Set.Ici (-x / s)).indicator (fun _ => y ^ 2) a ∂gaussNu) =
      ∫ a, (((max (s * a + (x + y)) 0 ^ 2 - max (s * a + x) 0 ^ 2) - 2 * y * max (s * a + x) 0) -
        (Set.Ici (-x / s)).indicator (fun _ => y ^ 2) a) ∂gaussNu :=
    (integral_sub ((i.sub j).sub k) l).symm
  change |(∫ a, max (s * a + (x + y)) 0 ^ 2 ∂gaussNu) - (∫ a, max (s * a + x) 0 ^ 2 ∂gaussNu) -
      (∫ a, 2 * y * max (s * a + x) 0 ∂gaussNu) -
      (∫ a, (Set.Ici (-x / s)).indicator (fun _ => y ^ 2) a ∂gaussNu)| ≤ _
  rw [hsub1, hsub2, hsub3]
  apply abs_integral_le_integral_abs.trans
  have st := gauss_strip (a := (-x - |y|) / s) (b := (-x + |y|) / s)
    (div_le_div_of_nonneg_right (by linarith [abs_nonneg y]) hs.le)
  rw [show (-x + |y|) / s - (-x - |y|) / s = 2 * |y| / s by ring] at st
  apply le_trans _ (mul_le_mul_of_nonneg_right st (sq_nonneg y))
  rw [← smul_eq_mul _ (y ^ 2), ← integral_indicator_const _ measurableSet_Icc]
  apply integral_mono (((i.sub j).sub k).sub l).abs ((integrable_const _).indicator measurableSet_Icc)
  intro z
  dsimp only [Pi.sub_apply]
  simp only [Set.indicator, Set.mem_Ici, Set.mem_Icc, div_le_iff₀ hs, le_div_iff₀ hs]
  rw [mul_comm z s, ← add_assoc]
  have h1 : -x ≤ s * z ↔ 0 ≤ s * z + x := by constructor <;> intro <;> linarith
  have h2 : -x - |y| ≤ s * z ↔ -|y| ≤ s * z + x := by constructor <;> intro <;> linarith
  have h3 : s * z ≤ -x + |y| ↔ s * z + x ≤ |y| := by constructor <;> intro <;> linarith
  simp only [h1, h2, h3, ← abs_le]
  set a := s * z + x
  split_ifs with hIci hAbs hAbs
  · rw [max_eq_left hIci]
    rcases le_total (a + y) 0 with h | h
    · rw [max_eq_right h, zero_pow (by norm_num)]
      have hneg : a ^ 2 + 2 * y * a + y ^ 2 = (a + y) ^ 2 := by ring
      rw [show (0 : ℝ) - a ^ 2 - 2 * y * a - y ^ 2 = -(a + y) ^ 2 by ring, abs_neg, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg a, sq_nonneg y]
    · rw [max_eq_left h, show (a + y) ^ 2 - a ^ 2 - 2 * y * a - y ^ 2 = 0 by ring, abs_zero]
      exact sq_nonneg y
  · have hge : 0 ≤ a + y := by
      have hgt : |y| < a := by
        have := not_le.mp hAbs
        rw [abs_of_nonneg hIci] at this; exact this
      linarith [neg_abs_le y]
    rw [max_eq_left hIci, max_eq_left hge, show (a + y) ^ 2 - a ^ 2 - 2 * y * a - y ^ 2 = 0 by ring, abs_zero]
  · rw [max_eq_right (le_of_not_ge hIci), zero_pow (by norm_num), mul_zero, sub_zero, sub_zero]
    rcases le_total (a + y) 0 with h | h
    · rw [max_eq_right h, zero_pow (by norm_num), sub_zero, abs_zero]; exact sq_nonneg y
    · rw [max_eq_left h, sub_zero, abs_of_nonneg (sq_nonneg _)]
      have ha_neg : a ≤ 0 := le_of_not_ge hIci
      have hy_ge : a + y ≤ y := by linarith
      nlinarith
  · have hle : a + y ≤ 0 := by
      have hlt : a < -|y| := by
        have := not_le.mp hAbs
        rw [abs_of_neg (lt_of_not_ge hIci)] at this; linarith
      linarith [le_abs_self y]
    rw [max_eq_right (le_of_not_ge hIci), max_eq_right hle, zero_pow (by norm_num), mul_zero, sub_zero, sub_zero, sub_zero, abs_zero]

private def scaledGauss (s : ℝ) : Measure ℝ := Measure.map (s * ·) gaussNu
private instance (s : ℝ) : SFinite (scaledGauss s) := by unfold scaledGauss; infer_instance

private theorem tail_cv (s : ℝ) : Continuous (tail s) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
    simpa [Real.dist_eq] using tail_lip s x s y).continuous

private theorem scaled_image (s x : ℝ) :
    tail s x ^ 2 = ∫ z, max (z + x) 0 ^ 2 ∂scaledGauss s := by
  rw [scaledGauss, integral_map (by fun_prop) (by fun_prop), tail_sq]

private theorem gauss_combo (s x t u : ℝ) (e : t ^ 2 + s ^ 2 = u ^ 2) :
    tail u x ^ 2 = ∫ z, tail s (x + t * z) ^ 2 ∂gaussNu := by
  have p : (scaledGauss t).conv (scaledGauss s) = scaledGauss u := by
    simp only [scaledGauss, gaussNu, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal,
      mul_zero, zero_add]
    congr 1; ext; simp only [NNReal.coe_add, mul_one, NNReal.coe_mk]
    exact e
  have hint_u : Integrable (fun z : ℝ => max (z + x) 0 ^ 2) (scaledGauss u) := by
    rw [scaledGauss, integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (hinge_mem u x).integrable_sq
  have hint_prod : Integrable (fun q : ℝ × ℝ => max (q.1 + q.2 + x) 0 ^ 2) ((scaledGauss t).prod (scaledGauss s)) := by
    rw [← p, Measure.conv] at hint_u
    exact (integrable_map_measure (g := fun z : ℝ => max (z + x) 0 ^ 2)
      (f := fun q : ℝ × ℝ => q.1 + q.2) (by fun_prop) (by fun_prop)).mp hint_u
  rw [scaled_image, ← p, Measure.conv, integral_map (by fun_prop) (by fun_prop), integral_prod _ hint_prod]
  have h (z : ℝ) : (∫ y, max (z + y + x) 0 ^ 2 ∂scaledGauss s) = tail s (x + z) ^ 2 := by
    simp only [scaled_image, add_comm, add_left_comm]
  simp_rw [h]
  have c := tail_cv s
  rw [scaledGauss, integral_map (by fun_prop) (by fun_prop)]

def taylorC : ℝ := 2 * ∫ z : ℝ, |z| ^ 3 ∂gaussNu

theorem taylorC_nonneg : 0 ≤ taylorC :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => by positivity)

/-- Variance-increase expansion via `taylor` and Gaussian convolution (`Taylor.lean`). -/
theorem heat {s : ℝ} (hs : 0 < s) (x t u : ℝ) (e : t ^ 2 + s ^ 2 = u ^ 2) :
    |tail u x ^ 2 - tail s x ^ 2 - curve s x * t ^ 2| ≤ taylorC * (|t| / s) * t ^ 2 := by
  let D := 2 * (|t| / s) * t ^ 2
  let A := 2 * t * owe s x
  let B := curve s x * t ^ 2
  let diff (z : ℝ) := tail s (x + t * z) ^ 2 - tail s x ^ 2 - A * z - B * z ^ 2
  have err (z : ℝ) : |diff z| ≤ D * |z| ^ 3 := by
    rw [show diff z = tail s (x + t * z) ^ 2 - tail s x ^ 2 - (2 * (t * z)) * owe s x - curve s x * (t * z) ^ 2 by
      unfold diff A B; ring]
    apply (taylor hs x (t * z)).trans
    refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) (le_of_eq ?_)
    rw [show |z| ^ 3 = |z| * |z| ^ 2 by ring, sq_abs, abs_mul]
    unfold D; ring
  have htail := tail_cv s
  have integrable : Integrable (fun z : ℝ => D * |z| ^ 3) gaussNu := by
    have h : MemLp (fun z : ℝ => z) (↑(3 : ℕ)) gaussNu := by
      change MemLp id (↑(3 : ℕ)) (gaussianReal 0 1); exact memLp_id_gaussianReal 3
    exact (h.integrable_norm_pow (by decide)).const_mul _
  have i : Integrable diff gaussNu := integrable.mono' (by unfold diff; fun_prop) (Eventually.of_forall err)
  have m : MemLp (fun z : ℝ => z) 2 gaussNu := by
    change MemLp id 2 (gaussianReal 0 1); exact memLp_id_gaussianReal 2
  have j : Integrable (fun z : ℝ => B * z ^ 2) gaussNu := m.integrable_sq.const_mul _
  have k : Integrable (fun z : ℝ => A * z) gaussNu := (m.integrable (by norm_num)).const_mul _
  have v : ∫ z : ℝ, z ^ 2 ∂gaussNu = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), integral_id_gaussianReal] at h
    simpa using h
  have p (z : ℝ) : tail s (x + t * z) ^ 2 = ((diff z + B * z ^ 2) + A * z) + tail s x ^ 2 := by
    unfold diff; ring
  rw [gauss_combo s x t u e]
  simp_rw [p]
  have ha1 := integral_add ((i.add j).add k) (integrable_const (tail s x ^ 2))
  have ha2 := integral_add (i.add j) k
  have ha3 := integral_add i j
  dsimp only [Pi.add_apply] at ha1 ha2 ha3
  rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_id_gaussianReal, integral_const, v, gaussNu_univ]
  simp only [one_smul, mul_zero, mul_one, add_zero]
  have hsub : ∫ z, diff z ∂gaussNu + B + tail s x ^ 2 - tail s x ^ 2 - B = ∫ z, diff z ∂gaussNu := by ring
  change |∫ z, diff z ∂gaussNu + B + tail s x ^ 2 - tail s x ^ 2 - B| ≤ _
  rw [hsub]
  have h := abs_integral_le_integral_abs.trans (integral_mono i.abs integrable err)
  rw [integral_const_mul] at h
  exact h.trans (le_of_eq (by unfold D taylorC; ring))

end NormalTaylor

/-! ## 2. `Sigma` Stability (`Sigma.lean`) -/

section SigmaTools

def howe (s a : Hy ℝ) : Hy ℝ := hyMap₂ W3.Normal.owe s a
def hcdf (s a : Hy ℝ) : Hy ℝ := hyMap₂ curve s a

private theorem abs_germ_T (j : Stage) (f : Sample → ℝ) :
    |germ j f| = germ j (fun k => |f k|) := by
  change hyMap₂ max (germ j f) (hyMap Neg.neg (germ j f)) = _
  rw [hyMap_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun _ => rfl)

theorem htail_zero (a : Hy ℝ) : htail 0 a = max a 0 := by
  obtain ⟨st, fa, rfl⟩ := hy_single_germ a
  rw [show (0 : Hy ℝ) = germ st (fun _ => 0) from (germ_const _ _).symm]
  change hyMap₂ W3.Normal.tail (germ st (fun _ => 0)) (germ st fa) =
    hyMap₂ max (germ st fa) (germ st (fun _ => 0))
  rw [hyMap₂_germ, hyMap₂_germ]
  exact germ_eq.mpr (Eventually.of_forall fun k => W3.Normal.tail_zero (fa k))

theorem htail_lip (s a t b : Hy ℝ) : |htail s a - htail t b| ≤ |s - t| + |a - b| := by
  obtain ⟨st1, fs, fa, rfl, rfl⟩ := hy_pair_germ s a
  obtain ⟨st2, ft, fb, rfl, rfl⟩ := hy_pair_germ t b
  let q1 := Reidx.grow (Stage.le_joint_left st1 st2)
  let q2 := Reidx.grow (Stage.le_joint_right st1 st2)
  rw [show germ st1 fs = germ q1.stage (fun k => fs (q1 k)) from congrArg (germEquiv ℝ).symm (g_reidx q1 fs).symm,
    show germ st1 fa = germ q1.stage (fun k => fa (q1 k)) from congrArg (germEquiv ℝ).symm (g_reidx q1 fa).symm,
    show germ st2 ft = germ q1.stage (fun k => ft (q2 k)) from congrArg (germEquiv ℝ).symm (g_reidx q2 ft).symm,
    show germ st2 fb = germ q1.stage (fun k => fb (q2 k)) from congrArg (germEquiv ℝ).symm (g_reidx q2 fb).symm]
  simp only [htail, hyMap₂_germ]
  have h1 : germ q1.stage (fun k => W3.Normal.tail (fs (q1 k)) (fa (q1 k))) -
      germ q1.stage (fun k => W3.Normal.tail (ft (q2 k)) (fb (q2 k))) =
      germ q1.stage (fun k => W3.Normal.tail (fs (q1 k)) (fa (q1 k)) - W3.Normal.tail (ft (q2 k)) (fb (q2 k))) :=
    hyMap₂_germ (· - ·) _ _ _
  have h2 : germ q1.stage (fun k => fs (q1 k)) - germ q1.stage (fun k => ft (q2 k)) =
      germ q1.stage (fun k => fs (q1 k) - ft (q2 k)) := hyMap₂_germ (· - ·) _ _ _
  have h3 : germ q1.stage (fun k => fa (q1 k)) - germ q1.stage (fun k => fb (q2 k)) =
      germ q1.stage (fun k => fa (q1 k) - fb (q2 k)) := hyMap₂_germ (· - ·) _ _ _
  rw [h1, h2, h3, abs_germ_T, abs_germ_T, abs_germ_T,
    show germ q1.stage (fun k => |fs (q1 k) - ft (q2 k)|) + germ q1.stage (fun k => |fa (q1 k) - fb (q2 k)|) =
      germ q1.stage (fun k => |fs (q1 k) - ft (q2 k)| + |fa (q1 k) - fb (q2 k)|) from hyMap₂_germ (· + ·) _ _ _]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => tail_lip _ _ _ _)

theorem howe_lip (s a t b : Hy ℝ) : |howe s a - howe t b| ≤ |s - t| + |a - b| := by
  obtain ⟨st1, fs, fa, rfl, rfl⟩ := hy_pair_germ s a
  obtain ⟨st2, ft, fb, rfl, rfl⟩ := hy_pair_germ t b
  let q1 := Reidx.grow (Stage.le_joint_left st1 st2)
  let q2 := Reidx.grow (Stage.le_joint_right st1 st2)
  rw [show germ st1 fs = germ q1.stage (fun k => fs (q1 k)) from congrArg (germEquiv ℝ).symm (g_reidx q1 fs).symm,
    show germ st1 fa = germ q1.stage (fun k => fa (q1 k)) from congrArg (germEquiv ℝ).symm (g_reidx q1 fa).symm,
    show germ st2 ft = germ q1.stage (fun k => ft (q2 k)) from congrArg (germEquiv ℝ).symm (g_reidx q2 ft).symm,
    show germ st2 fb = germ q1.stage (fun k => fb (q2 k)) from congrArg (germEquiv ℝ).symm (g_reidx q2 fb).symm]
  simp only [howe, hyMap₂_germ]
  have h1 : germ q1.stage (fun k => W3.Normal.owe (fs (q1 k)) (fa (q1 k))) -
      germ q1.stage (fun k => W3.Normal.owe (ft (q2 k)) (fb (q2 k))) =
      germ q1.stage (fun k => W3.Normal.owe (fs (q1 k)) (fa (q1 k)) - W3.Normal.owe (ft (q2 k)) (fb (q2 k))) :=
    hyMap₂_germ (· - ·) _ _ _
  have h2 : germ q1.stage (fun k => fs (q1 k)) - germ q1.stage (fun k => ft (q2 k)) =
      germ q1.stage (fun k => fs (q1 k) - ft (q2 k)) := hyMap₂_germ (· - ·) _ _ _
  have h3 : germ q1.stage (fun k => fa (q1 k)) - germ q1.stage (fun k => fb (q2 k)) =
      germ q1.stage (fun k => fa (q1 k) - fb (q2 k)) := hyMap₂_germ (· - ·) _ _ _
  rw [h1, h2, h3, abs_germ_T, abs_germ_T, abs_germ_T,
    show germ q1.stage (fun k => |fs (q1 k) - ft (q2 k)|) + germ q1.stage (fun k => |fa (q1 k) - fb (q2 k)|) =
      germ q1.stage (fun k => |fs (q1 k) - ft (q2 k)| + |fa (q1 k) - fb (q2 k)|) from hyMap₂_germ (· + ·) _ _ _]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => owe_lip _ _ _ _)

theorem hcdf_unit (s x : Hy ℝ) : 0 ≤ hcdf s x ∧ hcdf s x ≤ 1 := by
  obtain ⟨st, fs, fx, rfl, rfl⟩ := hy_pair_germ s x
  rw [hcdf, hyMap₂_germ, show (0 : Hy ℝ) = germ st (fun _ => 0) from (germ_const _ _).symm,
    show (1 : Hy ℝ) = germ st (fun _ => 1) from (germ_const _ _).symm]
  exact ⟨(hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (curve_bounds _ _).1),
    (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => (curve_bounds _ _).2)⟩

theorem sigma_nn {I : Obj.{0}} (v w : Temp I) : 0 ≤ sigma v w := by
  unfold sigma; dsimp only
  let a := obj_single_tok I
  let h := a.choose_spec.choose_spec
  let t1 := exists_pay ((tok_payload v).trans (arrTok h (fixedTok ℝ a.choose)))
  let t2 := exists_pay ((tok_payload w).trans (arrTok (atStage h t1.choose) (fixedTok ℝ t1.choose.stage)))
  rw [show (0 : Hy ℝ) = germ t2.choose.stage (fun _ => 0) from (germ_const _ _).symm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

theorem sigma_bound {I : Obj.{0}} [fi : HFinite I] (v w : Temp I) :
    sigma v w = 0 ∨ ∃ i : I, sigma v w ^ 2 ≤ hlog 2 * (hnatToReal (hcard I) * (ieval v i - ieval w i) ^ 2) := by
  unfold sigma; dsimp only
  let a := obj_single_tok I
  let h := a.choose_spec.choose_spec
  let t1 := exists_pay ((tok_payload v).trans (arrTok h (fixedTok ℝ a.choose)))
  let t2 := exists_pay ((tok_payload w).trans (arrTok (atStage h t1.choose) (fixedTok ℝ t1.choose.stage)))
  let q := t1.choose.comp t2.choose
  have hI := atStage h q
  have hfin := (finiteAt hI).mp fi.out
  have hor := (Ultrafilter.eventually_or (f := uf.map (trim t2.choose.stage))).mp
    (Eventually.of_forall fun k => Classical.em (IsEmpty (a.choose_spec.choose (q k))))
  rcases hor with hemp | hne
  · left
    rw [show (0 : Hy ℝ) = germ t2.choose.stage (fun _ => 0) from (germ_const _ _).symm]
    refine germ_eq.mpr (hemp.mono fun k hk => ?_)
    dsimp only [q, Reidx.comp] at hk
    haveI : IsEmpty (a.choose_spec.choose (t1.choose (t2.choose k))) := hk
    simp
  · right
    have hboth := hfin.and (hne.mono fun k hk => not_isEmpty_iff.mp hk)
    obtain ⟨r, _, hr⟩ := reindex_of_eventually hboth
    dsimp only [q, Reidx.comp] at hr
    have hex (k : Sample) : ∃ i : a.choose_spec.choose (t1.choose (t2.choose (r k))),
        ∀ j : a.choose_spec.choose (t1.choose (t2.choose (r k))),
          (t1.choose_spec.choose (t2.choose (r k)) j - t2.choose_spec.choose (r k) j) ^ 2 ≤
          (t1.choose_spec.choose (t2.choose (r k)) i - t2.choose_spec.choose (r k) i) ^ 2 := by
      have := (hr k).1; have := (hr k).2
      exact Finite.exists_max _
    choose is his using hex
    let i0 : I := pack (atStage hI r) is
    refine ⟨i0, ?_⟩
    have hv0 := fixedPay (x := (ieval v i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) r) (payPack _ is))
    have hw0 := fixedPay (x := (ieval w i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt t2.choose_spec.choose_spec.symm r) (payPack _ is))
    have hsig : germ t2.choose.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (t1.choose_spec.choose (t2.choose k) j - t2.choose_spec.choose k j) ^ 2)) =
        germ r.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (t1.choose_spec.choose (t2.choose (r k)) j - t2.choose_spec.choose (r k) j) ^ 2)) :=
      congrArg (germEquiv ℝ).symm (g_reidx r _).symm
    have h2g : (2 : Hy ℝ) = germ r.stage (fun _ => (2 : ℝ)) := by
      rw [show (2 : Hy ℝ) = 1 + 1 by norm_num,
        show (1 : Hy ℝ) = germ r.stage (fun _ => (1 : ℝ)) from (germ_const _ _).symm,
        show germ r.stage (fun _ => (1 : ℝ)) + germ r.stage (fun _ => (1 : ℝ)) =
          germ r.stage (fun _ => (1 : ℝ) + 1) from hyMap₂_germ (· + ·) _ _ _]
      exact germ_eq.mpr (Eventually.of_forall fun _ => by norm_num)
    rw [hsig, cardAt (atStage hI r), hv0, hw0, hnatToReal, hlog, h2g, hyMap_germ, hyMap_germ, sq, sq]
    change hyMap₂ (· * ·) _ _ ≤ hyMap₂ (· * ·) _ (hyMap₂ (· * ·) _ (hyMap₂ (· * ·) (hyMap₂ (· - ·) _ _) (hyMap₂ (· - ·) _ _)))
    simp only [hyMap₂_germ]
    refine (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => ?_)
    have : Finite (a.choose_spec.choose (t1.choose (t2.choose (r k)))) := (hr k).1
    letI : Fintype (a.choose_spec.choose (t1.choose (t2.choose (r k)))) := Fintype.ofFinite _
    dsimp only [q, Reidx.comp]
    rw [← sq, Real.sq_sqrt (mul_nonneg (Real.log_nonneg (by norm_num)) (tsum_nonneg fun _ => sq_nonneg _)),
      tsum_fintype, Nat.card_eq_fintype_card, ← sq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by norm_num))
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun j _ => his k j

theorem sigma_mild {I : Obj.{0}} [HFinite I] {v w : Temp I} {A : Scale}
    (card : A.Mod (hnatToReal (hcard I))) (mv : ∀ i, A.Mod (ieval v i)) (mw : ∀ i, A.Mod (ieval w i)) :
    A.Mod (sigma v w) := by
  rcases sigma_bound v w with h | ⟨i, h⟩
  · rw [h]; exact mod_zero A
  · have hlog2 : A.Mod (hlog 2) := mod_of_abs_le (mod_one A) (by
      rw [abs_one, abs_of_nonneg (by linarith only [log_two.1])]; exact log_two.2)
    have hsq_mod : A.Mod (hlog 2 * (hnatToReal (hcard I) * (ieval v i - ieval w i) ^ 2)) :=
      mod_mul hlog2 (mod_mul card (by rw [sq]; exact mod_mul (mod_sub (mv i) (mw i)) (mod_sub (mv i) (mw i))))
    have hsig_sq : A.Mod (sigma v w ^ 2) := mod_of_abs_le hsq_mod (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by
        exact mul_nonneg (by linarith only [log_two.1]) (mul_nonneg (real_nat_nn _) (sq_nonneg _)))]
      exact h)
    have hle : |sigma v w| ≤ sigma v w ^ 2 + 1 := by
      rw [abs_of_nonneg (sigma_nn v w)]; nlinarith only [sq_nonneg (sigma v w - 1)]
    exact mod_of_abs_le (mod_add hsig_sq (mod_one A)) (hle.trans (le_abs_self _))

private theorem real_sqrt_tsum_lip {α : Type} [Fintype α] (f1 g1 f2 g2 : α → ℝ) (i0 : α)
    (hi : ∀ j, |(f1 j - g1 j) ^ 2 - (f2 j - g2 j) ^ 2| ≤ |(f1 i0 - g1 i0) ^ 2 - (f2 i0 - g2 i0) ^ 2|) :
    |Real.sqrt (Real.log 2 * ∑' j, (f1 j - g1 j) ^ 2) ^ 2 -
      Real.sqrt (Real.log 2 * ∑' j, (f2 j - g2 j) ^ 2) ^ 2| ≤
      Real.log 2 * ((Nat.card α : ℝ) * |(f1 i0 - g1 i0) ^ 2 - (f2 i0 - g2 i0) ^ 2|) := by
  rw [Real.sq_sqrt (mul_nonneg (Real.log_nonneg (by norm_num)) (tsum_nonneg fun _ => sq_nonneg _)),
    Real.sq_sqrt (mul_nonneg (Real.log_nonneg (by norm_num)) (tsum_nonneg fun _ => sq_nonneg _)),
    tsum_fintype, tsum_fintype, Nat.card_eq_fintype_card, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.log_nonneg (by norm_num)), ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Real.log_nonneg (by norm_num))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) fun j _ => hi j

private theorem germ_lip_sq_step (s : Stage) (a b c d e l : Sample → ℝ)
    (h : ∀ k, |(a k) ^ 2 - (b k) ^ 2| ≤ l k * (e k * |(c k) ^ 2 - (d k) ^ 2|)) :
    |germ s a ^ 2 - germ s b ^ 2| ≤ germ s l * (germ s e * |germ s c ^ 2 - germ s d ^ 2|) := by
  have hm (x y : Sample → ℝ) : germ s x * germ s y = germ s (fun k => x k * y k) := hyMap₂_germ (· * ·) _ _ _
  have hs (x y : Sample → ℝ) : germ s x - germ s y = germ s (fun k => x k - y k) := hyMap₂_germ (· - ·) _ _ _
  rw [sq, sq, sq, sq, hm, hm, hs, abs_germ_T, hm, hm, hs, abs_germ_T, hm, hm]
  exact (hyPred₂_iff (· ≤ ·)).mpr (Eventually.of_forall fun k => by simpa only [← sq] using h k)

theorem sigma_lip_sq {I : Obj.{0}} [fi : HFinite I] (v w v' w' : Temp I) :
    sigma v w = sigma v' w' ∨ ∃ i : I,
      |sigma v w ^ 2 - sigma v' w' ^ 2| ≤
        hlog 2 * (hnatToReal (hcard I) * |(ieval v i - ieval w i) ^ 2 - (ieval v' i - ieval w' i) ^ 2|) := by
  -- Pull all 4 temps onto a single joint stage!
  let a := obj_single_tok I
  let h := a.choose_spec.choose_spec
  let t1 := exists_pay ((tok_payload v).trans (arrTok h (fixedTok ℝ a.choose)))
  let t2 := exists_pay ((tok_payload w).trans (arrTok (atStage h t1.choose) (fixedTok ℝ t1.choose.stage)))
  let t3 := exists_pay ((tok_payload v').trans (arrTok (atStage (atStage h t1.choose) t2.choose) (fixedTok ℝ t2.choose.stage)))
  let t4 := exists_pay ((tok_payload w').trans (arrTok (atStage (atStage (atStage h t1.choose) t2.choose) t3.choose) (fixedTok ℝ t3.choose.stage)))
  let q := ((t1.choose.comp t2.choose).comp t3.choose).comp t4.choose
  have hI := atStage h q
  have hv_pay : payload v = pay t4.choose.stage (fun k => t1.choose_spec.choose (t2.choose (t3.choose (t4.choose k)))) :=
    payAt (payAt (payAt t1.choose_spec.choose_spec.symm t2.choose) t3.choose) t4.choose
  have hw_pay : payload w = pay t4.choose.stage (fun k => t2.choose_spec.choose (t3.choose (t4.choose k))) :=
    payAt (payAt t2.choose_spec.choose_spec.symm t3.choose) t4.choose
  have hv'_pay : payload v' = pay t4.choose.stage (fun k => t3.choose_spec.choose (t4.choose k)) :=
    payAt t3.choose_spec.choose_spec.symm t4.choose
  have hw'_pay : payload w' = pay t4.choose.stage t4.choose_spec.choose := t4.choose_spec.choose_spec.symm
  have hsig_eq (x y : Temp I) (xs ys : ∀ k, a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose k)))) → ℝ)
      (hx : payload x = pay t4.choose.stage xs) (hy : payload y = pay t4.choose.stage ys) :
      sigma x y = germ t4.choose.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (xs k j - ys k j) ^ 2)) := by
    unfold sigma; dsimp only
    let s1 := exists_pay ((tok_payload x).trans (arrTok h (fixedTok ℝ a.choose)))
    let s2 := exists_pay ((tok_payload y).trans (arrTok (atStage h s1.choose) (fixedTok ℝ s1.choose.stage)))
    let qL := Reidx.grow (Stage.le_joint_left s2.choose.stage t4.choose.stage)
    let qR := Reidx.grow (Stage.le_joint_right s2.choose.stage t4.choose.stage)
    have hA_eq : ∀ᶠ k in base qL.stage, a.choose_spec.choose (s1.choose (s2.choose (qL k))) =
        a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (qR k))))) := by
      have hg1 : GermKit.g qL.stage (fun k => a.choose_spec.choose (s1.choose (s2.choose (qL k)))) =
          GermKit.g qL.stage (fun k => a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (qR k)))))) :=
        (atStage (atStage (atStage h s1.choose) s2.choose) qL).symm.trans (atStage hI qR)
      exact GermKit.geq.mp hg1
    have hx_r : payload x = pay qL.stage (fun k => xs (qR k)) := payAt hx qR
    have hy_r : payload y = pay qL.stage (fun k => ys (qR k)) := payAt hy qR
    have hx_eq := GermKit.geq.mp ((payAt (payAt s1.choose_spec.choose_spec.symm s2.choose) qL).symm.trans hx_r)
    have hy_eq := GermKit.geq.mp ((payAt s2.choose_spec.choose_spec.symm qL).symm.trans hy_r)
    rw [show germ s2.choose.stage _ = germ qL.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (s1.choose_spec.choose (s2.choose (qL k)) j - s2.choose_spec.choose (qL k) j) ^ 2)) from
        congrArg (germEquiv ℝ).symm (g_reidx qL _).symm,
      show germ t4.choose.stage _ = germ qL.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (xs (qR k) j - ys (qR k) j) ^ 2)) from
        congrArg (germEquiv ℝ).symm (g_reidx qR _).symm]
    refine germ_eq.mpr ?_
    filter_upwards [hA_eq, hx_eq, hy_eq] with k hA hxe hye
    have htr : ∀ {X1 X2 : Type} (hX : X1 = X2) (f1 g1 : X1 → ℝ) (f2 g2 : X2 → ℝ),
        (⟨X1 → ℝ, f1⟩ : GermKit.D.{0}) = ⟨X2 → ℝ, f2⟩ → (⟨X1 → ℝ, g1⟩ : GermKit.D.{0}) = ⟨X2 → ℝ, g2⟩ →
        Real.sqrt (Real.log 2 * ∑' j : X1, (f1 j - g1 j) ^ 2) = Real.sqrt (Real.log 2 * ∑' j : X2, (f2 j - g2 j) ^ 2) := by
      intro X1 X2 hX f1 g1 f2 g2 hf hg; subst hX; cases hf; cases hg; rfl
    exact htr hA _ _ _ _ hxe hye
  have hfin := (finiteAt hI).mp fi.out
  have hor := (Ultrafilter.eventually_or (f := uf.map (trim t4.choose.stage))).mp
    (Eventually.of_forall fun k => Classical.em (IsEmpty (a.choose_spec.choose (q k))))
  rcases hor with hemp | hne
  · left
    rw [hsig_eq v w _ _ hv_pay hw_pay, hsig_eq v' w' _ _ hv'_pay hw'_pay]
    refine germ_eq.mpr (hemp.mono fun k hk => ?_)
    dsimp only [q, Reidx.comp] at hk
    haveI : IsEmpty (a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose k))))) := hk
    simp
  · right
    have hboth := hfin.and (hne.mono fun k hk => not_isEmpty_iff.mp hk)
    obtain ⟨r, _, hr⟩ := reindex_of_eventually hboth
    dsimp only [q, Reidx.comp] at hr
    let vs (k : Sample) := t1.choose_spec.choose (t2.choose (t3.choose (t4.choose (r k))))
    let ws (k : Sample) := t2.choose_spec.choose (t3.choose (t4.choose (r k)))
    let vs' (k : Sample) := t3.choose_spec.choose (t4.choose (r k))
    let ws' (k : Sample) := t4.choose_spec.choose (r k)
    have hex (k : Sample) : ∃ i : a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (r k))))),
        ∀ j : a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (r k))))),
          |(vs k j - ws k j) ^ 2 - (vs' k j - ws' k j) ^ 2| ≤
          |(vs k i - ws k i) ^ 2 - (vs' k i - ws' k i) ^ 2| := by
      have := (hr k).1; have := (hr k).2
      exact Finite.exists_max _
    choose is his using hex
    let i0 : I := pack (atStage hI r) is
    refine ⟨i0, ?_⟩
    have hv0 := fixedPay (x := (ieval v i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt hv_pay r) (payPack _ is))
    have hw0 := fixedPay (x := (ieval w i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt hw_pay r) (payPack _ is))
    have hv'0 := fixedPay (x := (ieval v' i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt hv'_pay r) (payPack _ is))
    have hw'0 := fixedPay (x := (ieval w' i0 : fixed ℝ)) (evalPay (fixedTok ℝ r.stage) (payAt hw'_pay r) (payPack _ is))
    have h2g : (2 : Hy ℝ) = germ r.stage (fun _ => (2 : ℝ)) := by
      rw [show (2 : Hy ℝ) = 1 + 1 by norm_num,
        show (1 : Hy ℝ) = germ r.stage (fun _ => (1 : ℝ)) from (germ_const _ _).symm,
        show germ r.stage (fun _ => (1 : ℝ)) + germ r.stage (fun _ => (1 : ℝ)) =
          germ r.stage (fun _ => (1 : ℝ) + 1) from hyMap₂_germ (· + ·) _ _ _]
      exact germ_eq.mpr (Eventually.of_forall fun _ => by norm_num)
    have hsig1 : germ t4.choose.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (t1.choose_spec.choose (t2.choose (t3.choose (t4.choose k))) j - t2.choose_spec.choose (t3.choose (t4.choose k)) j) ^ 2)) =
        germ r.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (vs k j - ws k j) ^ 2)) :=
      congrArg (germEquiv ℝ).symm (g_reidx r _).symm
    have hsig2 : germ t4.choose.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (t3.choose_spec.choose (t4.choose k) j - t4.choose_spec.choose k j) ^ 2)) =
        germ r.stage (fun k => Real.sqrt (Real.log 2 * ∑' j, (vs' k j - ws' k j) ^ 2)) :=
      congrArg (germEquiv ℝ).symm (g_reidx r _).symm
    have hcard_g : hnatToReal (hcard I) = germ r.stage (fun k => (Nat.card (a.choose_spec.choose (q (r k))) : ℝ)) := by
      rw [cardAt (atStage hI r), hnatToReal, hyMap_germ]
    have hlog2_g : hlog 2 = germ r.stage (fun _ => Real.log 2) := by
      rw [h2g, hlog, hyMap_germ]
    have hsub_g (f1 f2 : Sample → ℝ) : germ r.stage f1 - germ r.stage f2 = germ r.stage (fun k => f1 k - f2 k) := hyMap₂_germ (· - ·) _ _ _
    rw [hsig_eq v w _ _ hv_pay hw_pay, hsig_eq v' w' _ _ hv'_pay hw'_pay, hsig1, hsig2,
      hcard_g, hlog2_g, hv0, hw0, hv'0, hw'0, hsub_g, hsub_g]
    refine germ_lip_sq_step r.stage _ _ _ _ _ _ fun k => ?_
    have : Finite (a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (r k)))))) := (hr k).1
    letI : Fintype (a.choose_spec.choose (t1.choose (t2.choose (t3.choose (t4.choose (r k)))))) := Fintype.ofFinite _
    dsimp only [q, Reidx.comp]
    exact real_sqrt_tsum_lip (vs k) (ws k) (vs' k) (ws' k) (is k) (his k)

theorem sigma_stable {I : Obj.{0}} [HFinite I] {v w v' w' : Temp I} {A : Scale}
    (card : A.Mod (hnatToReal (hcard I)))
    (mv : ∀ i, A.Mod (ieval v i)) (mw : ∀ i, A.Mod (ieval w i))
    (ev : ∀ i, W1.AlmostEq A.v (ieval v i) (ieval v' i))
    (ew : ∀ i, W1.AlmostEq A.v (ieval w i) (ieval w' i)) :
    W1.AlmostEq A.v (sigma v w) (sigma v' w') := by
  rcases sigma_lip_sq v w v' w' with h | ⟨i, h⟩
  · change W1.Much A.v (sigma v w - sigma v' w') 1; rw [h, sub_self]; exact much_zero _
  · have hsq_le : (sigma v w - sigma v' w') ^ 2 ≤ |sigma v w ^ 2 - sigma v' w' ^ 2| := by
      have hnn1 := sigma_nn v w; have hnn2 := sigma_nn v' w'
      have heq : sigma v w ^ 2 - sigma v' w' ^ 2 = (sigma v w - sigma v' w') * (sigma v w + sigma v' w') := by ring
      rw [heq, abs_mul, abs_of_nonneg (add_nonneg hnn1 hnn2), ← sq_abs]
      have hle : |sigma v w - sigma v' w'| ≤ sigma v w + sigma v' w' :=
        abs_le.mpr ⟨by linarith only [hnn1, hnn2], by linarith only [hnn1, hnn2]⟩
      rw [sq]; exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    have hdiff_m : W1.Much A.v ((ieval v i - ieval w i) - (ieval v' i - ieval w' i)) 1 := by
      have heq : (ieval v i - ieval w i) - (ieval v' i - ieval w' i) = (ieval v i - ieval v' i) + -(ieval w i - ieval w' i) := by ring
      rw [heq]; exact much_add (ev i) (much_neg (ew i))
    have hsum_mod : A.Mod ((ieval v i - ieval w i) + (ieval v' i - ieval w' i)) := by
      have mv' : A.Mod (ieval v' i) := by
        have hlt : |ieval v i - ieval v' i| ≤ 1 := by
          by_contra hgt; push Not at hgt; exact ev i ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
        have habs : |ieval v' i| ≤ |ieval v i| + 1 := by
          have h1 := abs_sub_abs_le_abs_sub (ieval v' i) (ieval v i)
          rw [abs_sub_comm] at h1; linarith only [h1, hlt]
        exact mod_of_abs_le (mod_add (mod_of_abs_le (mv i) (by rw [abs_abs])) (mod_one A))
          (habs.trans (le_abs_self _))
      have mw' : A.Mod (ieval w' i) := by
        have hlt : |ieval w i - ieval w' i| ≤ 1 := by
          by_contra hgt; push Not at hgt; exact ew i ⟨0, by rw [pow_zero, one_mul, abs_one]; exact hgt.le⟩
        have habs : |ieval w' i| ≤ |ieval w i| + 1 := by
          have h1 := abs_sub_abs_le_abs_sub (ieval w' i) (ieval w i)
          rw [abs_sub_comm] at h1; linarith only [h1, hlt]
        exact mod_of_abs_le (mod_add (mod_of_abs_le (mw i) (by rw [abs_abs])) (mod_one A))
          (habs.trans (le_abs_self _))
      exact mod_add (mod_sub (mv i) (mw i)) (mod_sub mv' mw')
    have hlog2 : A.Mod (hlog 2) := mod_of_abs_le (mod_one A) (by
      rw [abs_one, abs_of_nonneg (by linarith only [log_two.1])]; exact log_two.2)
    have hprod_m : W1.Much A.v (hlog 2 * (hnatToReal (hcard I) * |(ieval v i - ieval w i) ^ 2 - (ieval v' i - ieval w' i) ^ 2|)) 1 := by
      have hsq_eq : |(ieval v i - ieval w i) ^ 2 - (ieval v' i - ieval w' i) ^ 2| =
          |(ieval v i - ieval w i) - (ieval v' i - ieval w' i)| * |(ieval v i - ieval w i) + (ieval v' i - ieval w' i)| := by
        rw [← abs_mul]; congr 1; ring
      rw [hsq_eq]
      have hm1 : W1.Much A.v |(ieval v i - ieval w i) - (ieval v' i - ieval w' i)| 1 :=
        fun ⟨k, hk⟩ => hdiff_m ⟨k, by rwa [abs_abs] at hk⟩
      have hgr : W1.Grow A.v (hlog 2 * (hnatToReal (hcard I) * |(ieval v i - ieval w i) + (ieval v' i - ieval w' i)|)) 1 :=
        mod_mul hlog2 (mod_mul card (mod_of_abs_le hsum_mod (by rw [abs_abs])))
      have hm2 := much_mul_grow hm1 hgr
      have heq : |(ieval v i - ieval w i) - (ieval v' i - ieval w' i)| *
          (hlog 2 * (hnatToReal (hcard I) * |(ieval v i - ieval w i) + (ieval v' i - ieval w' i)|)) =
          hlog 2 * (hnatToReal (hcard I) * (|(ieval v i - ieval w i) - (ieval v' i - ieval w' i)| * |(ieval v i - ieval w i) + (ieval v' i - ieval w' i)|)) := by ring
      rwa [heq] at hm2
    have hsq_m : W1.Much A.v ((sigma v w - sigma v' w') ^ 2) 1 :=
      much_of_abs_le hprod_m (by
        rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (mul_nonneg (by linarith only [log_two.1]) (mul_nonneg (real_nat_nn _) (abs_nonneg _)))]
        exact hsq_le.trans h)
    intro ⟨k, hk⟩; apply hsq_m; refine ⟨2 * k, ?_⟩
    have hk' : (1 : Hy ℝ) ≤ max 2 |A.v| ^ k * |sigma v w - sigma v' w'| := by
      simpa only [abs_one, one_mul, mul_one] using hk
    have h1 : (1 : Hy ℝ) ≤ (max 2 |A.v| ^ k * |sigma v w - sigma v' w'|) ^ 2 := by nlinarith only [hk']
    rw [mul_pow, ← pow_mul, mul_comm k 2, ← abs_pow] at h1
    simpa only [abs_one, one_mul, mul_one] using h1

end SigmaTools

end PlayTaylor

/-! ## 3. `Ray.tail2_add` & `Ray.displacement` -/

namespace LabCore.Lab
section LabTailDisplacement
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} [EngineHxLaws C] {E : Lab C}

theorem Ray.tail2_add (Y Z : E.Ray) (a : G.R) : (Y + Z).tail2 Y a = Z.tail2 0 a := by
  unfold Ray.tail2
  refine congrArg E.mean (funext fun w => ?_)
  obtain ⟨F, y, z, _⟩ := flagFrame (Y w) (Z w)
  have ma : G.Mod a.val := mod_mem a.property
  change (flagAdd (Y w) (Z w)).tail (Y w) a ^ 2 = (Z w).tail (flagConst (E.V w) 0 (mod_zero G)) a ^ 2
  rw [flag_tail_eq, flag_tail_eq, flag_d_sq_pair, flag_d_sq_pair,
    flag_d_sq_code (((y.add z).shift a.val ma).sup y) y,
    flag_d_sq_code ((z.shift a.val ma).sup (Frame.Code.const F 0 (mod_zero G))) (Frame.Code.const F 0 (mod_zero G))]
  refine congrArg (hsum (I := F.index)) (funext fun i => congrArg (fun t => t ^ 2 * F.mass i) ?_)
  change res G (max (y.val i + z.val i + a.val) (y.val i)) - res G (y.val i) =
    res G (max (z.val i + a.val) 0) - res G 0
  rcases le_total (z.val i + a.val) 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith only [h]), sub_self, sub_self]
  · rw [max_eq_left h, max_eq_left (by linarith only [h]),
      res_add_of_mod (mod_add (y.mod i) (z.mod i)) ma,
      res_add_of_mod (y.mod i) (z.mod i),
      res_add_of_mod (z.mod i) ma, res_zero G]; ring

theorem Ray.displacement {p : G.R} {X Y Z : E.Ray} (e : Ray.Near p X (Y + Z)) (a : G.R)
    (m : W1.Grow p.val (Z.tail2 0 a).val 1) :
    W1.AlmostEq p.val (X.tail2 Y a).val (Z.tail2 0 a).val := by
  have hk := Ray.tail2_add Y Z a
  rw [← hk] at m ⊢
  exact e.tail (Ray.Near.refl Y) m

end LabTailDisplacement
end LabCore.Lab

end Conjectures.Bsd.S1P751XtrLiveScores_aux
end