import Conjectures.TriangleLogSaving.Zc02.Fejer
import Conjectures.TriangleLogSaving.Zc02.Grid
import Conjectures.TriangleLogSaving.Zc02.Base
import Conjectures.TriangleLogSaving.Zc02.Defs

open Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

namespace ZDen

/- Adapted the multiplicity conversion from lingfengalg's Pc04.MontgomeryUpper. -/
private theorem pair_form (Z : ZetaZeroEnumeration) (hrh : RiemannHypothesis)
    {T : ℝ} {S : Finset ℝ} (hS : ZDensityWindow.full T S) (u : ℝ) :
    (∑ y ∈ S, ∑ z ∈ S, (ZDensityWindow.mu y:ℝ)*ZDensityWindow.mu z *
      ((16 / (16 + (y-z)^2)) * Real.cos ((y-z) * u))) = F2 Z T u := by
  have hpt (y : ℝ) : ZDensityWindow.rho y = critPt y := by
    unfold ZDensityWindow.rho critPt
    rw [mul_comm Complex.I]
  have hm (y : ℝ) : ZDensityWindow.mu y = AM110Seed.ord y := by
    unfold ZDensityWindow.mu AM110Seed.ord
    rw [hpt]
  have hf (y : ℝ) : y ∈ S ↔ y ∈ Set.Ioc 0 T ∧ 0 < AM110Seed.ord y := by
    rw [hS y, AM110Seed.ord_pos_iff, Set.mem_Ioc]
    simp only [ZDensityWindow.hit, hpt, CriticalStripZeros, Set.mem_ofPred_eq, critPt_re]
    norm_num
    tauto
  unfold F2
  rw [posNum_sum_eq_full Z hrh hf (fun y => ∑ n ∈ posNum Z T,
    (16 / (16 + (y - (Z.zero n).im)^2)) * Real.cos ((y - (Z.zero n).im) * u))]
  refine sum_congr rfl fun y _ => ?_
  rw [posNum_sum_eq_full Z hrh hf (fun z =>
    (16 / (16 + (y-z)^2)) * Real.cos ((y-z) * u)), nsmul_eq_mul, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [nsmul_eq_mul, hm y, hm z, mul_assoc]

theorem pairs (hrh : RiemannHypothesis) (hsharp : ∀ Z : ZetaZeroEnumeration, ∃ C : ℝ, 0 < C ∧ ∀ (L T : ℝ), 0 ≤ L → 2 ≤ T →
      100*L ≤ 99*Real.log T → Real.pi * F2 Z T L ≤
      T * ((101/100*Real.exp (-4*L) + 1/100*Real.exp (-2*L))*(Real.log T)^2 + 55/100*L + C)) :
    ∀ᶠ T : ℝ in Filter.atTop, ∀ S : Finset ℝ, ZDensityWindow.full T S →
      (∑ y ∈ S, ∑ z ∈ S, if |y-z| ≤ 1/(100*Real.log T)
        then (ZDensityWindow.mu y:ℝ)*ZDensityWindow.mu z else 0) ≤ (234/1000)*T*Real.log T := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨C, hC, sharp⟩ := hsharp Z
  filter_upwards [eventually_ge_atTop (2 : ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (1000*C))] with T hT hl hc
  intro S hS
  let N : ℕ := ⌊99 * Real.log T⌋₊
  have ht : 0 < T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hn₁ : 98*Real.log T ≤ (N : ℝ) := by
    dsimp only [N]
    linarith [Nat.lt_floor_add_one (99 * Real.log T)]
  have hn₂ : (N : ℝ) ≤ 99*Real.log T := Nat.floor_le (by positivity)
  have hn : 0 < (N:ℝ) := by linarith
  have hf := fejer S ZDensityWindow.mu N (Real.log T) hl (by linarith)
  simp_rw [pair_form Z hrh hS] at hf
  have hg := grid C (Real.log T) N hC hl hn₁ hn₂ hc
  apply (mul_le_mul_iff_right₀ (show 0 < Real.pi * ((99/100:ℝ) * (N:ℝ)^2) by positivity)).mp
  rw [mul_assoc Real.pi]
  refine (mul_le_mul_of_nonneg_left hf Real.pi_pos.le).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hg ht.le).trans ?_)
  · simp only [mul_sum]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    apply sharp _ T (by positivity) hT
    have hi' : (i:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast (mem_range.mp hj).le
    rw [mul_div_cancel₀ _ (by norm_num : (100:ℝ) ≠ 0), abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  · have hpi : (725/1000:ℝ) ≤ Real.pi * (99/100) * (234/1000) := by
      linarith [Real.pi_gt_d2]
    linarith only [mul_le_mul_of_nonneg_right hpi (show 0 ≤ T * (N:ℝ)^2 * Real.log T by positivity)]

end ZDen
