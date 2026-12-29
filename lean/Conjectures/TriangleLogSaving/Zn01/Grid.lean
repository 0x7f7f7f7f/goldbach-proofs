import Conjectures.TriangleLogSaving.Zn01.Budget
import Conjectures.TriangleLogSaving.Zn01.Tail
import Conjectures.TriangleLogSaving.Zn01.Positive
import Conjectures.TriangleLogSaving.Zn01.Rem
import Conjectures.TriangleLogSaving.Zn01.Zeros
import Conjectures.TriangleLogSaving.Zn01.Interp

/- The cosine transform and moment conventions are from ZK03 by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real Topology
namespace LogGrid

private theorem grid {L : ℕ} (hL : 100 ≤ L) (hlog : 1 ≤ Real.log L)
    {f : ℝ → ℝ} (hf : prob f) (t D : ℝ) (hD : 0 ≤ D)
    (hh : ∀ i : ℕ, L-4 ≤ i → |cf f (i*t)| ≤ D) :
    cf f t ≤ Real.cos (angle L) + 1/(L:ℝ)^3 + 10^5 * Real.log L * D := by
  let N := limitN L
  have hN : 0 < N := (sizeN hL hlog).1
  let g (j : ℕ) (x : ℝ) := polySum L (N+j) (t*x) * f x
  let B := Real.cos (angle L) - cf f t + 10^5 * Real.log L * D
  have hg (j : ℕ) (hj : j ∈ range N) :
      Integrable (g j) ∧ (∫ x, g j x) ≤ B := by
    have h := mem_range.mp hj
    exact combined hL hlog (by omega : 0 < N+j) (by change N+j ≤ 2*N; omega) hf t D hD hh
  let c := -(1/(L:ℝ)^3) * (N:ℝ)
  have hmono : ∀ x : ℝ, c * f x ≤ ∑ j ∈ range N, g j x := by
    intro x
    unfold g
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (tailgrid L hL (positive L hL) (t*x)) (hf.1 x)
  have hu := integral_mono (hf.2.1.const_mul c)
    (integrable_finsetSum (range N) fun j hj => (hg j hj).1) hmono
  rw [integral_const_mul,hf.2.2,mul_one,integral_finsetSum _ fun j hj => (hg j hj).1] at hu
  have hu' := hu.trans (sum_le_sum fun j hj => (hg j hj).2)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (N:ℝ)] at hu'
  have hq : -(1/(L:ℝ)^3) ≤ B := le_of_mul_le_mul_right hu' (by positivity : (0:ℝ) < N)
  unfold B at hq
  linarith

theorem close {L : ℕ} (hL : 100 ≤ L) (hlog : 1 ≤ Real.log L)
    {T : ℝ} (hT : 100 ≤ T) (hl : 10^52 ≤ Real.log T) (hb : (L:ℝ) * Real.log T ≤ T)
    {f : ℝ → ℝ} (hf : Tail T f) :
    1 - 4 * Y T f / ((L:ℝ)-4)^2 ≤ Real.cos (π/L) + 1/(L:ℝ)^3 := by
  have h₀ : (100:ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : 0 < (L:ℝ)-4 := by linarith
  let t := T/((L:ℝ)-4)
  have ht : Real.log T ≤ t := (le_div_iff₀ h₁).mpr (by linarith)
  have ht' : 0 < t := by linarith
  have hlt : (L:ℝ) ≤ T := by nlinarith
  have hlg := Real.log_le_log (show (0:ℝ) < L by linarith) hlt
  have hR := reserve_pos hf.2.1
  have hw : 10^5 * Real.log L * ((10:ℝ)^45 * reserve f) ≤ 4*t^2*reserve f := by
    have h : 10^5 * Real.log L * (10:ℝ)^45 ≤ 4*t^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 10^52 ≤ t by linarith) ht'.le,
        hlg.trans ht, ht']
    linarith only [mul_le_mul_of_nonneg_right h hR]
  have hh : ∀ i : ℕ, L-4 ≤ i → |cf f (i*t)| ≤ (10:ℝ)^45 * reserve f := by
    intro i hi
    have hii : (L:ℝ)-4 ≤ i := by
      have h : (L:ℝ) ≤ (i:ℝ)+4 := by exact_mod_cast (show L ≤ i+4 by omega)
      linarith
    have hit : T ≤ i*t := by
      unfold t
      rw [← mul_div_assoc,le_div_iff₀ h₁,mul_comm T]
      exact mul_le_mul_of_nonneg_right hii (by linarith)
    obtain ⟨s,w,hs,hv⟩ := zeros T (i*t) hT (by linarith) hit
    exact high_pair hf _ s w hs hv rem
  have hg := grid hL hlog hf.2.1 t _ (by positivity) hh
  have he : 4 * Y T f / ((L:ℝ)-4)^2 = 4*t^2*(cost f-1) := by
    unfold Y t
    rw [div_pow]
    ring
  rw [he]
  unfold angle at hg
  linarith only [hg, hw, low hf t]

end LogGrid
