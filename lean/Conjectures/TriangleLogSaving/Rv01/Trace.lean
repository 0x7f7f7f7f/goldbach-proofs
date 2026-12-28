import Conjectures.TriangleLogSaving.Rv01.TraceKernel
import Conjectures.TriangleLogSaving.Rv01.Scale

noncomputable section
namespace TriangleRv01

open Traces

private theorem trace_cost {H L A : ℝ} (hh : 100 ≤ H) (hl : 0 ≤ L) (hc : L ≤ 100 * H^2)
    (ha : 0 < A) (hx : A * 100^2 ≤ H) :
    let B := A*L^2
    (H^600)⁻¹ * B^2 * 10000 + (H^600)⁻¹ * B * 100 ≤ (H^500)⁻¹ := by
  let B := A*L^2
  have h₁ : 1 ≤ H := by linarith
  have hp : 0 < H := by linarith
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hb' : B ≤ H^5 := by
    calc
      _ ≤ A * (100 * H^2)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hc 2) ha.le
      _ = A * 100^2 * H^4 := by ring
      _ ≤ H * H^4 := mul_le_mul_of_nonneg_right hx (by positivity)
      _ = _ := by ring
  have hu : B^2 ≤ H^10 :=
    (pow_le_pow_left₀ hb hb' 2).trans_eq (by rw [← pow_mul])
  have hv : B ≤ H^10 := hb'.trans (pow_le_pow_right₀ h₁ (by decide))
  have hw : (10100:ℝ) ≤ H^3 :=
    (by norm_num : (10100:ℝ) ≤ 100^3).trans (pow_le_pow_left₀ (by norm_num) hh 3)
  have he : B^2 * 10000 + B * 100 ≤ H^100 := by
    calc
      _ ≤ H^10 * 10100 := by linarith only [hu,hv]
      _ ≤ H^10 * H^3 := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ h₁ (by decide)
  change (H^600)⁻¹ * B^2 * 10000 + (H^600)⁻¹ * B * 100 ≤ _
  rw [mul_assoc,mul_assoc (H^600)⁻¹ B,← mul_add]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (H^600)⁻¹)).trans_eq ?_
  rw [show H^600 = H^100 * H^500 by rw [← pow_add],
    mul_inv_rev,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]

/-- A power saving for all one- and two-point log moments gives a power
saving for the interpolation error of each interior zero statistic. -/
theorem traceControl : TraceGoal := by
  obtain ⟨A,ha,hfam⟩ := exists_family
  apply (EventuallyFor.log (A * 100^2)).imp
  intro c hc hx hr r hv hm j hj u
  obtain ⟨k,d,h⟩ := hfam c hc hr j hj
  let m := fun a z w b => c.momentGap u z w b a
  have hy (a : ℝ) (ha' : a ∈ Set.Icc (0:ℝ) (3/5)) :
      View (c.sheetAt j) k d (c.respGap j u a) (m a) :=
    (h.formula c.p (Or.inl rfl) u a ha').sub (h.formula (c.p-1) (Or.inr rfl) u a ha')
  have ht := View.residual (x := c.respGap j u) (m := m) r c.actual
    (hy c.actual ⟨hc.actual_pos.le,hc.actual_le⟩) (fun i hi => hy _ (hv.1 i hi))
  have hH : 100 ≤ c.H := hc.time.log
  have hH' : 0 < c.H := by linarith
  have hL : 0 ≤ c.L := by linarith [hc.time.freq,hc.time.log]
  refine (ht.bound h.compact h.volume_le h.first h.diag (by positivity)
    (E := (c.H^600)⁻¹) (by positivity) (hm j hj u)).trans ?_
  exact trace_cost hH hL hc.cap ha hx

end TriangleRv01
