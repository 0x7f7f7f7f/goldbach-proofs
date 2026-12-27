import Conjectures.TriangleLogSaving.Zb01.ZeroData
import Conjectures.TriangleLogSaving.Zb01.Parameters
import Conjectures.TriangleLogSaving.Zb01.Grid.Result
import Conjectures.TriangleLogSaving.Zb01.Signals.Result
import Conjectures.TriangleLogSaving.Zb01.Shift.Result
import Conjectures.TriangleLogSaving.Zb01.Tail.Result
import Conjectures.TriangleLogSaving.Zb01.Convex.Result
import Conjectures.TriangleLogSaving.Zb01.Jensen.Result

/- The same threshold suffices for the separating tests and the zero count. -/
open scoped Real
namespace ZeroWindow

theorem established (hRH : RiemannHypothesis) :
    ∃ C T₀ : ℝ, 0 < C ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      works T (Real.log T + C) ∧ ¬ works T (Real.log T - C) := by
  obtain ⟨A, ha, htables⟩ := tables hRH
  obtain ⟨B, _, hB⟩ := exclude_positive
  obtain ⟨T₀, ht0, hw⟩ := large_threshold ha B
  refine ⟨8, T₀, by norm_num, ht0, fun T hT => ?_⟩
  obtain ⟨hBT, hl⟩ := hw T hT
  obtain ⟨S, hd⟩ := htables T
  refine ⟨?_, narrow_impossible hd hl⟩
  obtain ⟨n, p, b, q, hc⟩ := choose_grid hd hl
  obtain ⟨P, hcov, hmatch⟩ := matched_grid hd hl.tpos hc.npos hc.capacity
  rw [show Real.log T + 8 = 2*((Real.log T + 6)/2 + 1) by ring]
  apply smooth_window hd (by linarith [hl.log_ge])
  intro c
  have ht := hl.tpos
  have hlog : 0 < Real.log T := by linarith [hl.log_ge]
  have hα : 0 < T/(π*Real.log T) := by positivity
  have hπ := div_pos Real.pi_pos ht
  obtain ⟨hu, hs, hi, hz, hui, huz⟩ := signal_data (b := b) hd hπ hα hcov c
  have hh := shift_bound hmatch (by positivity) hπ hα hc.qeq hc.width hc.bound_p
    hc.small hc.cost hu hi hz
  exact hB T b (test c) hBT ht hl.log_ge hc.bpos hc.inner hu hs hui huz hi hh

end ZeroWindow
