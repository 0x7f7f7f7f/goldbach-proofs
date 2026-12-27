import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Zb01.Convex.Hull
import Conjectures.TriangleLogSaving.Zb01.Convex.Smoothing

namespace ZeroWindow

theorem smooth_window {S : Finset ℝ} {A T R : ℝ} (hd : Data S A T) (hr : 0 < R)
    (h : ∀ c : Index S → ℝ, ∃ x : ℝ, |x| ≤ R ∧ test c x ≤ 0) :
    works T (2 * (R + 1)) := by
  obtain ⟨ι, hι, a, t, ha, hs, ht, hz⟩ := Atoms.weights h
  refine ⟨Atoms.window a t, Atoms.window_win (R := ⟨R, hr.le⟩) ha hs ht, ?_⟩
  intro y hy hyT
  have hyS := (hd.spec y).mpr ⟨hy, hyT⟩
  refine ⟨hd.mult y hyS, fun j hj ↦ ?_⟩
  have hc : Continuous (Atoms.mode y j) := by
    unfold Atoms.mode phase
    fun_prop
  exact Atoms.integral_of_sample_zero hc (Atoms.sample_zero (hz y hyS) hj)

end ZeroWindow
