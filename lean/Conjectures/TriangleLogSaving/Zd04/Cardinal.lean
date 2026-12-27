import Conjectures.TriangleLogSaving.Zd04.Collision.Result
import Conjectures.TriangleLogSaving.Zd04.Positive.Result
import Conjectures.TriangleLogSaving.Zd04.Samples.Triangular
import Conjectures.TriangleLogSaving.Zd04.Regular.Result
import Conjectures.TriangleLogSaving.Zd04.RapidTransform.Result
import Conjectures.TriangleLogSaving.Zd04.Reflection.Result
import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Result

open ZetaWindow
namespace HalfLog

theorem centered_kernel (k : ℕ) : ker (packet (centered k)) := by
  have hf := flat_centered k
  have hs := centered_sym k hf (arcInt_centered k)
  obtain ⟨hr, hb⟩ := packet_regular hf hs
  have hc := (hr.1 0).continuous
  exact ⟨hs, hr, rapid_vanish hc hb (packet_mellin hf (rapid_diff hc hb))⟩

theorem triangular (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ℝ → ℝ, ker f ∧ f (node k) ≠ 0 ∧ ∀ n : ℕ, k < n → f (node n) = 0 := by
  refine ⟨packet (centered k), centered_kernel k, ?_, fun n hn => ?_⟩
  · rw [packet_node hk le_rfl]
    simp only [ite_true]
    positivity
  · rw [packet_node hk hn.le, ite_eq_right hn.ne]

theorem single_node (k : ℕ) (hk : 1 ≤ k) :
    ∃ f : ℝ → ℝ, ker f ∧ f (node k) = 1 ∧
      ∀ n : ℕ, 1 ≤ n → n ≠ k → f (node n) = 0 :=
  cardinal_kernel triangular k hk

end HalfLog
