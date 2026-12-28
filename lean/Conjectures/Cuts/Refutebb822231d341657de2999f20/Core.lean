import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide

theorem contradiction_core {g h : ℝ → ℝ}
    (hsym : ∀ s : ℝ, 0 < s → G g (1/s) = Real.sqrt s * G h s)
    (ha : RealAnalytic (C g))
    (hGauss : ∀ s : ℝ, 0 < s →
       Integrable (fun u : ℝ => C g u * Real.exp (-Real.pi * s * u^2)) ∧
       G g (1/s) = Real.sqrt s * Phi (C g) s)
    (hc : ∀ D : ℝ → ℝ, Continuous D → (∀ u : ℝ, D (-u) = D u) →
       (∀ s : ℝ, 0 < s → Integrable (fun u : ℝ => D u * Real.exp (-Real.pi * s * u^2))) →
       (∀ s : ℝ, 0 < s → Phi D s = G h s) →
       ∀ u : ℝ, 1 < u → D u = 0) :
    ∀ t : ℝ, 0 < t → G g t = 0 := by
  have hev : ∀ u : ℝ, C g (-u) = C g u := by
    intro u
    simp [C, mul_neg, neg_mul, Real.cos_neg]
  have heq (s : ℝ) (hs : 0 < s) : Phi (C g) s = G h s :=
    mul_left_cancel₀ (Real.sqrt_pos.mpr hs).ne' ((hGauss s hs).2.symm.trans (hsym s hs))
  have hz := hc (C g) (continuous_iff_continuousAt.mpr fun u => (ha u).continuousAt) hev (fun s hs => (hGauss s hs).1) heq
  have ht : AnalyticOnNhd ℝ (C g) univ := fun u _ => ha u
  have h0 : C g = fun _ => 0 := by
    apply ht.eq_of_eventuallyEq analyticOnNhd_const (z₀ := (2:ℝ))
    filter_upwards [lt_mem_nhds (show (1:ℝ) < 2 by norm_num)] with u hu
    exact hz u hu
  intro t ht'
  have hg := (hGauss (1/t) (by positivity)).2
  rw [one_div_one_div, h0] at hg
  simpa [Phi] using hg
end OneSide
