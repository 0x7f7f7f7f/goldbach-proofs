import Conjectures.TriangleLogSaving.Zl04.Defs
import Conjectures.TriangleLogSaving.Zl04.Gaussian
import Conjectures.TriangleLogSaving.Zl04.Ratio
import Conjectures.TriangleLogSaving.Zl04.Divide
import Conjectures.TriangleLogSaving.Zl04.Reconstruct
import Conjectures.TriangleLogSaving.Zl04.Unique

/- We use xiao-qiu-qiu's Za01 transform convention and the reconstruction
based on allezgavin's Ze01.Inverse. Both transforms use the same Gaussian. -/
noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone

theorem good_approx (f : ℝ → ℝ) (hf : full f) : approx f := by
  obtain ⟨⟨hsmooth, hb⟩, hs, _, hv⟩ := hf
  have hd : Differentiable ℝ f := (hsmooth 1).differentiable (by simp)
  obtain ⟨C, hC, h0⟩ := hb 0
  obtain ⟨D, hD, h1⟩ := hb 1
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  obtain ⟨hF, Q, hq, he, evenQ, realQ⟩ := divide f hd.continuous hs hv ⟨C, hC, h0⟩
  have bound := ratio (fun z => trans f (z+1/2)) Q hF hq he
  intro ε hε
  obtain ⟨δ, g, hδ, hg, hgf, hgt⟩ := gaussian f hd
    ⟨C+D, add_pos hC hD, fun x =>
      ⟨(h0 x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (Real.exp_pos _).le),
       (h1 x).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le)⟩⟩
    ε hε
  obtain ⟨B, r, hB, hr, br, hrt⟩ := reconstruct Q hq evenQ realQ bound δ hδ
  have bg (x : ℝ) : |g x| ≤ (ε + C) * Real.exp (-|x|) := by
    rw [add_mul]
    exact (by simpa using abs_add_le (g x - f x) (f x) :
      |g x| ≤ |g x - f x| + |f x|).trans (add_le_add (hgf x) (h0 x))
  have eq : ∀ x, g x = orb r x := by
    refine uniqueConv g r hg hr ⟨ε+C, add_pos hε hC, bg⟩ ⟨B, hB, br⟩ ?_
    intro t
    have ht : |(Complex.I * (t:ℂ)).re| < 1 := by simp
    rw [hgt, hrt, ← mul_assoc]
    exact congrArg (fun v : ℂ => v * Complex.exp (-δ * (t:ℂ)^2)) (he _ ht)
  refine ⟨r, hr, ⟨B, hB, br⟩, fun x => ?_⟩
  rw [← eq x]
  exact hgf x

end PhiCone
