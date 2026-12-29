import Mathlib
import Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Rigidity

/-!
# Common zero sets of planar Landau states

Behrndt, Holzmann, Lotoreichik and Raikov ask about finiteness of
the compressed kernel in Remark 3.5 of arXiv:2109.07233v2.
Their entire function representation motivates this stronger statement.
Only one member of the family needs a finite Gaussian norm.
The norm uses planar Lebesgue measure.

These modules prove the geometric theorem directly. The bound for
an atomless support follows by applying it to independent kernel
vectors. This concerns the compression. For the perturbed operator
the same paper allows a finite-dimensional excess.
-/

theorem Conjectures.PaperProblems.LandauCommonZeroRigidity :
  (by
  classical
  exact ∀ (q n : ℕ) (α : ℝ) (F : Fin n → ℂ → ℂ),
    0 < n → 0 < α → LinearIndependent ℂ F →
    (∀ i, Differentiable ℂ (F i)) →
    (∃ i, MeasureTheory.Integrable (fun z : ℂ => ‖F i z‖^2 * Real.exp (-α*‖z‖^2))) →
    let Z : Set ℂ := {z | ∀ i,
      (∑ j ∈ Finset.range (q+1), (-(α : ℂ) * starRingEnd ℂ z)^(q-j) *
        (q.choose j : ℂ) * iteratedDeriv j (F i) z) = 0}
    (∃ p : ℂ, AccPt p (Filter.principal Z)) →
    ∃ c : ℂ, ∃ R : Finset ℝ, R.Nonempty ∧ (∀ t ∈ R, 0 < t) ∧ n + R.card ≤ q+1 ∧
      (∃ T : Set ℂ, T.Finite ∧ Disjoint T (⋃ t ∈ R, Metric.sphere c t) ∧
        Z = (⋃ t ∈ R, Metric.sphere c t) ∪ T) ∧
      ∀ i, ∃ P : Polynomial ℂ, P ≠ 0 ∧ ∀ z : ℂ,
        F i (c+z) = Complex.exp (α * starRingEnd ℂ c * z) * P.eval z) := by
  intro q n α F hn ha hl hf hi Z hp
  obtain ⟨p, hp⟩ := hp
  have hZ : Z = LandauCircle.common q α F := by
    simp only [Z, LandauCircle.common, LDPoly.magnetic_sum]
  rw [hZ] at hp ⊢
  exact LandauCircle.rigidity hn ha hl hf hi hp
