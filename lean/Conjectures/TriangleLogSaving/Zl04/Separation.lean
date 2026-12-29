import Conjectures.TriangleLogSaving.Zl04.Travel
import Conjectures.TriangleLogSaving.Zl04.Integrate
import Conjectures.TriangleLogSaving.Zl04.Obtain
import Conjectures.TriangleLogSaving.Zl04.Approx
import Conjectures.TriangleLogSaving.Zl04.Complete
import Conjectures.TriangleLogSaving.Zl04.Normalize

noncomputable section
open MeasureTheory Filter ZetaWindow
open scoped Real Topology
namespace PhiCone


private lemma paired_law (μ : Measure ℝ) (b : ℝ) : Law μ b := by
  intro t ha h hh j
  obtain ⟨B,hB,hb⟩ := aligned_bounds ha
  obtain ⟨C,hC,hw⟩ := weighted_all b
  obtain ⟨hi,hs⟩ := integrate μ (fun _ => 1) t B Rate rate_ge
    (fun k => by simpa only [one_mul] using (ha k).1)
    (fun k => by simpa only [one_mul] using hb k) hB j h hh
  simp only [one_mul] at hi hs
  have ht := (integrate volume (w b) t (C * Real.exp (|t|/2)) Rate rate_ge
    (fun k => (hw t k).1) (fun k => ((hw t k).2.trans (by
      have hr : 24 ≤ Rate := by linarith [rate_ge]
      gcongr))) (by positivity) j h hh).2
  refine ⟨hi, hs.unique (ht.congr_fun fun k => ?_)⟩
  rw [(ha (k+j)).2]

theorem separation (b : ℝ)
    (hb : ∀ (m : ℕ) (c : Fin (m+1) → ℝ), (∀ x, 0 ≤ synthesis c x) →
      0 ≤ ∫ x, w b x * synthesis c x) :
    ∀ f : ℝ → ℝ, full f → b ≤ cost f := by
  obtain ⟨μ,hμ,hm,ht⟩ := obtainMeasure b hb
  have hz : Align μ b 0 := by
    intro k
    simp only [jet, w, add_zero]
    exact ht k
  intro f hf
  apply complete b μ _ f hf (good_approx f hf)
  intro t
  have h := travel (fun g => (hm g).2) (paired_law μ b) hz (-t) 0
  simpa only [jet_zero, w, sub_eq_add_neg] using h

theorem dense :
    let S := {v : ℝ | ∃ f, full f ∧ cost f = v}
    ∃ A : ℝ, S.Nonempty ∧ IsGLB S A ∧
      ∀ ε : ℝ, 0 < ε → ∃ (d : ℕ) (a : Fin (d+1) → ℝ),
        full (synthesis a) ∧ cost (synthesis a) ≤ A+ε := by
  intro S
  have hn : S.Nonempty := by
    obtain ⟨f,hf⟩ := exists_full
    exact ⟨cost f,f,hf,rfl⟩
  have hbb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact integral_nonneg fun x => mul_nonneg (Real.cosh_pos _).le (hf.2.2.1.1 x)
  have hi := isGLB_csInf hn hbb
  refine ⟨sInf S,hn,hi,?_⟩
  intro ε hε
  by_contra h
  have hp : ∀ (m : ℕ) (c : Fin (m+1) → ℝ), (∀ x, 0 ≤ synthesis c x) →
      0 ≤ ∫ x, w (sInf S + ε) x * synthesis c x := by
    intro m c hp
    by_contra! hn'
    obtain ⟨a,ha,hc⟩ := normalize m c (sInf S+ε) hp hn'
    exact h ⟨m,a,ha,hc.le⟩
  have hu : sInf S + ε ≤ sInf S := by
    apply hi.2
    rintro _ ⟨f,hf,rfl⟩
    exact separation _ hp f hf
  linarith

end PhiCone
