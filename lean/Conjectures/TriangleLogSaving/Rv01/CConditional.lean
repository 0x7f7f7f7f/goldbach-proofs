import Conjectures.TriangleLogSaving.Rv01.CBadMoment
import Conjectures.TriangleLogSaving.Rv01.PhaseFreeze

noncomputable section
namespace TriangleRv01.Low.Setup
open Osc MeasureTheory
open PrimeRows (X μ)
variable {c : Case} (e : Setup c) {B : ℝ} {j : ℕ}

def conditional (j : ℕ) (x : Point c) :=
  ∫ y, e.observed j (e.freeze x y) ∂law c.K

lemma conditional_mom (s : Support.Screen c j B) (hr : c.Regular) (hj : j < c.K) :
    Mom (cube (Small c)) 2 (e.conditional j) (c.H^21) :=
  ((e.observed_mom s hr hj).pull e.freeze_preserving).over

lemma conditional_mean (s : Support.Screen c j B) (hr : c.Regular) (hj : j < c.K) :
    (∫ x, e.conditional j x ∂cube (Small c)) = c.resp j e.q e.twist e.α := by
  let ν := (cube (Small c)).prod (law c.K)
  have h := e.freeze_preserving
  have hi := e.observed_mom s hr hj
  have hm : AEStronglyMeasurable (e.observed j) (Measure.map (Function.uncurry e.freeze) ν) := by
    rw [show Measure.map (Function.uncurry e.freeze) ν = μ c.K from h.map_eq]
    exact hi.meas
  have he := integral_map h.measurable.aemeasurable hm
  rw [show Measure.map (Function.uncurry e.freeze) ν = μ c.K from h.map_eq] at he
  exact (integral_prod _ (hi.pull h).int).symm.trans he.symm

variable {e} {d : Room c} {x : Point c}
lemma Fit.conditional (h : e.Fit d x) (hs : Stock d) (sv : c.SieveLaw)
    (hj : c.inside j) (hc : e.center = Low.center c j) :
    e.conditional j x = ∫ y, (h.spec hs sv).bill (width c) (Low.rate c) y ∂law c.K :=
  integral_congr_ae (Filter.Eventually.of_forall (h.window hs sv hj hc))

lemma Fit.compare {u : Setup c} (h : e.Fit d x) (hu : u.Fit d x)
    (hs : Stock d) (sv : c.SieveLaw)
    (hj : c.inside j) (he : e.center = Low.center c j) (hc : u.center = Low.center c j) :
    |e.conditional j x - u.conditional j x| ≤ c.b.w 2399600 := by
  rw [h.conditional hs sv hj he,hu.conditional hs sv hj hc]
  have hk : j < c.K := (Nat.lt_succ_self _).trans hj.2
  exact (h.hall hs sv hk he).bill_diff (hu.hall hs sv hk hc)

end TriangleRv01.Low.Setup
