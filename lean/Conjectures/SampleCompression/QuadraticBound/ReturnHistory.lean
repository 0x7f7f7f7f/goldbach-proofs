import Conjectures.SampleCompression.QuadraticBound.Readback
import Conjectures.SampleCompression.QuadraticBound.Finish

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.Return

open Finset Real SampleCompression.MenuSeed SampleCompression.Compactness
open SampleCompression.Reduction SampleCompression.Potential
open SampleCompression.Prefix SampleCompression.RootEdges
open SampleCompression.Teaching SampleCompression.Teaching.Prediction
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {d n m N : ℕ} {Z : Type} [DecidableEq Z]
    {R C t : ℝ}

def signed (p : Law (Rows q)) (test : ↥S × Bool) :=
  let diff := expectation p test.1 - expectation (source q) test.1
  if test.2 then diff else -diff

structure Histories (S : Sample X) (q : Law ↥H) (z : Rows q → Z)
    (Y : Rows q → Mask N) (d n m : ℕ) (C R t : ℝ) where
  I : Type
  A : Type
  B : Type
  [fi : Fintype I]
  [fa : Fintype A]
  [fb : Fintype B]
  Q : I → Law (Rows q)
  run : Finish.Experiment I A B (↥S × Bool) d C (logD d) t R m N n (survivors N m n)
    (TraceEntropy.cond (source q) z Y) (fun i => signed (Q i))
  observation : ∀ i, 0 < run.p i → run.valid i →
    ∃ (E : Finset ↥S) (L : Mask N),
      push (Q i).prob z = push (source q).prob z ∧
      E.card ≤ ∑ j, (run.path i).added j ∧
      width L ≤ run.survive i ∧
      run.final i ≤ TraceEntropy.cond (Q i) z
        (fun h => (old q E h, RootEdges.read Y L h)) + N / (d:ℝ)^6

theorem goal_fit (scale : Finish.Scale C d (logD d) t R m N) (H₀ : ℝ) :
    H₀ - loss C d R + N / (d:ℝ)^6 ≤ Finish.goal C d R H₀ := by
  have hc := scale.c1
  have hd := scale.dp
  have x := mul_le_mul_of_nonneg_right hc hd.le
  have y := mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by decide : 2 ≠ 0)) hd.le
  have z := mul_le_mul_of_nonneg_left scale.log_low (mul_nonneg (sq_nonneg C) hd.le)
  unfold loss Finish.goal
  linarith only [x, y, z, scale.outside, hd]

theorem Histories.outcome {z : Rows q → Z} {Y : Rows q → Mask N}
    (h : Histories S q z Y d n m C R t)
    (scale : Finish.Scale C d (logD d) t R m N) :
    Outcome S q z Y d n m C R := by
  letI := h.fi
  letI := h.fa
  letI := h.fb
  obtain ⟨i, hp, ok, goal, drift⟩ := h.run.select scale
  obtain ⟨E, L, ret, pay, count, ent⟩ := h.observation i hp ok
  refine ⟨h.Q i, E, L, ret, ?_, (Nat.cast_le.mpr pay).trans (scale.permanent (h.run.path i)),
    count.trans (Nat.cast_le.mp ok.2), ?_⟩
  · intro x
    have pos := drift (x,true)
    have neg := drift (x,false)
    simp only [signed, if_true, Bool.false_eq_true, if_false] at pos neg
    exact abs_le.mpr ⟨neg_le.mp neg, pos⟩
  · exact le_of_add_le_add_right ((goal_fit scale _).trans (goal.le.trans ent))

end SampleCompression.Return
end
