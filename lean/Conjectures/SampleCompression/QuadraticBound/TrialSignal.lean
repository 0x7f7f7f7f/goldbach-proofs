import Conjectures.SampleCompression.QuadraticBound.TrialCore
import Conjectures.SampleCompression.QuadraticBound.PhysicalTransfer
import Conjectures.SampleCompression.QuadraticBound.RowSchedule

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree.Experiment

open Finset Real Finish Potential Prefix Compactness Reduction
open Return (Rows)
open SharedSegment GlobalStep GlobalWalk QueryWalk QueryScale UniformDriving
open scoped Classical

variable {X : Type} {H : Set (X → Bool)} [Fintype ↥H] {S : Sample X}
    {q : Law ↥H} {Z : Type} [Fintype Z] [DecidableEq Z] {N d n m j : ℕ}
    {z : Rows q → Z} {Y : Rows q → Mask N} {C t R : ℝ}
    {x : LiveState S q z d n m N C}
    {sc : Scale C d (logD d) t R m N}

private theorem small (h : Scale C d (logD d) t R m N) : N ≤ d^2 := by
  have le : (N:ℝ) ≤ (d:ℝ)^2 := by
    calc
      _ ≤ C*t^1003 := h.aux
      _ ≤ t*t^1003 := mul_le_mul_of_nonneg_right
        (by linarith only [h.cm,h.cp]) (pow_pos h.tp _).le
      _ = t^1004 := by rw [← pow_succ']
      _ ≤ t^(1000*2) := pow_le_pow_right₀ h.tpos (by decide)
      _ = (d:ℝ)^2 := by rw [h.root,pow_mul]
  exact_mod_cast le

variable (u : Experiment x Y sc j)

omit [Fintype Z] in
private theorem ordinary (shape : j = x.rem ∨ j = spanTicks d N t)
    (w : Word N j) (none : (WindowClock.actual sc j).mark (u.e.firstHit w) (u.bad w) = none)
    (ok : u.bad w = false) :
    u.clock w = x.rem ∨ 1 ≤ 2*t^880*((u.clock w:ℝ)*tick d N) := by
  letI : DecidableEq (Finset (Space N x.Group)) := fun a b => a.decidableEq b
  have no : ¬ u.e.firstHit w ≤ j := by
    intro h
    simp [WindowClock.Clock.mark,ok,h] at none
  have elapsed : u.clock w = j := by
    rcases u.e.final_cases w u.root le_rfl with hh|hh
    · exact (no (hh.2.1.trans (PublicTree.elapsed_le u.T w))).elim
    · exact hh.2.1
  rw [elapsed]
  apply shape.imp id
  intro he
  rw [he]
  exact sc.floor_lower (by decide)

set_option maxHeartbeats 260000 in
theorem signal (positive : 0 < j) (spent : j ≤ x.rem)
    (shape : j = x.rem ∨ j = spanTicks d N t) (span : j ≤ spanTicks d N t)
    (width : (m:ℝ) ≤ 2*(d:ℝ)^2)
    (suitable : ∀ w, Walk.suitable (u.st w)) :
    ∃ r : Report x t (UniformDriving.law (Nat.cast_pos.mp sc.np) j),
      r.Q = u.Q ∧ r.elapsed = u.clock ∧
      r.rate = (fun w => (RateMachine.read
        (by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td]))
        (Nat.cast_pos.mp sc.np) x.gridPoint w (u.clock w)).val) ∧
      (∀ w, r.success w → u.bad w = false) ∧
      (∑ w, if r.success w then 0 else (UniformDriving.law (Nat.cast_pos.mp sc.np) j).prob w) ≤
        (∑ w, if u.bad w then (UniformDriving.law (Nat.cast_pos.mp sc.np) j).prob w else 0) +
          1/(d:ℝ)^8 := by
  letI : NeZero j := ⟨positive.ne'⟩
  have hd : 2 ≤ d := by exact_mod_cast (show (2:ℝ) ≤ d by linarith only [sc.t6,sc.td])
  have hn : 0 < N := Nat.cast_pos.mp sc.np
  have hB : 0 < scaleB d (logD d) := by
    have h := sc.lp
    unfold scaleB
    positivity
  let clk := WindowClock.actual sc j
  let e : LayoutAt d N n m j t clk.cuts clk.I :=
    clk.layout hd hn (small sc) (WindowClock.actual_fit sc span) (spent.trans x.remaining)
      x.gridPoint u.clock u.e.firstHit u.bad (fun w => u.e.stopping w u.root)
  let A := TransferScale.budget sc (RowSchedule.card_bound sc e)
  let plan := u.e.schedule clk hB u.guided u.root hn
  have ok (w : Word N j) (h : u.bad w = false) : ¬u.flags w := by
    intro h'
    simp [bad,h'] at h
  obtain ⟨common,stops⟩ := u.e.stops clk A u.root hd hn x.gridPoint
    u.init.rates u.start (fun c => (u.init.ready c).reference) u.bad ok hB u.guided
  letI : DecidableEq (Finset (Space N x.Group)) := fun a b => a.decidableEq b
  have offer := RowSchedule.selected (z := z) (E := x.E) (P := x.Q)
    (run := u.e.fullRun clk) (st := u.st) sc width e plan common
    (PhysicalMachine.initial_positive hB u.guided u.root) stops clk.length span (fun _ => rfl)
  have flag (w : Word N j) : e.flag w = 0 ↔ u.bad w = false := by
    change (if u.bad w then (1 : Fin 16) else 0) = 0 ↔ _
    cases u.bad w <;> decide
  have marked (w : Word N j) (k : clk.I) (h : e.mark w = some k) : e.flag w = 0 :=
    (flag w).mpr (clk.marked _ _ k h).2.2
  obtain ⟨r,rq,rt,rr,clean,bound⟩ := Wire.report e x u.st sc spent suitable marked
    (fun w h h' => u.ordinary shape w h ((flag w).mp h')) offer
  refine ⟨r,rq,rt,rr,fun w hw => (flag w).mp (clean w hw),bound.trans_eq ?_⟩
  refine congrArg (· + 1/(d:ℝ)^8) (sum_congr rfl fun w _ => ?_)
  by_cases h : u.bad w = false
  · rw [ite_eq_left ((flag w).mpr h),ite_eq_right (by simp [h])]
  · rw [ite_eq_right (mt (flag w).mp h),ite_eq_left (Bool.eq_true_of_not_eq_false h)]

end SampleCompression.PublicTree.Experiment
end
