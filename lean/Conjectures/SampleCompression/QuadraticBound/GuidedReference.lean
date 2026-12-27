import Conjectures.SampleCompression.QuadraticBound.WindowReference
import Conjectures.SampleCompression.QuadraticBound.GuidedExit

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.GuidedBuild.Recording

open Potential SegmentBudget SharedSegment GlobalStep QueryBatch QueryControl
  QueryWalk GlobalQueries LeafMove LeafAncestry UniformDriving PhysicalMachine
open FinalCost (rates)
open WindowReference (refMass)
open PublicTree (elapsed elapsed_le)
open RateMachine (Rates)
open WindowClock (Clock)

variable {n m lag left : ℕ} {Z Y : Type} [Fintype Z] {H : Z → Type} [∀ c, Fintype (H c)]
  [DecidableEq Z] [DecidableEq (Space n H)]
  {w : Law Z} {g : Z → Base n} {s : States n H} {a b θ D : ℝ}
  {K : Kernels n H} {P : Fronts n H}
  {u : Frontier (Space n H) Y} {read : Y → Space n H → Bool} {rank : Y → ℕ}

section Live

variable {T : QueryWalk.Tree g (factor D) m s}
  (e : Recording D g w K rank read a b θ lag P u left T)

theorem guard_before (p : Word n m) (r : Ready w g s K P read a b θ u)
    (z : Space n H) (j : ℕ) (live : j < elapsed T p)
    (act : (e.seen p j).2.act ((e.seen p j).2.f z) = true) :
    ¬crosses (atoms (level T p j z.1) z.2)
      (ref (g z.1) (K z.1) (FinalCost.rates (level T p j z.1).μ) z.2) := by
  induction e generalizing j with
  | stop => exact (Nat.not_lt_zero _ live).elim
  | node v F batch go commonRate commonStep rule _ _ up down =>
    have rv := r.settled batch
    cases j with
    | zero =>
      rw [level_zero,SurvivorSet.read_rate (F z.1).mask,commonRate]
      exact rv.ratios z.1 z.2 act
    | succ j =>
      simp only [elapsed] at live
      rw [seen] at act
      simp only [level]
      split
      · rename_i he
        rw [ite_eq_left he] at act live
        exact up _ _ (Ready.move F _ true rv) _ (Nat.lt_of_succ_lt_succ live) act
      · rename_i he
        rw [ite_eq_right he] at act live
        exact down _ _ (Ready.move F _ false rv) _ (Nat.lt_of_succ_lt_succ live) act

end Live

variable {d : ℕ} {σ : ℝ} {T : QueryWalk.Tree g (factor d) m s} [NeZero m]

theorem reference (e : Recording d g w K rank read a b θ lag P u left T)
    (clk : Clock m) (r : Ready w g s K P read a b θ u)
    (hd : 2 ≤ d) (hn : 0 < n) (x : Rates d n σ)
    (base : ∀ c, (g c).a = x.val) (init : ∀ c, FinalCost.rates (s c).μ = x.val)
    (hr : ∀ c y, ref (g c) (K c) (g c).a y = atoms (s c) y)
    (p : Word n m) (i : clk.I) (z : Space n H) (active : i ≤ clk.time (e.exitTick p z)) :
    (mix w (level T p (clk.left i))).prob z ≤
      2 * refMass clk g w K x (RateMachine.trace hd hn x clk.cuts p) i z ∧
    refMass clk g w K x (RateMachine.trace hd hn x clk.cuts p) i z ≤
      2 * (mix w (level T p (clk.left i))).prob z := by
  have ht := e.exit_le p z
  have he := clk.left_lt _ (ht.trans (elapsed_le T p)) i active
  have hl : clk.left i ≤ elapsed T p := by
    rcases he with h|h
    · exact h.le.trans ht
    · exact h.trans_le (Nat.zero_le _)
  apply WindowReference.compare clk T e.rates hd hn x base init hr p i z hl
  intro nz
  have hj := he.resolve_right nz
  exact e.guard_before p r z _ (hj.trans_le ht) (e.active p z hj)

end SampleCompression.GuidedBuild.Recording
end
