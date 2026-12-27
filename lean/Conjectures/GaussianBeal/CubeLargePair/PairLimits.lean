import Conjectures.GaussianBeal.CubeLargePair.PairMeasure

noncomputable section

namespace GaussDSharp
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

variable {r s x y U V : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma Estimate.swap (h : Estimate r s x y U V) : Estimate s r x y V U := by
  unfold Estimate at *
  rw [add_comm (r * log U), add_comm (Real.sqrt V)]
  exact h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def Charge (x y : ℝ) : ℝ :=
  (x + 1/2) * log 2 + (y + 1/4) * log 3 - 0.3028927

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma Estimate.uniform (h : Estimate r s x y U V) (hu : 0 < U) (huv : U ≤ V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + log 2 / 6 := by
  have hv := hu.trans_le huv
  have a := Real.sqrt_le_sqrt huv
  have b : Real.sqrt U + Real.sqrt V ≤ 2 * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by norm_num) (by positivity),log_sqrt hv.le] at d
  unfold Estimate at h
  unfold Charge
  linarith only [d,h]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma Estimate.far (h : Estimate r s x y U V) (hu : 0 < U) (hv : 0 < V)
    (k : ℕ) (hl : log U + 2 * k * log 2 ≤ log V) :
    r * log U + (s - 1/12) * log V ≤ Charge x y + (1 / 2^k) / 6 := by
  have t : Real.sqrt U ≤ (1 / 2^k) * Real.sqrt V := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_div (by norm_num) (by positivity),log_one,log_pow,log_sqrt hu.le,log_sqrt hv.le]
    linarith
  have b : Real.sqrt U + Real.sqrt V ≤ (1 + 1 / 2^k) * Real.sqrt V := by linarith
  have d := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_sqrt hv.le] at d
  have e := Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/2^k by positivity)
  unfold Estimate at h
  unfold Charge
  linarith only [h,e,d]

end GaussDSharp
