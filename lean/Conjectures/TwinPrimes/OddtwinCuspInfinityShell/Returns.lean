import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Motion

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable (A : Profile K R)

def outward : ℕ → Vec R
  | 0 => 0
  | s+1 => A (s+1,none)

def drive (m : ℕ) := source A m +
    ∑ i ∈ range (m/2), back π (m-1-i) (outward A (m-2*(i+1)))

lemma Good.outward {A : Profile K R} (h : Good A) (m : ℕ) : Regular (Shell.outward A m) := by
  cases m
  · exact reg_zero
  · exact h _

lemma reflect_returns (m : ℕ) :
    (∑ j ∈ Ico (m/2) (m-1), back π (j+1) (run π A (m-2-j) (j,none))) =
      ∑ i ∈ range (m/2), back π (m-1-i) (outward A (m-2*(i+1))) := by
  let l := m-1-m/2
  rw [sum_Ico_eq_sum_range, ← sum_range_reflect _ l]
  refine Eq.trans ?_ (sum_subset (s₁ := range l) (range_mono (show l ≤ m/2 by dsimp [l]; omega)) ?_)
  · refine sum_congr rfl fun i hi => ?_
    have hf : i < m-1-m/2 := mem_range.mp hi
    have hs : m/2+(l-1-i) = m-2-i := by dsimp [l]; omega
    rw [hs, back_out π A _ _ _ (by omega), if_neg (by omega)]
    rw [show m-2-i+1 = m-1-i by omega,
      show m-2-i-(m-2-(m-2-i)) = m-2*(i+1) by omega]
    have hh : 0 < m-2*(i+1) := by omega
    cases he : m-2*(i+1) with
    | zero => omega
    | succ _ => rfl
  · intro i hi hn
    simp only [mem_range, l] at hi hn
    rw [show m-2*(i+1) = 0 by omega, outward]
    simp [back]

lemma core_raw (m : ℕ) :
    core π A m = source A m +
      ∑ j ∈ range (m-1), back π (j+1) (run π A (m-2-j) (j,none)) := by
  cases m with
  | zero => simp [core, source]
  | succ n =>
    rw [core, run_succ, advance_base, unfold_incoming, source]
    simp only [Nat.zero_add, Nat.add_sub_cancel, show n+1-2=n-1 by omega]

theorem core_renew : Renewal π (core π A) (drive π A) := by
  intro m
  rw [core_raw π A m, ← sum_range_add_sum_Ico _ (show m/2 ≤ m-1 by omega),
    reflect_returns, drive, add_assoc, add_comm _ (∑ j ∈ range (m/2),
    back π (j+1) (core π A (m-2*(j+1))))]
  refine congrArg (source A m + ·) ?_
  refine congrArg (· + ∑ i ∈ range (m/2), back π (m-1-i) (outward A (m-2*(i+1)))) ?_
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [back_out π A _ _ _ (by omega), if_pos (by omega),
      show m-2-j-j = m-2*(j+1) by omega]

def lead (m : ℕ) := mass (core π A m) - mass (source A m)
def feed (A : Profile K R) (m : ℕ) := mass (source A m) + mass (outward A m)

lemma lead_sum (m : ℕ) :
    lead π A m = ∑ j ∈ range (m/2), ((q K:ℂ)-1) *
      (lead π A (m-2*(j+1)) + feed A (m-2*(j+1))) := by
  unfold lead
  rw [core_renew π A m, drive, map_add, map_add, map_sum, map_sum, add_assoc, add_sub_cancel_left,
     ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mass_back, mass_back, feed]
  ring

lemma lead_step (t : ℕ) :
    lead π A (t+2) = (q K:ℂ) * lead π A t + ((q K:ℂ)-1) * feed A t := by
  have h := lead_sum π A (t+2)
  rw [show (t+2)/2=t/2+1 by omega, sum_range_succ'] at h
  have hh (j : ℕ) : t+2-2*(j+1+1)=t-2*(j+1) := by omega
  simp only [hh, Nat.zero_add, Nat.mul_one, Nat.add_sub_cancel] at h
  rw [← lead_sum] at h
  rw [h]
  ring

end Shell
