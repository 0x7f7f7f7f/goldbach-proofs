import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
section
 



noncomputable section

namespace Ternary.PowerWindows

open Finset

 
def running (F : ℕ → ℝ) : ℕ → ℝ
  | 0 => F 0
  | j + 1 => max (running F j) (F (j + 1))

 
def gain (F : ℕ → ℝ) (j : ℕ) : ℝ := running F j - running F (j - 1)

 
def mass (μ : ℕ → ℝ) (x b : ℕ) : ℝ := ∑ i ∈ Ioc x b, μ i

theorem running_le_iff (F : ℕ → ℝ) (n : ℕ) (C : ℝ) :
    running F n ≤ C ↔ ∀ i ≤ n, F i ≤ C := by
  induction n with
  | zero => simp [running]
  | succ n ih =>
    rw [running, max_le_iff, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.eq_or_lt_of_le hi with he | hl
      · exact he.symm ▸ h'
      · exact h i (Nat.le_of_lt_succ hl)
    · intro h
      exact ⟨fun i hi => h i (Nat.le_succ_of_le hi), h _ le_rfl⟩

theorem le_running (F : ℕ → ℝ) (j : ℕ) : F j ≤ running F j :=
  (running_le_iff F j _).mp le_rfl j le_rfl

theorem running_mono (F : ℕ → ℝ) : Monotone (running F) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [running]
  exact le_max_left _ _

theorem gain_nonneg (F : ℕ → ℝ) (j : ℕ) : 0 ≤ gain F j :=
  sub_nonneg.mpr (running_mono F (Nat.sub_le j 1))

theorem running_eq_of_gain_pos {F : ℕ → ℝ} {j : ℕ} (h : 0 < gain F j) :
    running F j = F j := by
  cases j with
  | zero => rfl
  | succ j =>
    simp only [gain, Nat.add_sub_cancel, running, sub_pos, lt_max_iff, lt_self_iff_false,
      false_or] at h
    exact max_eq_right h.le

 
theorem gain_le_max {F : ℕ → ℝ} {j : ℕ} {v : ℝ} (hstep : F j ≤ F (j - 1) + v) :
    gain F j ≤ max v 0 := by
  rcases (gain_nonneg F j).eq_or_lt with h | h
  · rw [← h]
    exact le_max_right _ _
  · apply le_trans _ (le_max_left _ _)
    rw [gain, running_eq_of_gain_pos h]
    linarith [le_running F (j - 1)]

theorem gain_le {F : ℕ → ℝ} {j : ℕ} {v : ℝ} (hv : 0 ≤ v)
    (hstep : F j ≤ F (j - 1) + v) : gain F j ≤ v := by
  simpa only [max_eq_left hv] using gain_le_max hstep

theorem record_charge {F : ℕ → ℝ} {a j : ℕ} {C : ℝ}
    (h : 0 < gain F j) (hjump : F j ≤ F a + C) : running F j - running F a ≤ C := by
  rw [running_eq_of_gain_pos h]
  linarith [le_running F a]

theorem mass_nonneg {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (x b : ℕ) : 0 ≤ mass μ x b :=
  sum_nonneg fun i _ => hμ i

theorem mass_mono {μ : ℕ → ℝ} (hμ : ∀ i, 0 ≤ μ i) {x y b c : ℕ}
    (hl : y ≤ x) (hr : b ≤ c) : mass μ x b ≤ mass μ y c :=
  sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hl hr) fun i _ _ => hμ i

theorem mass_gain {F : ℕ → ℝ} {a j : ℕ} (h : a ≤ j) :
    mass (gain F) a j = running F j - running F a := by
  induction j, h using Nat.le_induction with
  | base => simp [mass]
  | succ j hj ih =>
    change (∑ i ∈ Ioc a j, gain F i) = _ at ih
    rw [mass, sum_Ioc_succ_top hj, ih, gain, Nat.add_sub_cancel]
    ring

theorem mass_gain_ge {F : ℕ → ℝ} (h0 : F 0 = 0) (n : ℕ) :
    F n ≤ mass (gain F) 0 n := by
  rw [mass_gain (Nat.zero_le _), running, h0, sub_zero]
  exact le_running F n

theorem mass_gain_le {F : ℕ → ℝ} {a j : ℕ} {C : ℝ} (haj : a ≤ j)
    (h : 0 < gain F j) (hjump : F j ≤ F a + C) : mass (gain F) a j ≤ C := by
  rw [mass_gain haj]
  exact record_charge h hjump

end Ternary.PowerWindows
end
end
