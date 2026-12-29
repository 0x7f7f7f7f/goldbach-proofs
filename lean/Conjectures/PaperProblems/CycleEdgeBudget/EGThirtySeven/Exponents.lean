import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Constants
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Thresholds

namespace CyclePartitionProof

/-!
Reverse degree indices. Rounding the geometric step upward at each
transition gives integral exponents throughout. The seven-index width
comparison below includes the full accumulation of rounding errors.
-/

namespace EGThirtySeven

def exponent : ℕ → ℕ
  | 0 => 74
  | i + 1 =>
    match i with
    | 0 => 85
    | 1 => 100
    | 2 => 121
    | 3 => 151
    | 4 => 197
    | 5 => 270
    | 6 => 390
    | _ => (6 * exponent i + 4) / 5

theorem exponent_step {i : ℕ} (hi : 7 ≤ i) :
    6 * exponent i ≤ 5 * exponent (i + 1) ∧
    5 * exponent (i + 1) ≤ 6 * exponent i + 4 := by
  have he : exponent (i + 1) = (6 * exponent i + 4) / 5 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 7]
    rfl
  omega

theorem exponent_lower {i : ℕ} (hi : 7 ≤ i) : 390 + 78 * (i - 7) ≤ exponent i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    have h := exponent_step hi
    omega

theorem exponent_inc (i : ℕ) : exponent i < exponent (i + 1) := by
  by_cases h : 7 ≤ i
  · have hl := exponent_lower h
    have he := exponent_step h
    omega
  · have hlt := lt_of_not_ge h
    interval_cases i <;> decide

theorem exponent_mono : StrictMono exponent := strictMono_nat_of_lt_succ exponent_inc

theorem exponent_upper (i : ℕ) : exponent (i + 1) < 2 * exponent i := by
  by_cases h : 7 ≤ i
  · have hl := exponent_lower h
    have he := exponent_step h
    omega
  · have hlt := lt_of_not_ge h
    interval_cases i <;> decide

private theorem tail_upper (j : ℕ) :
    exponent (j + 7) ≤ 400 * 2 ^ j ∧ j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := exponent_upper (j + 7)
    rw [show j.succ + 7 = j + 7 + 1 by omega, pow_succ]
    omega

/-- A linear comparison is preserved by both rounded recurrences. -/
private theorem distance (j : ℕ) (hn : j ≠ 0) :
    20 * exponent j + 85 * j + 1257 ≤ 7 * exponent (j + 7) := by
  by_cases h : 7 ≤ j
  · induction j, h using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      have h₁ := (exponent_step hj).2
      have h₂ := (exponent_step (by omega : 7 ≤ j + 7)).1
      rw [show j.succ + 7 = j + 7 + 1 by omega]
      omega
  · have hlt := lt_of_not_ge h
    interval_cases j <;> first | decide | omega

def sizeExp (i : ℕ) : ℕ := 9 + exponent (i + 1) + 2 * i

def slackExp (i : ℕ) := i + 1

def expandExp (i : ℕ) := exponent i - slackExp i

noncomputable def height (i : ℕ) : ℝ :=
  if i < 7 then lowHeight i else 2 ^ expandExp i

theorem height_tail (j : ℕ) : height (j + 7) = 2 ^ expandExp (j + 7) :=
  ite_eq_right (by omega)

theorem width_gap (j : ℕ) :
    3 * sizeExp (j + 7) + 4 * exponent j + 6 * j + 140 ≤ 5 * expandExp (j + 7) := by
  by_cases h : j = 0
  · subst j
    decide
  have h₁ := distance j h
  have h₂ := (exponent_step (by omega : 7 ≤ j + 7)).2
  unfold sizeExp expandExp slackExp
  omega

theorem tail_exponents (j : ℕ) :
    71 ≤ expandExp (j+7) ∧ 97 ≤ sizeExp (j+7) ∧ expandExp (j+7) ≤ sizeExp (j+7) ∧
    expandExp (j+7) + slackExp (j+7) = exponent (j+7) ∧
    sizeExp (j+7) - expandExp (j+7) + 3 ≤ 2 ^ slackExp (j+7) := by
  have hl := exponent_lower (by omega : 7 ≤ j+7)
  have he := exponent_step (by omega : 7 ≤ j+7)
  have hu := tail_upper j
  unfold sizeExp expandExp slackExp
  rw [pow_succ 2 (j+7), pow_add 2 j 7, show (2 : ℕ)^7 = 128 by decide]
  omega

theorem quarter_piece (j : ℕ) {r : ℝ} (hr : 2 ^ expandExp (j+7) ≤ r)
    (hy : r ≤ 2 ^ sizeExp (j+7)) :
    EGScale.PieceBounds (sample (j+7)) (2 ^ expandExp (j+7) / 4) r := by
  let H := expandExp (j+7)
  have hl : 71 ≤ H := (tail_exponents j).1
  have he : (2:ℝ)^H / 4 = 2^(H-2) := by
    rw [div_eq_iff (by norm_num : (4:ℝ) ≠ 0), show (4:ℝ) = 2^2 by norm_num,
      ← pow_add, Nat.sub_add_cancel (by omega)]
  change 2^H ≤ r at hr
  change EGScale.PieceBounds _ (2^H/4) r
  rw [he, sample_tail]
  have hw := width_gap j
  exact EGScale.dyadic_piece (tail_exponents j).2.1 (by omega)
    (by decide : 8 ≤ 12) (by unfold H; omega)
    (by rw [← he]; linarith [show (0:ℝ) ≤ 2^H by positivity]) hy

private theorem profile_exists (n : ℕ) : ∃ m : ℕ, n ≤ 2 ^ exponent m := by
  have hpow : n < 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ]; omega
  have hl : n ≤ exponent n := exponent_mono.id_le n
  exact ⟨n, hpow.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- Always choose the shortest sequence whose initial degree covers n. -/
def depth (n : ℕ) : ℕ := Nat.find (profile_exists n)

theorem depth_le {n m : ℕ} (hn : n ≤ 2 ^ exponent m) : depth n ≤ m :=
  Nat.find_min' (profile_exists n) hn

theorem before_depth {n m : ℕ} (hm : m < depth n) : 2 ^ exponent m < n :=
  lt_of_not_ge (Nat.find_min (profile_exists n) hm)

theorem depth_bound (n : ℕ) : n ≤ 2 ^ exponent (depth n) := Nat.find_spec (profile_exists n)

end EGThirtySeven

end CyclePartitionProof
