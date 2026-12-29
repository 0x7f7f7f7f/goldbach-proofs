import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Iterate

namespace CyclePartitionProof

/-!
Reverse degree indices. Rounding the geometric step upward at each
transition gives integral exponents throughout. The seven-index width
comparison below includes the full accumulation of rounding errors.
-/

namespace EGScale

def exponent : ℕ → ℕ
  | 0 => 76
  | i + 1 =>
    match i with
    | 0 => 88
    | 1 => 103
    | 2 => 124
    | 3 => 156
    | 4 => 204
    | 5 => 282
    | 6 => 400
    | _ => (6 * exponent i + 4) / 5

theorem exponent_step {i : ℕ} (hi : 7 ≤ i) :
    6 * exponent i ≤ 5 * exponent (i + 1) ∧
    5 * exponent (i + 1) ≤ 6 * exponent i + 4 := by
  have he : exponent (i + 1) = (6 * exponent i + 4) / 5 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 7]
    rfl
  omega

theorem exponent_lower {i : ℕ} (hi : 7 ≤ i) : 400 + 80 * (i - 7) ≤ exponent i := by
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
private theorem distance (j : ℕ) :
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
    interval_cases j <;> decide

def sizeExp (i : ℕ) : ℕ := 9 + exponent (i + 1) + 2 * i

def slackExp : ℕ → ℕ
  | 0 => 5
  | 1 => 6
  | 2 => 6
  | 3 => 6
  | 4 => 7
  | 5 => 7
  | 6 => 8
  | j + 7 => 8 + j

def expandExp (i : ℕ) : ℕ := exponent i - slackExp i

theorem width_gap (j : ℕ) :
    3 * sizeExp (j + 7) + 4 * exponent j + 6 * j + 140 ≤ 5 * expandExp (j + 7) := by
  have h₁ := distance j
  have h₂ := (exponent_step (by omega : 7 ≤ j + 7)).2
  unfold sizeExp expandExp
  rw [show slackExp (j + 7) = 8 + j from rfl]
  omega

theorem scale_exponents (i : ℕ) :
    71 ≤ expandExp i ∧ 97 ≤ sizeExp i ∧ expandExp i ≤ sizeExp i ∧
    expandExp i + slackExp i = exponent i ∧
    sizeExp i - expandExp i + 3 ≤ 2 ^ slackExp i ∧
    3 * sizeExp i + 4 * sampleExp i + 32 ≤ 5 * expandExp i := by
  by_cases h : 7 ≤ i
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_comm 7] at h ⊢
    have ha := width_gap j
    have hp : sampleExp (j + 7) ≤ 12 := min_le_right _ _
    have hl := exponent_lower h
    have he := exponent_step h
    have hu := tail_upper j
    unfold sizeExp expandExp at ha ⊢
    rw [show slackExp (j + 7) = 8 + j from rfl] at ha ⊢
    rw [pow_add 2 8, show (2 : ℕ) ^ 8 = 256 by decide]
    omega
  · have hlt := lt_of_not_ge h
    interval_cases i <;> decide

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

end EGScale

end CyclePartitionProof
