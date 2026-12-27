import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockSplit

open MeasureTheory Finset

namespace P61.Base
noncomputable section

variable (B : Base)

def before : List Bool → ℝ → ℝ
  | [], y => y
  | a :: u, y => B.prestate a (before u y)

theorem after_before (u : List Bool) (y : ℝ) : B.after u (B.before u y) = y := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [before, after, advance_prestate, ih]

theorem before_after (u : List Bool) (x : ℝ) : B.before u (B.after u x) = x := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => rw [after, before, ih, prestate_advance]

theorem before_sub (u : List Bool) (y z : ℝ) :
    B.before u y - B.before u z = ((-B.q) ^ u.length)⁻¹ * (y-z) := by
  induction u with
  | nil => simp [before]
  | cons a u ih =>
    rw [before, before, prestate, prestate, ← sub_div, sub_sub_sub_cancel_right,
      ih, List.length_cons, pow_succ, mul_inv, div_eq_mul_inv]
    ring

theorem integral_before (u : List Bool) (f : ℝ → ℂ) :
    (∫ x, f x) = (B.q ^ u.length)⁻¹ • ∫ y, f (B.before u y) := by
  induction u generalizing f with
  | nil => simp [before]
  | cons a u ih =>
    have h := B.integral_advance a (fun y => f (B.prestate a y))
    simp only [B.prestate_advance] at h
    rw [h, ih (fun y => f (B.prestate a y)), smul_smul, List.length_cons,
      pow_succ', mul_inv]
    simp only [before]

def start (u : List Bool) (a : Bool) (y : ℝ) : ℝ := B.before u (B.prestate a y)

theorem start_eq (u : List Bool) (a : Bool) (y : ℝ) :
    B.start u a y = B.start u a 0 + ((-B.q) ^ (u.length+1))⁻¹ * y := by
  have h := B.before_sub u (B.prestate a y) (B.prestate a 0)
  rw [prestate, prestate, ← sub_div, sub_sub_sub_cancel_right, sub_zero, div_eq_mul_inv y] at h
  unfold start prestate
  rw [pow_succ, mul_inv]
  linarith

theorem integral_start (u : List Bool) (a : Bool) (f : ℝ → ℂ) :
    (∫ x, f x) = (B.q ^ (u.length+1))⁻¹ • ∫ y, f (B.start u a y) := by
  have h := B.integral_advance a (fun y => f (B.start u a y))
  simp only [start, B.prestate_advance] at h
  rw [B.integral_before u f, h, smul_smul, pow_succ, mul_inv]
  rfl

def lastState (j : ℕ) (b : Bool) (y : ℝ) : ℝ :=
  B.after (List.replicate j true ++ [b]) y

theorem after_sub (u : List Bool) (y z : ℝ) :
    B.after u y - B.after u z = (-B.q) ^ u.length * (y-z) := by
  induction u generalizing y z with
  | nil => simp [after]
  | cons a u ih =>
    rw [after, after, ih, advance, advance, List.length_cons, pow_succ]
    ring

theorem lastState_sub (j : ℕ) (b : Bool) (y z : ℝ) :
    B.lastState j b y - B.lastState j b z = (-B.q) ^ (j+1) * (y-z) := by
  simp only [lastState, B.after_sub, List.length_append, List.length_replicate, List.length_singleton]

def prefixPhase (u : List Bool) (a : Bool) (j : ℕ) (i : ℕ × ℤ) : ℂ :=
  e (B.lam i * B.start u a 0 + B.mu i * futureList B.α⁻¹ (u ++ a :: List.replicate j true))

def lastPhase (k j : ℕ) (b : Bool) (i : ℕ × ℤ) : ℂ :=
  e (B.mu i * (1 - B.α⁻¹) * B.α⁻¹ ^ (k+j+1) * bit b)

def osc (k : ℕ) (i : ℕ × ℤ) (y : ℝ) : ℂ :=
  e (B.lam i * ((-B.q) ^ (k+1))⁻¹ * y)

theorem split_phase (u : List Bool) (a : Bool) (j : ℕ) (b : Bool) (t : List Bool)
    (i : ℕ × ℤ) (y : ℝ) :
    e (B.lam i * B.start u a y + B.mu i * futureList B.α⁻¹
      (u ++ a :: (List.replicate j true ++ b :: t))) =
      B.prefixPhase u a j i *
        ((B.lastPhase u.length j b i *
          e ((B.mu i * B.α⁻¹ ^ (u.length+j+2)) * futureList B.α⁻¹ t)) *
          B.osc u.length i y) := by
  let v := u ++ a :: List.replicate j true
  have hv : v.length = u.length+j+1 := by simp [v, Nat.add_assoc]
  have he : (u ++ a :: (List.replicate j true ++ b :: t)) = v ++ b :: t := by simp [v]
  rw [he, futureList_append, hv, futureList, start_eq, prefixPhase, lastPhase,
    osc, ← e_add, ← e_add, ← e_add, show u.length + j + 2 = (u.length + j + 1) + 1 by omega,
    pow_succ _ (u.length+j+1)]
  unfold v
  congr 1
  ring

end
end P61.Base
