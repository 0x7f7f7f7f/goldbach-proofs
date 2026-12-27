import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Mass

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

/-- An outgoing edge at level s and the q incoming edges at level s+1. -/
abbrev Address (K : Type) := ℕ × Option K
abbrev Profile (K R : Type) := Address K → Vec R

variable (A : Profile K R)

def incoming (s : ℕ) : Vec R := ∑ u : K, A (s,some u)

def advance : Profile K R →ₗ[ℂ] Profile K R where
  toFun a := fun
    | (0, none) => W (incoming a 0)
    | (s+1, none) => P π (s+1) (a (s,none))
    | (s, some u) => if h : u = 0 then incoming a (s+1)
        else branch π (s+1) (Units.mk0 u h) (a (s,none))
  map_add' := by
    intro a b
    funext ⟨s,c⟩
    cases c with
    | none => cases s <;> simp [incoming, sum_add_distrib]
    | some u => by_cases h : u = 0 <;> simp [h, incoming, sum_add_distrib]
  map_smul' := by
    intro r a
    funext ⟨s,c⟩
    cases c with
    | none => cases s <;> simp [incoming, smul_sum]
    | some u => by_cases h : u = 0 <;> simp [h, incoming, smul_sum]

@[simp] lemma advance_base :
    advance π A (0,none) = W (incoming A 0) := rfl

@[simp] lemma advance_out (s : ℕ) :
    advance π A (s+1,none) = P π (s+1) (A (s,none)) := rfl

@[simp] lemma advance_in (s : ℕ) :
    advance π A (s,some 0) = incoming A (s+1) := by
  simp [advance]

@[simp] lemma advance_turn (s : ℕ) (u : Kˣ) :
    advance π A (s,some (u:K)) = branch π (s+1) u (A (s,none)) := by
  simp [advance, Units.ne_zero u]

lemma incoming_next (s : ℕ) :
    incoming (advance π A) s = incoming A (s+1) + ∑ u : Kˣ, branch π (s+1) u (A (s,none)) := by
  unfold incoming
  rw [sum_units_zero]
  simp only [advance_in, advance_turn, incoming]

lemma W_next (s : ℕ) :
    W (incoming (advance π A) s) = W (incoming A (s+1)) + back π (s+1) (A (s,none)) := by
  rw [incoming_next, map_add, back]

def Good : Prop := ∀ a, Regular (A a)

variable {A}

lemma Good.incoming_reg (h : Good A) (s : ℕ) : Regular (incoming A s) :=
  Regular.sum fun _ _ => h _

lemma Good.advance (h : Good A) : Good (Shell.advance π A) := by
  rintro ⟨s,_ | u⟩
  · cases s with
    | zero => exact (h.incoming_reg 0).W
    | succ s => exact (h _).P π _
  · by_cases hu : u = 0
    · rw [hu, advance_in]
      exact h.incoming_reg _
    · let v := Units.mk0 u hu
      change Regular (Shell.advance π A (s, some (v:K)))
      rw [advance_turn]
      exact branch_reg π _ _ (h _)

variable (A)

def run (n : ℕ) : Profile K R := (advance π ^ n) A

@[simp] lemma run_zero : run π A 0 = A := rfl

lemma run_succ (n : ℕ) : run π A (n+1) = advance π (run π A n) := by
  rw [run, pow_succ']
  rfl

lemma Good.run {A : Profile K R} (h : Good A) (t : ℕ) : Good (Shell.run π A t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [run_succ]
    exact ih.advance π

def core (n : ℕ) := run π A n (0,none)

def source : ℕ → Vec R
  | 0 => A (0,none)
  | s+1 => W (incoming A s)

lemma Good.source {A : Profile K R} (h : Good A) (t : ℕ) : Regular (Shell.source A t) := by
  cases t with
  | zero => exact h _
  | succ _ => exact (h.incoming_reg _).W

lemma unfold_incoming (t s : ℕ) :
    W (incoming (run π A t) s) = W (incoming A (s+t)) +
      ∑ i ∈ range t, back π (s+i+1) (run π A (t-1-i) (s+i,none)) := by
  induction t generalizing s with
  | zero => simp
  | succ t ih =>
    rw [run_succ, W_next, ih (s+1), sum_range_succ', ← add_assoc]
    simp only [Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero]
    rw [show s+1+t=s+(t+1) by omega]
    refine congrArg (· + back π (s+1) (run π A t (s,none))) ?_
    refine congrArg (W (incoming A (s+(t+1))) + ·) ?_
    refine sum_congr rfl fun i _ => ?_
    rw [show s+1+i = s+(i+1) by omega, show t-1-i = t-(i+1) by omega]

lemma back_out (s t a : ℕ) (h : s ≤ a) :
    back π a (run π A t (s,none)) =
      if s ≤ t then back π a (core π A (t-s)) else back π a (A (s-t,none)) := by
  induction s generalizing t with
  | zero => simp [core]
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      rw [run_succ, advance_out, back_proj π h, ih t (by omega)]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub]

end Shell
