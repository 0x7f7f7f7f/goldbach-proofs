import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Walk

open Finset S24
open scoped Classical
noncomputable section
namespace HalfSun

def cash (q : ℕ) (f : (q : ℕ) → [NeZero q] → ZMod q → ℂ) :=
  if h : 0 < q then
    letI : NeZero q := ⟨h.ne'⟩
    mass (f q)
  else 0

def spend (Q L : ℕ) (f : (q : ℕ) → [NeZero q] → ZMod q → ℂ) :=
  ∑ q ∈ Icc 1 Q, if q.Coprime L then cash q f else 0

lemma cash_eq {q : ℕ} [NeZero q] (f : (q : ℕ) → [NeZero q] → ZMod q → ℂ) :
    cash q f = mass (f q) := dite_eq_left (NeZero.pos q)

lemma cash_nonneg (q : ℕ) (f : (q : ℕ) → [NeZero q] → ZMod q → ℂ) :
    0 ≤ cash q f := by
  unfold cash
  split
  · rename_i h
    let _ : NeZero q := ⟨h.ne'⟩
    exact mass_nn (f q)
  · exact le_rfl

lemma spend_nonneg (Q L : ℕ) (f : (q : ℕ) → [NeZero q] → ZMod q → ℂ) :
    0 ≤ spend Q L f :=
  sum_nonneg fun q _ => by split; exact cash_nonneg q f; exact le_rfl

def boxes (B : Finset (ℕ×ℕ)) (q : ℕ) [NeZero q] : ZMod q → ℂ := raw q B
def walks (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (q : ℕ) [NeZero q] : ZMod q → ℂ :=
  walk S (raw q B)
