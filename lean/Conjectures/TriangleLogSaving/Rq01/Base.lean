import Conjectures.TriangleLogSaving.Rq09

/- Uses the public Rq09 framework by congge114 and its cited sources. -/
noncomputable section
open Finset PhaseRows JR11Code JG11
open scoped Classical
namespace Mend
def first : Finset ℕ := {1,2,8,17,28,31,40,48,51,64,73,76,81,84,90,95,105,108,113,115,120,124,127,129,134,138,140,147,151,154,166,169}
def last : Finset ℕ := {11,12,16,19,27,33,38,39,45,46,55,61,67,72,78,79}
def edgeCost (x y : ℕ) : Prop :=
   (decode (tag x ^^^ tag y)).card ≤ 73 ∨ (decode (tag x ^^^ tag y ^^^ ker)).card ≤ 73
def inexpensive (x a b : ℕ) : Prop :=
   (decode (tag x ^^^ tag a ^^^ tag b)).card ≤ 73 ∨
     (decode (tag x ^^^ tag a ^^^ tag b ^^^ ker)).card ≤ 73
def edges (f : ℕ → ℕ) := RQ.E.image fun i => (row i).image f
def zeros : Finset ℕ := D.filter (fun j => RGTwo.code j = 0)
def special (k : ℕ) := k = 1 ∨ k = 3
def regular (C : Finset ℕ) :=
  C ⊆ zeros ∧ C.card ≤ 16 ∧
    ∀ i ∈ C, ∃ j ∈ zeros \ C, ∃ l ∈ zeros \ C, j ≠ l ∧ edgeCost i j ∧ edgeCost i l
def fills (x : ℕ) (Y : Finset ℕ) :=
  x ∈ D ∧ special (RGTwo.code x) ∧ Y.card = 16 ∧
    ∀ y ∈ Y, y ∈ D ∧ RGTwo.code y = RGTwo.code x ∧ y ≠ x ∧ y ≠ 10
def low (σ : ℕ → ℕ) := ∀ i ∈ RQ.E, RQ.price σ i ≤ 73
def tones (σ : ℕ → ℕ) (s : Bool) := ∀ x ∈ D, RGTwo.code (σ x) = RQ.flip s x
end Mend
