import Mathlib

/- Following Sebastian Sonntag, PROOF_OMEGA, sebthedoc/list-edge-coloring-gp
   at fa3a785e5478. We polarize the columns directly over permutations. -/
noncomputable section
open Finset Equiv
open scoped Classical
namespace OrthoP
variable {p : ℕ} [Fact p.Prime]
def atom (x : ZMod p) : ZMod p → ℂ := fun j => if j = x then 1 else 0

def wave (t : ZMod p) : ZMod p → ℂ := fun j => ZMod.stdAddChar (t * j)

def mat (a b : ZMod p → ℂ) (s : ZMod p → ZMod p) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun j i => if i = 0 then a j else if i = 1 then b j else atom (i + s i) j

def phi (a b : ZMod p → ℂ) : ℂ := ∑ σ : Perm (ZMod p), (mat a b σ).det

def wt (i : ZMod p) : ZMod p := if i = 1 ∨ i = -1 then 0 else i
def score (σ : Perm (ZMod p)) : ZMod p := ∑ i : ZMod p, wt i * σ i
def amp (p : ℕ) [Fact p.Prime] : ℂ := ∑ σ : Perm (ZMod p), ZMod.stdAddChar (score σ)

def dom (i : Fin (p-2)) : ZMod p := ↑(i.val+2 : ℕ)
def cod (b : ℕ) (i : Fin (p-2)) : ZMod p :=
  if i.val+1 < b then ↑(i.val+1 : ℕ) else ↑(i.val+2 : ℕ)

def lifts (p : ℕ) [Fact p.Prime] (g : Fin (p-2) → ZMod p) : ℤ :=
  ∑ σ ∈ (univ : Finset (Perm (Fin (p-2)))).filter
    (fun σ => Function.Injective (fun i : Fin (p-2) => g (σ i) - dom i)), (Perm.sign σ : ℤ)
