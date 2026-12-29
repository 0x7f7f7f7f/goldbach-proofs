import Mathlib
import Conjectures.TriangleLogSaving.D02dV2
/- Common definitions adapted from WP03 by allezgavin, D02dV2 by kamyururi. -/
noncomputable section
namespace WLo
open MeasureTheory
open scoped Classical

def mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
def complete := fun (Γ : Finset ℝ) (T : ℝ) =>
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y
def F := fun (Γ : Finset ℝ) (a : ℝ) =>
 ∑ y ∈ Γ, ∑ z ∈ Γ, (mult y : ℝ) * mult z * (4/(4+(y-z)^2)) * Real.cos (a*(y-z))
def z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
def A := fun m j : ℕ =>
 let N : ℕ := 2^m
 let h : ℕ := 2^(m-j)
 (∑ x ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Ioc (x-h) x, z n)^2) / ((N:ℝ)*h)
def cut := fun (X : ℝ) (j : ℕ) =>
 (Real.log X)^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 ∧ (j:ℝ)*Real.log 2 < Real.log X
def J := fun X : ℝ => (Finset.range (⌊Real.logb 2 X⌋₊+1)).filter (cut X)
def psi := fun y : ℝ => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
def E (x : ℕ) := ∑ n ∈ Finset.Icc 1 x, z n

def R (x : ℝ) := psi x - x

def Y (m : ℕ) : ℝ := 2^m

def G (X : ℝ) (j : ℕ) (t : ℝ) :=
  Real.exp (-2*|t-Real.log X|-t) *
    (R (Real.exp (t+1/Y j))-R (Real.exp t))^2

def P (x : ℝ) (j : ℕ) : ℝ := ZUpper.F x (Y j) / Y j

def D (L t : ℝ) : ℝ := L^3/t^2 + L / Real.sqrt t

def count (s : Finset ℕ) (f : ℕ → ℝ) (t : ℝ) : ℝ :=
  ((s.filter fun j => t < f j).card:ℝ)

def Wk (L : ℝ) (s : Finset ℕ) (f : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → count s f t ≤ C * D L t

def bd (m j r : ℕ) :=
  let t := Y (m-r)
  let b := Y (j-r)
  let l := 2*(m-r)-(j-r)
  ZUpper.budget t b l + ZUpper.budget (2*t) b l

def B := fun X u : ℝ => Real.log X / u^2 + Real.sqrt (Real.log X / u)
def ZBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
  ∃ Γ : Finset ℝ, complete Γ X ∧ ∀ u : ℝ, 1 ≤ u →
  (((J X).filter fun j : ℕ => u*Real.log X <
    F (Γ.filter fun y => y ≤ (2:ℝ)^j) (Real.log X) / (2:ℝ)^j).card:ℝ) ≤ C*B X u
def ABound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 4 ≤ m → ∀ u : ℝ, 1 ≤ u →
  let X := (2:ℝ)^m
  (((Finset.range m).filter fun j : ℕ => cut X j ∧ u*Real.log X < A m j).card:ℝ) ≤ C*B X u

end WLo
