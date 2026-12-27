import Mathlib

/- Symmetric finite-frequency tests and a comparison with a uniform phase grid. -/
noncomputable section
open MeasureTheory Set Polynomial
open scoped Classical Real
namespace ZeroWindow

def rho (y : ℝ) : ℂ := (1/2:ℂ) + Complex.I*(y:ℂ)
def mu (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)
def hit (y : ℝ) : Prop := 0 < y ∧ riemannZeta (rho y) = 0

def J (f : ℝ → ℝ) (y : ℝ) (j : ℕ) : ℂ :=
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x

def kill (f : ℝ → ℝ) (y : ℝ) : Prop :=
  0 < mu y ∧ ∀ j : ℕ, j < mu y → J f y j = 0

def sym (f : ℝ → ℝ) : Prop := ∀ x, f (-x) = f x

def prob (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1

def win (f : ℝ → ℝ) (w : ℝ) : Prop :=
  (∀ l : ℕ, ContDiff ℝ l f) ∧ sym f ∧ prob f ∧ ∀ x, w < 2*|x| → f x = 0

def works (T w : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, win f w ∧ ∀ y, hit y → y ≤ T → kill f y

def count (S : Finset ℝ) (t : ℝ) : ℝ :=
  ∑ y ∈ S.filter (fun y => y ≤ t), (mu y : ℝ)

structure Data (S : Finset ℝ) (A T : ℝ) : Prop where
  spec : ∀ y : ℝ, y ∈ S ↔ hit y ∧ y ≤ T
  mult : ∀ y ∈ S, 0 < mu y
  apos : 0 < A
  error : ∀ t : ℝ, 2 ≤ t → t ≤ T →
    |count S t - (t/(2*π)*Real.log (t/(2*π*Real.exp 1)) + 7/8)| ≤ A*Real.log t

structure Large (A T : ℝ) : Prop where
  tpos : 0 < T
  log_ge : 10 ≤ Real.log T
  room : 100*(A+1)*(Real.log T)^3 ≤ T

abbrev Index (S : Finset ℝ) := Σ y : S, Fin (mu y.val)

def phase (y x : ℝ) : ℂ := Complex.exp (Complex.I*(y*x:ℝ))

def coord (y : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (Complex.I^j * (x:ℂ)^j * phase y x).re

def test {S : Finset ℝ} (c : Index S → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * coord i.1.val i.2.val x

def shift (h q : ℝ) : Module.End ℂ (ℝ → ℂ) where
  toFun f x := (q : ℂ) * f (x-h)
  map_add' f g := by funext x; simp [mul_add]
  map_smul' a f := by funext x; simp; ring

def act (h q : ℝ) (P : ℂ[X]) (f : ℝ → ℂ) : ℝ → ℂ :=
  (Polynomial.aeval (shift h q) P) f

def factor (h y : ℝ) : ℂ[X] := X - C (phase y (-h))

def covers (S : Finset ℝ) (h : ℝ) (P : ℂ[X]) : Prop :=
  ∀ y ∈ S, factor h y ^ mu y ∣ P ∧ factor h (-y) ^ mu y ∣ P

inductive Matched (δ : ℝ) : ℕ → ℂ[X] → ℂ[X] → Prop where
  | one : Matched δ 0 1 1
  | root {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (he : ‖u-v‖ ≤ δ) :
      Matched δ 1 (X-C u) (X-C v)
  | mul {r s : ℕ} {P Q P' Q' : ℂ[X]} (a : Matched δ r P Q) (b : Matched δ s P' Q') :
      Matched δ (r+s) (P*P') (Q*Q')

def cell (S : Finset ℝ) (T : ℝ) (n j : ℕ) : Finset ℝ :=
  S.filter fun y => (j:ℝ)*(T/n) < y ∧ y ≤ ((j:ℝ)+1)*(T/n)

def tail (u : ℝ → ℝ) (α b : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-α*(x+b))*|u x|

def core (u : ℝ → ℝ) (b : ℝ) : ℝ := ∫ x in Icc (-b) b, |u x|

end ZeroWindow
