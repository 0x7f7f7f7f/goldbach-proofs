import Mathlib

/- Adapted from allezgavin's earlier ZC01 work (Codex, GPT-6.3 Astra). -/

open MeasureTheory
open scoped Classical
noncomputable section
namespace ZDensityWindow

def rho (y : ℝ) := (1/2:ℂ)+Complex.I*(y:ℂ)
def mu (y : ℝ) := analyticOrderNatAt riemannZeta (rho y)
def hit (y : ℝ) := 0 < y ∧ riemannZeta (rho y) = 0
def J (f : ℝ → ℝ) (y : ℝ) (j : ℕ) :=
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp (Complex.I*(y*x:ℝ)) * f x
def full (T : ℝ) (Z : Finset ℝ) := ∀ y, y ∈ Z ↔ hit y ∧ y ≤ T
def smooth (f : ℝ → ℝ) := ∀ l : ℕ, ContDiff ℝ l f
def sym (f : ℝ → ℝ) := ∀ x, f (-x) = f x
def box (f : ℝ → ℝ) (r : ℝ) := ∀ x, r < |x| → f x = 0
def wave (y x : ℝ) := Complex.exp (Complex.I*(y*x:ℝ))
def jet {ι : Type} [Fintype ι] (a : ι → ℂ) (t : ι → ℝ) (y : ℝ) (j : ℕ) : ℂ :=
  ∑ i, a i * (t i:ℂ)^j * wave y (t i)

def Can (g R M : ℝ) (m : ℝ → ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (t : ι → ℝ),
    (∀ i, |t i| ≤ R) ∧ (∑ i, ‖a i‖) ≤ M ∧ jet a t g 0 = 1 ∧
    ∀ y, ∀ j : ℕ, j < m y → jet a t y j = 0

def close (Z : Finset ℝ) (x r : ℝ) : ℝ :=
  ∑ y ∈ Z.filter (fun y => |x-y| ≤ r), (mu y:ℝ)
def sep (F : Finset ℝ) := ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|
def bits (F : Finset ℝ) (y : ℝ) : ℕ := if y ∈ F then 1 else 0
def near (g : ℝ) (y : ℝ) : ℕ := if y = g then 1 else 0
def wanted (Z : Finset ℝ) (g y : ℝ) : ℕ :=
  (if y ∈ Z.erase g then mu y else 0) + (if -y ∈ Z then mu (-y) else 0)
def loss (Z : Finset ℝ) (g : ℝ) :=
  ∏ y ∈ Z.erase g, (min 1 |g-y|)^(mu y)
def target (Z : Finset ℝ) (T g : ℝ) :=
  ∏ y ∈ Z.erase g, (min 1 (|g-y| * Real.log T))^(mu y)
end ZDensityWindow
