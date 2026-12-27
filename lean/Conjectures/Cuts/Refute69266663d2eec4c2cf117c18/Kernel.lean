import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic

open MeasureTheory
noncomputable section
namespace Annulus

def sn (x : ℝ) := if x = 0 then (1 : ℝ) else Real.sin x / x
def pulse (h x : ℝ) : ℂ :=
  ((Real.sqrt h * sn (h*x/2) : ℝ) : ℂ) * e (-(0+5/2)*h*x)
def bil (h x z : ℝ) : ℂ :=
  (∫ s : ℝ, (Complex.normSq (pulse h s) : ℂ) * pulse h (x-s) * star (pulse h (z-s))) /
    ((2*Real.pi : ℝ) : ℂ)

def B (m : ℕ) : ℝ := 2*Real.pi*m
def C (m : ℕ) : ℝ := B m + 4*Real.pi/5
def ann (m : ℕ) (x : ℝ) : ℂ :=
  ∫ d in Set.Ioc (B m) (C m), bil 1 x (x-d) + bil 1 x (x+d)

def Spectral (m : ℕ) (M : ℝ → ℝ) : Prop :=
  Continuous M ∧ Function.support M ⊆ Set.Icc (-1 : ℝ) 1 ∧
  (∀ z ∈ subband, -100 ≤ M z ∧ M z ≤ -0.01) ∧
  ∀ v : ℝ, (B m : ℂ) * ann m v =
    ∫ z in Set.Icc (-1 : ℝ) 1, (M z : ℂ) * e (-v*z)

def RegularSlice (m : ℕ) (k : ℝ) : Prop :=
  ∀ v d : ℝ, |d| ≤ C m →
    ‖bil 1 v (v-d)‖ ≤ k / (1+v^2) ∧
    ∀ d' : ℝ, |d'| ≤ C m →
      ‖bil 1 v (v-d) - bil 1 v (v-d')‖ ≤ k / (1+v^2) * |d-d'|

end Annulus
