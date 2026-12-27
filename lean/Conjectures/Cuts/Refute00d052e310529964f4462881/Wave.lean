import Conjectures.Cuts.Refute00d052e310529964f4462881.Basic

noncomputable section
open MeasureTheory Set Filter HalfLog
open scoped Real Topology
namespace Mesh

def a : ℝ := Real.sqrt 5 / 2
def b : ℝ := Real.sqrt 13 / 2
def carrier (κ x : ℝ) := Real.cos (2*π*a*x) + κ*Real.cos (2*π*b*x)
def slopeH (κ x : ℝ) := -2*π*a*Real.sin (2*π*a*x) - 2*π*b*κ*Real.sin (2*π*b*x)

structure Envelope (A : ℝ → ℝ) : Prop where
  cont : Continuous A
  decay : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |A x| * (1+|x|)^j ≤ C

def bell (u : ℝ) : ℂ := Complex.exp (-π * (1 + Complex.I) * (u:ℂ)^2)
def weight (u : ℝ) : ℂ := bell u / (∫ v : ℝ, bell v)
def angle (freq : ℝ) : ℝ := π * (freq^2/2-1/8)
def cis (θ : ℝ) : ℂ := Complex.exp ((θ:ℂ) * Complex.I)
def blur (A : ℝ → ℝ) (freq x : ℝ) : ℂ :=
  ∫ u : ℝ, weight u * (A (x+freq/2+u) : ℂ)
def wave (A : ℝ → ℝ) (freq x : ℝ) : ℂ :=
  cis (π*(x^2+2*freq*x)) * cis (angle freq) * blur A freq x
def cosine (A : ℝ → ℝ) (freq x : ℝ) : ℂ :=
  (((wave A freq x + wave A (-freq) x) / 2).re : ℂ)
def sine (A : ℝ → ℝ) (freq x : ℝ) : ℂ :=
  (((wave A freq x - wave A (-freq) x) / (2*Complex.I)).re : ℂ)
def ground (x : ℝ) : ℂ := (Real.exp (-π*x^2) : ℂ)

def reading (f : ℝ → ℝ) (A : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (-1:ℝ)^n * f (Real.log (n+t)/2) /
    (Real.exp ((Real.log (n+t)/2)/2) * A (Real.sqrt (n+t)))

def nearGrid (κ ε X : ℝ) (R : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ ε →
    |R t - carrier κ (Real.sqrt (X^2+t)) * Real.sin (π*t)| ≤ 1 / X^12

def tailGrid (κ ε X δ : ℝ) (R : ℝ → ℝ) : Prop :=
  ∃ h : ℝ, |h| ≤ δ ∧
    (∀ t : ℝ, |t| = ε →
      |R t - (carrier κ X + h + slopeH κ X * t / (2*X)) * Real.sin (π*t)| ≤
        δ * (|carrier κ X + h| + 1/X)) ∧
    (|carrier κ X + h| ≤ 100/X → R 0 * slopeH κ X < 0)

def Grids (κ ε δ : ℝ) (N : ℕ) (f A : ℝ → ℝ) : Prop :=
  (∀ x, 0 < A x) ∧ (∀ n : ℕ, 1 ≤ n → n ≤ N → f (node n) = 0) ∧
  ∀ n : ℕ, N < n →
    nearGrid κ ε (Real.sqrt n) (reading f A n) ∨
    tailGrid κ ε (Real.sqrt n) δ (reading f A n)

def perturbed : Prop :=
  ∀ η : ℝ, 0 < η → η < 1/4 →
  ∃ (u : ℕ → ℝ) (f : ℝ → ℝ), u 1 = 0 ∧
    (∀ n : ℕ, 2 ≤ n → |u n - node n| ≤ η*(node (n+1) - node n)) ∧
    ker f ∧ (∀ n : ℕ, 1 ≤ n → f (u n) = 0) ∧ f ≠ 0

def survives (κ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1/16 → ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
    ∃ (N : ℕ) (f A : ℝ → ℝ), L ≤ N ∧ ker f ∧ Grids κ ε δ N f A

end Mesh

end
