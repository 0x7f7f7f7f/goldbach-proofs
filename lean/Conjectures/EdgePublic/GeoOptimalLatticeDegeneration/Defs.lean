import Mathlib

namespace Long173
open MeasureTheory Real Filter Topology Set Metric
open scoped ComplexConjugate
noncomputable section

def q (a : ℝ) := Real.exp (-Real.pi*a)
def mass (a σ : ℝ) := q a * |Real.cos (Real.pi*σ)| + a*q a^2
def θ (a σ : ℝ) (z : ℂ) := jacobiTheta₂ z (⟨σ,a⟩:ℂ)
def V (a σ : ℝ) (z w : ℂ) :=
  θ a σ (z + Complex.I*w) * conj (θ a σ (conj z + Complex.I * conj w))
def L (a σ : ℝ) (z w : ℂ) := Complex.log (V a σ z w) / 2
def U (a σ x w : ℝ) := ‖θ a σ ((x:ℂ) + Complex.I * (w:ℂ))‖ * Real.exp (-Real.pi*w^2/a)
def cell (a : ℝ) := Set.Icc (-a/2) (a/2)
def I (a σ p : ℝ) := (∫ x in (0:ℝ)..1, ∫ w in -a/2..a/2, U a σ x w ^ p)/a
def G (a σ p : ℝ) := I a σ p ^ 2 / I a σ (2*p)
def unit (p : ℝ) := Real.sqrt (p*Real.log p/(4*Real.pi))
def J (H : ℂ → ℂ) (p : ℝ) := ∫ x in (0:ℝ)..1, Real.exp (p * (H (x:ℂ)).re)
def good (a σ K : ℝ) : Prop :=
  (∀ z w : ℂ, ‖z‖ ≤ 16 → ‖w‖ ≤ 4 → ‖V a σ z w - 1‖ ≤ K*q a) ∧
  (∀ z : ℂ, ‖z‖ ≤ 16 → ‖V a σ z 0 - 1‖ ≤ K*mass a σ) ∧
  (∀ z w : ℂ, ‖z‖ ≤ 16 → ‖w‖ ≤ a/4 → ‖V a σ z w - 1‖ ≤ K*Real.exp (-Real.pi*a/4)) ∧
  (∀ x w : ℝ, w ∈ cell a → U a σ x w ≤ K * Real.exp (-Real.pi*w^2/a)) ∧
  (∀ x w : ℝ, (x = 0 ∨ x = 1/2) → U a σ x w = U a σ x (-w))
def vertical (a σ ε : ℝ) (H : ℂ → ℂ) (W : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Icc (0:ℝ) 1, |W x| ≤ 1 ∧
    (∀ w ∈ cell a, U a σ x w ≤ Real.exp ((H (x:ℂ)).re - (Real.pi-ε)*(w-W x)^2/a)) ∧
    (∀ w : ℝ, |w-W x| ≤ a/16 →
      Real.exp ((H (x:ℂ)).re - (Real.pi+ε)*(w-W x)^2/a) ≤ U a σ x w)
def profile (a σ K ε : ℝ) (H : ℂ → ℂ) (W : ℝ → ℝ) : Prop :=
  DifferentiableOn ℂ H (Metric.closedBall 0 12) ∧
  (∀ z : ℂ, ‖z‖ ≤ 12 → ‖H z‖ ≤ K * mass a σ) ∧
  (∀ x ∈ Set.Icc (0:ℝ) 1, (H (x:ℂ)).im = 0) ∧
  W 0 = 0 ∧ W (1/2) = 0 ∧ vertical a σ ε H W
end
end Long173
