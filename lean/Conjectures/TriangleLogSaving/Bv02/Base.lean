import Mathlib

open Finset Filter Topology
noncomputable section
namespace BV

def a (n : ℕ) : ℝ := 2*Real.pi*((n:ℝ)+Real.sqrt 2 * (n:ℝ)^2)

def obs (W : ℂ → ℂ) (h b c e : ℝ) (x : ℝ) : ℝ :=
  (W ((1 + h*x : ℝ) : ℂ)).re * (1 + c * Real.cos (b*x) - e * Real.sin (b*x))

def jet (W : ℂ → ℂ) (k : ℕ) (h b c e x : ℝ) : ℝ :=
  iteratedDeriv k (obs W h b c e) x

end BV
