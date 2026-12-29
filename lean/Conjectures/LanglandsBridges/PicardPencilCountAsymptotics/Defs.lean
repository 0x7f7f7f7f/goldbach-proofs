import Mathlib
noncomputable section
namespace Pic
open Filter Topology
open scoped Classical

def parts (g m : ℕ) := (((Finset.range (m+1)).filter (fun n => n % 3 ≠ 0)).powersetCard g).filter
  (fun S => (∑ n ∈ S, n) = m)
def sumW (w : ℕ → ℝ) (g m : ℕ) := (g.factorial:ℝ) * ∑ S ∈ parts g m, ∏ n ∈ S, w n
def first (w : ℕ → ℝ) (n : ℕ) := if n % 3 ≠ 0 then w n else 0
def multW (f h : ℕ → ℝ) (m : ℕ) := ∑ n ∈ Finset.range (m+1), f n * h (m-n)
def main (a : ℕ → ℝ) (p n : ℕ) := a n * (n:ℝ)^p
def tends (f a : ℕ → ℝ) (p : ℕ) :=
  Tendsto (fun n : ℕ => f n / (n:ℝ)^p - a n) atTop (𝓝 0)
def coef (g m : ℕ) := ((2:ℝ)^g + (-1:ℝ)^g * ((if 3 ∣ m then (3:ℝ) else 0) - 1)) / 3^g
def mask (m : ℕ) : ℝ := if m % 3 ≠ 0 then 1 else 0
def deg (p g : ℕ) := (p+1)*g - 1
def fact (p g : ℕ) := (p.factorial:ℝ)^g / (deg p g).factorial
end Pic
