import Mathlib
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

def R (y : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n) - y

def delta (h t : ℝ) : ℝ :=
  R (Real.exp (t+h)) - R (Real.exp t)

def G (a L h t : ℝ) : ℝ :=
  Real.exp (-a * |t-L| - t) * (delta h t)^2

def f (L h t : ℝ) : ℝ :=
  Real.exp (-2 * |t-L| - t/2) * delta h t

def ph (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

def four (L h w : ℝ) : ℂ :=
  ∫ t : ℝ, ph (-(w*t)) * (f L h t : ℂ)

def raw (L w : ℝ) (n : ℕ) : ℂ :=
  (↑(Λ n * Real.exp (-2 * |Real.log n - L|) / Real.sqrt n) : ℂ) * ph (-(w * Real.log n))

def pole (L w : ℝ) : ℂ :=
  let z := (1 / 2 : ℂ) - (w : ℂ) * Complex.I
  4 * Complex.exp (z * (L:ℂ)) / (4 - z^2)

def wave (L w : ℝ) : ℂ := ph (w*L) * ((∑' n, raw L w n) - pole L w)

def border (T w : ℝ) : ℝ :=
  1/(1+w) + 1/(1+(T-w))

def V (T L : ℝ) := (Real.log (T+3)) ^ 2 * (1 + T * Real.exp (-4*L))
end StepZ
