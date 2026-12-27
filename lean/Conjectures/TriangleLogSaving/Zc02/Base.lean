import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt
noncomputable section

namespace ZDen

def coeff (L : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ((Λ n * hKern L (Real.log n) / Real.sqrt n : ℝ) : ℂ)

end ZDen
