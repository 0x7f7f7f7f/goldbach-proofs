import Mathlib
import Conjectures.TriangleLogSaving.Ts03

noncomputable section
open scoped Classical
open Finset Filter TwoSieve
namespace CellMod

def coeff (n a : ℕ) : ℝ :=
  -(∑ d ∈ a.divisors.filter (fun d => d^16 ≤ n), (ArithmeticFunction.moebius d : ℝ))

structure Size (n : ℕ) (U : ℝ) : Prop where
  big : 100 ≤ U
  scale : (n:ℝ) = U^120000
  hn : 4 ≤ n
  log : 1 + Real.log n ≤ U
  tau : ∀ t : ℕ, t ≤ n^2 → τ t ≤ U

structure WindowOK (n m : ℕ) (s : Finset ℕ) (U : ℝ) : Prop where
  hs : primes s
  count : (2:ℝ)^s.card ≤ U
  prod : pr s ≤ n^8
  low : ∀ t : ℕ, t^3 ≤ n → t*n.sqrt ≤ m
  mid : 2*m+2 ≤ n

def latticeFactor (s : Finset ℕ) (A B N : ℕ) : ℝ :=
  ∑ t ∈ s.powerset, if (pr t).Coprime (N*A) then sg t / ((B*pr t).totient:ℝ) else 0

def Cancels (n : ℕ) (U : ℝ) : Prop :=
  ∀ {b H : ℕ}, 0 < b → b ≤ n^2 → 0 < H → H ≤ n^12 →
  ∀ lo hi : ℕ, hi ≤ n → (∀ x ∈ Icc lo hi, 1 < b*x) →
    |∑ x ∈ (Icc lo hi).filter (fun x => x.Coprime H), coeff n (b*x) / (x:ℝ)| ≤ (b:ℝ) / U^600
end CellMod
end
