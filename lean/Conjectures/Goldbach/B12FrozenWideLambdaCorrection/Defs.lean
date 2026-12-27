import Mathlib

open Finset MeasureTheory
noncomputable section
namespace FWL

def E (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
def U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def B (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def Q (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def H (n : ℕ) := 256 * Q n * (Nat.log 2 (n + 2)) ^ 2
def width (n q : ℕ) : ℝ := (H n : ℝ) / ((q : ℝ) * n)
def W (n : ℕ) := {t : ℝ | ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q n ∧ a ≤ q ∧
    Nat.Coprime a q ∧ |t - (a : ℝ) / q| ≤ width n q}
def Mang (m : ℕ) : ℝ := ArithmeticFunction.vonMangoldt m
def wt (n a : ℕ) : ℝ :=
  ∑ d ∈ a.divisors.filter (fun d => U n < d), ((ArithmeticFunction.moebius d : ℤ) : ℝ)
def f (n lo hi m : ℕ) : ℝ :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a), wt n a * Mang (m / a)
def S (n : ℕ) (v : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (v k : ℂ) * E ((k : ℝ) * t)
def V (n : ℕ) (t : ℝ) : ℂ := ∑ k ∈ Icc 1 n, E ((k : ℝ) * t)
def units (q : ℕ) := (range q).filter (fun r => Nat.Coprime r q)
def Z (q a r : ℕ) : ℂ := E ((a : ℝ) * ((r : ℝ) / q))
def ram (q a : ℕ) : ℂ := ∑ r ∈ units q, Z q a r
def D (n lo hi q : ℕ) : ℂ :=
  ∑ a ∈ Ioc lo hi, (wt n a : ℂ) * (ram q a / (q.totient : ℂ)) / (a : ℂ)
def err (q b x : ℕ) : ℝ :=
  (∑ k ∈ (Icc 1 x).filter (fun k => k % q = b), Mang k)
    - if b.Coprime q then (x : ℝ) / q.totient else 0

def L (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 100000 : ℝ)
def M (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 128 : ℝ)
end FWL
