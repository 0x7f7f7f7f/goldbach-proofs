import Mathlib

noncomputable section
namespace B12P
open Finset

def U (n : ℕ) := ⌊(n : ℝ) ^ (1 / 16 : ℝ)⌋₊
def B₁ (n : ℕ) := ⌊(n : ℝ) ^ (1 / 4 : ℝ)⌋₊
def B₂ (n : ℕ) := ⌊(n : ℝ) ^ (1 / 3 : ℝ)⌋₊
def P₀ (n : ℕ) := ⌊(n : ℝ) ^ (1 / 64 : ℝ)⌋₊
def mu (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ) : ℝ)
def tau (d : ℕ) : ℝ := d.divisors.card
def L (n : ℕ) := Real.log (n : ℝ)
def T (n : ℕ) : ℝ := 1 + L n + (((range (n+1)).sup fun d => d.divisors.card : ℕ) : ℝ)
def S (n : ℕ) := ((U n : ℝ) + 1) ^ (1 / 4 : ℝ)
def A (n a : ℕ) := ∑ d ∈ a.divisors.filter (fun d => U n < d), mu d
def V (n lo hi m : ℕ) :=
  ∑ a ∈ m.divisors.filter (fun a => lo < a ∧ a ≤ hi ∧ U n < m / a),
    A n a * ArithmeticFunction.vonMangoldt (m / a)
def ram (b m : ℕ) :=
  ∑ d ∈ b.divisors.filter (fun d => d ∣ m), (d : ℝ) * mu (b / d)
def schN (b X : ℕ) :=
  ∑ t ∈ (Icc 1 X).filter (fun t => Nat.Coprime t b), mu t / (t : ℝ)
def sch (C b : ℕ) := schN b (C / b)
def Harm (K : ℝ) : Prop :=
  1 ≤ K ∧ ∀ b X : ℕ, 0 < b →
    |schN b X| ≤ K * tau b ^ 2 / (((X : ℝ) + 1) ^ (1 / 4 : ℝ))
def picked (n B m : ℕ) :=
  (range (n+1)).filter (fun p =>
    Nat.Prime p ∧ P₀ n < p ∧ (p : ℝ) * ((B : ℝ) + (1 / 2 : ℝ)) < (m : ℝ))
def edge (n C p : ℕ) :=
  (Icc 1 C).filter (fun b : ℕ => (C : ℝ) / (L n)^1024 < b ∧ ¬ p ∣ b)
def wc (n C p m : ℕ) :=
  ∑ b ∈ edge n C p, mu b * sch C b / ((b : ℝ) * (p : ℝ)) * ram (b * p) m
def qwave (n C B m : ℕ) :=
  ∑ p ∈ picked n B m, ∑ b ∈ edge n C p,
    mu b * sch C b * Real.log (p : ℝ) / ((b : ℝ) * (p : ℝ)) * ram (b * p) m
def Q (n B m : ℕ) := qwave n B B m - qwave n (U n) B m
def corr (n : ℕ) (f g : ℕ → ℝ) := ∑ m ∈ range (n+1), f m * g (n-m)
def W (C m : ℕ) := ∑ d ∈ m.divisors.filter (fun d => d ≤ C), mu d
def D (n B m : ℕ) := ∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B), mu d
def AP (n q X : ℕ) (f : ℕ → ℝ) :=
  ∑ m ∈ (range (X+1)).filter (fun m => m % q = n % q), f m
def apCost (n B q : ℕ) :=
  (n : ℝ) * Nat.gcd n q / ((q : ℝ) * S n) +
    Real.sqrt (n : ℝ) * Real.sqrt (B : ℝ) + (U n : ℝ) * (B : ℝ)
def H (n B m : ℕ) := ∑ p ∈ picked n B m, Real.log (p : ℝ) / (p : ℝ)
def R (n B m : ℕ) :=
  (∑ d ∈ m.divisors.filter (fun d => U n < d ∧ d ≤ B),
     mu d * Real.log ((m / d : ℕ) : ℝ)) -
  (∑ r ∈ m.divisors.filter (fun r => r ≤ P₀ n),
     ArithmeticFunction.vonMangoldt r * D n B (m / r)) - H n B m * D n B m
def ind (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

end B12P
