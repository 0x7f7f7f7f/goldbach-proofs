import Mathlib

namespace Dg03

noncomputable section

def L (N : ℕ) : ℕ := Nat.log 2 N
def R (N : ℕ) : ℕ := Nat.log 2 (L N)
def K (N : ℕ) : ℕ := Nat.log 2 (R N)

def I (N : ℕ) : Finset ℤ := Finset.Icc 1 (N : ℤ)

def rough (N x : ℕ) : Prop :=
  ∀ p ∈ Finset.Icc 2 N, Nat.Prime p → p^3 ≤ N → ¬ p ∣ x

def Flat (N : ℕ) (ν : ℤ → ℝ) : Prop :=
  (∀ x : ℤ, 0 ≤ ν x ∧ ν x ≤ (L N : ℝ)^3) ∧
  ∀ B : Finset ℤ, B.card ≤ R N ^ 4 →
    (∀ b ∈ B, |b| ≤ 4 * (N : ℤ)) →
    (∀ b ∈ B, ∀ c ∈ B, b - c ≠ (N : ℤ)) →
    ∀ a : ℤ, ∀ n : ℕ, n ≤ N →
      |(∑ x ∈ Finset.Ico a (a + n), ∏ b ∈ B, ν (x + b)) - (n : ℝ)| ≤
        (N : ℝ) / (L N : ℝ) ^ (R N ^ 5)

end
end Dg03
