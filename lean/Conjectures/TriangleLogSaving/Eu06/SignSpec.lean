import Conjectures.TriangleLogSaving.Eu06.Common

open Finset Real
open scoped Classical
noncomputable section
namespace EU6

def wt (n a : ℕ) : ℝ := -(∑ i ∈ (Icc 1 a).filter (fun i => i ∣ a ∧ i^16 ≤ n),
  (ArithmeticFunction.moebius i : ℝ))

def Signs : Prop :=
  ∀ d : ℕ, ∃ (Q M : ℕ) (C : Color d → ℕ) (u : Fin d → ℕ),
    2 ≤ Q ∧ Even Q ∧ 2 ≤ M ∧ (∀ i, 0 < C i) ∧
    (∀ i j, i ≠ j → 4*C i < C j ∨ 4*C j < C i) ∧
    (∀ j, Odd (u j) ∧ M^16 ≤ u j ∧ u j ≤ 3*M^16) ∧
    ∀ᶠ Y : ℕ in Filter.atTop, ∀ (n t h r : ℕ) (i : Color d) (j : Fin d),
      2*Y^2000 ≤ n → n ≤ 4*Y^2000 →
      t.Prime → C i * Y^125 < t → t ≤ 2*C i * Y^125 →
      0 < h → h ≤ Y^7 → Nat.Coprime Q h → r.Prime → Y^400 < r →
      wt (u j*n) (u j*t*h*r) = if i j then 1 else -1

end EU6
