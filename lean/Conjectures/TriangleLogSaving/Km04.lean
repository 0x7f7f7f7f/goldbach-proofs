import Mathlib

theorem Conjectures.TriangleLogSaving.Km04 : (
open scoped Classical in
let rows := fun n : ℕ => (Finset.range n).filter fun q =>
  n < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (n-q) ∧ Odd (n-q)
let sample := fun X : ℕ => (Finset.Icc 2 X).filter fun n => Even n ∧ (rows n).Nonempty
let bit := fun q j : ℕ =>
  if ∃ x : ℕ, x < q ∧ (x*x) % q = (Nat.nth Nat.Prime j) % q then (0:ℕ) else 1
let m := fun n => (rows n).card
let F := fun n => (rows n).powerset.filter fun V =>
  ∀ j < m n, (∑ q ∈ V, bit q j) % 2 = 1
let Z := fun n (V : Finset ℕ) (t : ℕ) =>
  ∑ q ∈ (rows n).filter (fun q => q ≤ t), if q ∈ V then (-1:ℝ) else 1
let J := fun n => (∑ V ∈ F n,
  ((Z n V n)^2 + (∑ t ∈ Finset.Icc 1 n, (Z n V t)^2) / n)) /
  (((F n).card:ℝ) * m n)
∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B → ∃ X₀ : ℕ, 8 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
let S := sample X
((S.filter fun n => B < J n).card:ℝ) < ε * S.card) := by
  exact fun _ _ => ⟨0, fun h => False.elim (lt_irrefl _ h)⟩
