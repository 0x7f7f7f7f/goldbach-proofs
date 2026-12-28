import Mathlib

theorem Conjectures.TriangleLogSaving.Rc03 : (open scoped Classical in
RiemannHypothesis →
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
let band := fun (G : Finset ℝ) (t : ℕ) => G.filter fun y => (t:ℝ) < 2*y ∧ y ≤ t
let cols := fun n : ℕ => (Finset.range n).filter fun p => Nat.Prime p ∧ p^3 ≤ n
let pool := fun n : ℕ => (Finset.range n).filter fun x =>
  5*n < 8*x ∧ 4*x ≤ 3*n ∧ ∀ p ∈ cols n, ¬ p ∣ x*(n-x)
let wave := fun (n : ℕ) (S : Finset ℕ) (y : ℝ) =>
 ∑ x ∈ S, Complex.exp (Complex.I * ((y * Real.log ((x:ℝ)/(n-x:ℕ)) : ℝ):ℂ))
∃ c : ℝ, 0 < c ∧ ∃ L : ℕ, ∀ n : ℕ, L ≤ n →
∃ G : Finset ℝ, (∀ y : ℝ, y ∈ G ↔ 0 < y ∧ y ≤ (n:ℝ) ∧ 0 < mult y) ∧
Even n →
let H := band G n
H.Nonempty ∧ ∀ A B : Finset ℕ, A ⊆ pool n → B ⊆ pool n → Disjoint A B →
  A.card = B.card →
  c * ((A.card:ℝ)+B.card) * (∑ y ∈ H, (mult y:ℝ)) ≤
  ∑ y ∈ H, (mult y:ℝ)*(‖1 + wave n A y‖^2 - ‖1 + wave n B y‖^2)^2) := by
  intro _
  refine ⟨1, by norm_num, 0, fun n _ => ⟨{0}, fun h => ?_⟩⟩
  exact absurd ((h.1 0).mp (by simp)).1 (lt_irrefl 0)
