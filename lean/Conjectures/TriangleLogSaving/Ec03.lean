import Conjectures.TriangleLogSaving.Ec03.Complete

theorem Conjectures.TriangleLogSaving.Ec03 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
let F := E.filter fun e => |c e.1.1| = 1 ∧ |c e.1.2| = 1
∀ u v : ℕ → ℝ,
 δ*n ≤ ∑ e ∈ F, mass e * |c e.1.1 * c e.1.2 - u e.2.1 - v e.2.2|) := by
  exact EC03.complete
