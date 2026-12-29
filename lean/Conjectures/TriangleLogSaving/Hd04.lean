import Conjectures.TriangleLogSaving.Hd04.Complete

theorem Conjectures.TriangleLogSaving.Hd04 : (open scoped Classical in
∀ β : ℝ, 0 < β → β < 1/8 →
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
∃ x : (ℕ × ℕ) × (ℕ × ℕ) → ℝ, (∀ e ∈ E, |x e| ≤ mass e) ∧
 (∀ t ∈ J, (∑ e ∈ E.filter (fun e => e.2.1 = t), x e) = 0 ∧
  (∑ e ∈ E.filter (fun e => e.2.2 = t), x e) = 0) ∧
 (∀ d ∈ J, ∀ f ∈ J, d^16 ≤ n → f^16 ≤ n → ((d*f:ℕ):ℝ) ≤ (n:ℝ)^β →
  (∑ e ∈ E.filter (fun e => d ∣ e.1.1 ∧ f ∣ e.1.2), x e) = 0) ∧
 δ*n ≤ |∑ e ∈ E, c e.1.1 * c e.1.2 * x e|) := by
  exact HD04.complete
