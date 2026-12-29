import Conjectures.TriangleLogSaving.Hd03.Complete

theorem Conjectures.TriangleLogSaving.Hd03 : (open scoped Classical in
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
let Eset := Finset ((ℕ × ℕ) × (ℕ × ℕ))
let score := fun B : Eset => ∑ e ∈ B, mass e * (c e.1.1 * c e.1.2)
let left := fun (B : Eset) (p d : ℕ) => (B.filter fun e => e.2.1 = p ∧ d ∣ e.1.1).card
let right := fun (B : Eset) (q d : ℕ) => (B.filter fun e => e.2.2 = q ∧ d ∣ e.1.2).card
∃ U V : Eset, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ δ*n ≤ |score U - score V| ∧
 ∀ d ∈ J, d^16 ≤ n → ∀ t ∈ J, left U t d = left V t d ∧ right U t d = right V t d) := by
  exact HD03.Out.complete HD03.Graph.supply
