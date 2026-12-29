import Conjectures.TriangleLogSaving.Ek04.Complete

theorem Conjectures.TriangleLogSaving.Ek04 : (open scoped Classical in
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
let w := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => c e.1.1 * c e.1.2
let row := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, c e.1.1)
let col := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, c e.1.2)
let bal := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × ℝ, ((U.filter fun e => row e = t).card = (V.filter fun e => row e = t).card) ∧
  ((U.filter fun e => col e = t).card = (V.filter fun e => col e = t).card)
∃ U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)), U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
 δ*n/L^2 ≤ (U.card:ℝ) ∧
 (∀ e ∈ U ∪ V, |c e.1.1| = 1 ∧ |c e.1.2| = 1) ∧
 (∀ e ∈ U, w e = 1) ∧ (∀ e ∈ V, w e = -1)) := by
  exact EK04.complete
