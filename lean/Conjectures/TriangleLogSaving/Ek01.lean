import Conjectures.TriangleLogSaving.Ek01.Counter

theorem Conjectures.TriangleLogSaving.Ek01 : (open scoped Classical in
∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧
let good := fun n : ℕ =>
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
 ∃ R : Finset (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))), δ*n/L^2 ≤ (R.card:ℝ) ∧
  (∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j) ∧
  ∀ r ∈ R, (∀ i, r i ∈ E) ∧
  (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
  (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
  |w (r 0)| = 1 ∧ w (r 1) = 0 ∧ w (r 2) = 0 ∧ w (r 3) = 0 ∧
  ∀ i, w (r i) = if n^11 < (r i).2.2^16 then -Real.sign (c (r i).1.2) else 0
∃ X₀ : ℕ, 4 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
 ∃ H : Finset ℕ, H ⊆ Finset.Ico X (2*X) ∧ (∀ n ∈ H, Even n ∧ good n) ∧ η*X ≤ (H.card:ℝ)) := by
  exact EK01.positive_density
