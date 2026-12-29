import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Counter

theorem Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df : ¬ (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
4 ∣ n →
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
let ok := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 (∀ i, r i ∈ E) ∧
 (r 0).2.1 = (r 1).2.1 ∧ (r 2).2.1 = (r 3).2.1 ∧ (r 0).2.1 ≠ (r 2).2.1 ∧
 (r 0).2.2 = (r 2).2.2 ∧ (r 1).2.2 = (r 3).2.2 ∧ (r 0).2.2 ≠ (r 1).2.2 ∧
 (∀ i, Odd (r i).1.1 ∧ Odd (r i).1.2) ∧
 c (r 0).1.1 = -1 ∧ c (r 1).1.1 = -1 ∧ c (r 2).1.1 = 0 ∧ c (r 3).1.1 = 0 ∧
 c (r 0).1.2 = -1 ∧ c (r 2).1.2 = -1 ∧ c (r 1).1.2 = 0 ∧ c (r 3).1.2 = 0
let det := fun r : (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))) =>
 ((r 0).1.1:ℤ)*(r 3).1.1*(r 1).1.2*(r 2).1.2 -
 ((r 0).1.2:ℤ)*(r 1).1.1*(r 2).1.1*(r 3).1.2
∀ R : Finset (Fin 4 → ((ℕ × ℕ) × (ℕ × ℕ))), (∀ r ∈ R, ∀ s ∈ R, r ≠ s → ∀ i j, r i ≠ s j) →
 (∀ r ∈ R, ok r ∧ det r = 0) →
 (R.card:ℝ) ≤ ε*n/L^2) := by
  intro bound
  obtain ⟨c,hc,h⟩ := EG02.unbounded
  obtain ⟨N,_,hN⟩ := bound c hc
  obtain ⟨n,hn,he,h4,R,hd,hv,hs⟩ := h N
  exact hs.not_ge (hN n hn he h4 R hd hv)
