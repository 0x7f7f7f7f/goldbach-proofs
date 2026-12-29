import Conjectures.TriangleLogSaving.Eu06.Common

open Finset Real
open scoped Classical
noncomputable section
namespace EU6

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

def edges (n : ℕ) : Finset Edge :=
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
E

def Bounds : Prop :=
  ∀ M : ℕ, 2 ≤ M → ∀ᶠ Y : ℕ in Filter.atTop,
    ∀ n a b p q : ℕ, n ≤ 12*M^16*Y^2000 →
    a*p+b*q=n → Y^2000 ≤ a*p → Y^2000 ≤ b*q →
    p.Prime → Y^1456 < p → p ≤ Y^1460 →
    q.Prime → Y^1376 < q → q ≤ Y^1380 →
    ((a,b),(p,q)) ∈ edges n

end EU6
