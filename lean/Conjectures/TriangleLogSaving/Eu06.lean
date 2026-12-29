import Mathlib
import Conjectures.TriangleLogSaving.Eu06.Solve
import Conjectures.TriangleLogSaving.Eu06.Products
import Conjectures.TriangleLogSaving.Eu06.Mix
import Conjectures.TriangleLogSaving.Eu06.Flow
import Conjectures.TriangleLogSaving.Eu06.Signs
import Conjectures.TriangleLogSaving.Eu06.Bounds

theorem Conjectures.TriangleLogSaving.Eu06 : (open scoped Classical in
∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max 4 N, Even n ∧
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
let pair := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧ bal U V ∧
 ∀ e ∈ U ∪ V, |c e.1.1| = 1 ∧ |c e.1.2| = 1
let flip := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 pair U V ∧ (∀ e ∈ U, w e = 1) ∧ (∀ e ∈ V, w e = -1)
let sig := fun u : ℕ => (Finset.Icc 1 n).filter fun d => d^16 ≤ n ∧ d ∣ u
let sr := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.1, sig e.1.1)
let sc := fun e : ((ℕ × ℕ) × (ℕ × ℕ)) => (e.2.2, sig e.1.2)
let full := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) =>
 ∀ t : ℕ × Finset ℕ, ((U.filter fun e => sr e = t).card = (V.filter fun e => sr e = t).card) ∧
  ((U.filter fun e => sc e = t).card = (V.filter fun e => sc e = t).card)
let odd := fun U V : Finset ((ℕ × ℕ) × (ℕ × ℕ)) => ∀ e ∈ U ∪ V, Odd e.1.1 ∧ Odd e.1.2
∃ U V, flip U V ∧ odd U V ∧ full U V ∧ δ*n/L^2 ≤ (U.card:ℝ)) := by
  obtain ⟨δ,hd,hh⟩ := EU6.Final.solve EU6.supply EU6.mixing EU6.flow EU6.signs EU6.bounds
  refine ⟨δ,hd,fun N => ?_⟩
  obtain ⟨n,hn,he,U,V,⟨hflip,hodd,hfull⟩,hcard⟩ := hh N
  exact ⟨n,hn,he,U,V,hflip,hodd,hfull,hcard⟩
