import Conjectures.TriangleLogSaving.Hd01.Supply

-- Complete
section
namespace HD01

theorem complete : (open scoped Classical in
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
let Eset := Finset ((ℕ × ℕ) × (ℕ × ℕ))
let eqCount := fun (U V : Eset) (f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ) =>
 ∀ t ∈ J, (U.filter fun e => f e = t).card = (V.filter fun e => f e = t).card
let val := fun B : Eset => ∑ e ∈ B, c e.1.1 * c e.1.2
∃ U V : Eset,
 U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
 eqCount U V (fun e => e.2.1) ∧ eqCount U V (fun e => e.2.2) ∧
 eqCount U V (fun e => e.1.1) ∧ eqCount U V (fun e => e.1.2) ∧
 δ*n/L^2 ≤ |val U - val V|) := by
  obtain ⟨δ,hδ,h⟩ := Out.produce
  refine ⟨δ,hδ,?_⟩
  intro N
  obtain ⟨n,hn,hpar,U,V,hu,hv,hd,hp,hq,ha,hb,hr⟩ := h N
  exact ⟨n,hn,hpar,U,V,hu,hv,hd,fun t _ => hp t,fun t _ => hq t,
    fun t _ => ha t,fun t _ => hb t,hr⟩

end HD01
end
