import Mathlib
import Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30

theorem Conjectures.EdgePublic.TothIntermediateArcExclusion : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C A δ : ℝ, 0 < C ∧ 0 < A ∧ 0 < δ ∧ δ < 1/4 ∧
 ∀ β : ℝ, b ≤ β → β ≤ M →

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

let Z := fun t : ℝ => Real.log (Real.exp 1+t)/Real.log (Real.log (Real.exp (Real.exp 1)+t))
let χ := ((d:ℝ)-2)/(2*((d:ℝ)+2))
let Φ := fun t : ℝ => (Z t)^(2-(d:ℝ))

∀ (l n m : ℕ), 1 ≤ n → n ≤ m → m ≤ V l →
let u := Φ n+(m:ℝ)/V l
u < δ → ∀ x y : X l,
 avg l β (fun σ => if ∃ k : ℕ, n ≤ k ∧ k ≤ m ∧ Nat.iterate (σ : X l → X l) k x = y ∧
   (∀ j : ℕ, 0 < j → j < k → Nat.iterate (σ : X l → X l) j x ≠ y)
  then (1:ℝ) else 0) ≤ C*(Real.log (Real.log (1/u)))^A/Real.log (1/u))) := by
  intro d hd
  exact Conjectures.EdgePublic.TothIntermediateArcExclusion.IntermediateArcQ30.avg_firstHit_uniform_Q30 hd
