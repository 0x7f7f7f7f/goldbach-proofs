import Mathlib
import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.EarlyWindowQ42

theorem Conjectures.EdgePublic.TothEarlyWindowSharpCovariance : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ C c c0 : ℝ, ∃ N : ℕ,
 0 < C ∧ 0 < c ∧ 0 < c0 ∧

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

let bl := fun (f : (ℕ → ℝ) → ℝ) =>
 (∀ x, |f x| ≤ 1) ∧ ∀ x y (a : ℝ), (∀ i, |x i - y i| ≤ a) → |f x - f y| ≤ a

∀ (l : ℕ) (a t : ℝ), N ≤ l → b ≤ a → a ≤ t → t ≤ M →
let u := (d:ℝ)*V l*(t-a)
u ≤ c0*(Z (V l))^(χ/3) →
let cov := fun g : (ℕ → ℝ) → ℝ =>
 avg l a (fun σ => g (ranks l σ)*avg l (t-a) (fun τ => g (ranks l (τ*σ))))-
 avg l a (fun σ => g (ranks l σ))*avg l t (fun σ => g (ranks l σ))
(∀ g, bl g → cov g ≤ C/(1+u)^2) ∧
(∃ g, bl g ∧ c/(1+u)^2 ≤ cov g))) := by
  exact Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.EarlyWindowQ42.early_window_sharp_covariance_Q42
