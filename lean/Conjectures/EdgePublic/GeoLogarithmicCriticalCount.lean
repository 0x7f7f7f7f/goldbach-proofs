import Conjectures.EdgePublic.GeoLogarithmicCriticalCount.DensityMain

theorem Conjectures.EdgePublic.GeoLogarithmicCriticalCount : (by
  classical
  exact (∀ d : ℕ, 2 ≤ d → let s := (d:ℝ)

let X := Fin (d+1) → ℝ
let sphere := fun x : X => ∑ i, (x i)^2 = 1
let chord := fun x y : X => Real.sqrt (∑ i, (x i-y i)^2)
let kernel := fun r : ℝ =>
 if 0 < s then r^(-s) else if s = 0 then -Real.log r else -(r^(-s))
let h := fun N : ℕ => (N:ℝ)^(-(1:ℝ)/d)
let admissible := fun (N : ℕ) (x : Fin N → X) =>
 (∀ i, sphere (x i)) ∧ (0 ≤ s → Function.Injective x)
let cost := fun (N : ℕ) (x : Fin N → X) =>
 ∑ i, ∑ j, if i = j then (0:ℝ) else kernel (chord (x i) (x j))
let best := fun (N : ℕ) (x : Fin N → X) =>
 admissible N x ∧ ∀ y, admissible N y → cost N x ≤ cost N y

let A := fun r : ℝ => ∫ t in (0:ℝ)..r, t^(d-1)*(1-t^2/4)^(((d:ℝ)-2)/2)
let cnt := fun (N : ℕ) (x : Fin N → X) z r (closed : Bool) =>
 ((Finset.univ.filter (fun i => if closed then chord z (x i) ≤ r else chord z (x i) < r)).card:ℝ)
let expected := fun (N : ℕ) (r : ℝ) => (N:ℝ)*A r/A 2
∃ c C : ℝ, 0 < c ∧ 0 < C ∧ 
∀ (N : ℕ), 2 ≤ N → ∀ x, best N x →
(
(∀ i j, i ≠ j → c*h N ≤ chord (x i) (x j)) ∧
(∀ z, sphere z → ∃ i, chord z (x i) ≤ C*h N)
) ∧
∀ z r closed, sphere z → h N ≤ r → r ≤ 2 →
 |cnt N x z r closed-expected N r| ≤ C*expected N r/Real.log (2+r/h N))) := by
  exact GeoLogCrit.main_theorem
