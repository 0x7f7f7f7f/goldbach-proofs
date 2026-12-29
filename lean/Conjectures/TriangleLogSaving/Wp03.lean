import Conjectures.TriangleLogSaving.Wp03.One
import Conjectures.TriangleLogSaving.Wp03.Four
import Conjectures.TriangleLogSaving.Wp03.Mean
import Conjectures.TriangleLogSaving.Wp03.Two
import Conjectures.TriangleLogSaving.Wp03.Rows

theorem Conjectures.TriangleLogSaving.Wp03 : (open scoped Classical in
open MeasureTheory in
RiemannHypothesis →
let mult := fun y : ℝ => analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
let complete := fun (Γ : Finset ℝ) (T : ℝ) =>
  ∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < mult y
let F := fun (Γ : Finset ℝ) (a : ℝ) =>
 ∑ y ∈ Γ, ∑ z ∈ Γ, (mult y : ℝ) * mult z * (4/(4+(y-z)^2)) * Real.cos (a*(y-z))
let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - 1
let A := fun m j : ℕ =>
 let N : ℕ := 2^m
 let h : ℕ := 2^(m-j)
 (∑ x ∈ Finset.Ico 1 N, (∑ n ∈ Finset.Ioc (x-h) x, z n)^2) / ((N:ℝ)*h)
let cut := fun (X : ℝ) (j : ℕ) =>
 (Real.log X)^(2/3:ℝ) ≤ (j:ℝ)*Real.log 2 ∧ (j:ℝ)*Real.log 2 < Real.log X
let J := fun X : ℝ => (Finset.range (⌊Real.logb 2 X⌋₊+1)).filter (cut X)
let psi := fun y : ℝ => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n
let bound1 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
 ∃ Γ : Finset ℝ, complete Γ X ∧
 (∑ j ∈ J X, F (Γ.filter fun y => y ≤ (2:ℝ)^j) (Real.log X) / (2:ℝ)^j) ≤ C*(Real.log X)^2
let bound2 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 4 ≤ m →
 (∑ j ∈ Finset.range (m+1), A m j) ≤ C*(Real.log ((2:ℝ)^m))^2
let bound3 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 10 ≤ X →
 let H := X*Real.exp (-(Real.log X)^(2/3:ℝ))
 let g := fun (h x : ℝ) => (psi (x+h)-psi x-h)^2
 let V := fun h : ℝ => (∫ x in Set.Icc X (2*X), g h x)/h^2
 (∀ h ∈ Set.Icc 1 H, IntegrableOn (g h) (Set.Icc X (2*X))) ∧
 IntegrableOn V (Set.Icc 1 H) ∧ (∫ h in Set.Icc 1 H, V h) ≤ C*X*(Real.log X)^2
let bound4 : Prop := ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
 ∃ Γ : Finset ℝ, complete Γ (4*X^2) ∧
 let V := fun t : ℝ => F (Γ.filter fun y => y ≤ t) (Real.log X)
 let M := (Finset.range (⌊Real.logb 2 (2*X^2)⌋₊+1)).filter fun j : ℕ => (2:ℝ)^j ≤ 2*X^2
 (∀ j ∈ M, IntegrableOn (fun t => V t / t^2) (Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)))) ∧
 (∑ j ∈ M, (V ((2:ℝ)^j)/(2:ℝ)^j +
  (∫ t in Set.Icc ((2:ℝ)^j) ((2:ℝ)^(j+1)), V t/t^2))) ≤ C*(Real.log X)^2
(bound1 ↔ bound2) ∧ (bound2 ↔ bound3) ∧ (bound3 ↔ bound4)) := by
  intro hrh mult complete F z A cut J psi bound1 bound2 bound3 bound4
  have hJ : J = WTot.J := by
    funext X
    ext j
    simp only [J, WTot.J, Finset.mem_filter]
    rfl
  have hb : bound1 = WTot.B1 := by
    unfold bound1 WTot.B1
    rw [hJ]
    rfl
  rw [hb]
  have a := WTot.four hrh
  have b (h : WTot.B4) := WTot.mean hrh h (WTot.score hrh h)
  have c (h : WTot.B3) := WTot.two hrh (WTot.rows hrh h)
  have d := WTot.one hrh
  exact ⟨⟨fun h => c (b (a h)), d⟩, ⟨fun h => b (a (d h)), c⟩, ⟨fun h => a (d (c h)), b⟩⟩
