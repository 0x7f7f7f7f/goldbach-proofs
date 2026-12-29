import Conjectures.TriangleLogSaving.Wp02.Forward
import Conjectures.TriangleLogSaving.Wp02.Gather
import Conjectures.TriangleLogSaving.Wp02.Back

theorem Conjectures.TriangleLogSaving.Wp02 : (open scoped Classical in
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
let B := fun X u : ℝ => Real.log X / u^2 + Real.sqrt (Real.log X / u)
((∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 16 ≤ X →
  ∃ Γ : Finset ℝ, complete Γ X ∧ ∀ u : ℝ, 1 ≤ u →
  (((J X).filter fun j : ℕ => u*Real.log X <
    F (Γ.filter fun y => y ≤ (2:ℝ)^j) (Real.log X) / (2:ℝ)^j).card:ℝ) ≤ C*B X u) ↔
 (∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 4 ≤ m → ∀ u : ℝ, 1 ≤ u →
  let X := (2:ℝ)^m
  (((Finset.range m).filter fun j : ℕ => cut X j ∧ u*Real.log X < A m j).card:ℝ) ≤ C*B X u))) := by
  intro hrh mult complete F z A cut J B
  have hJ : J = WLo.J := by
    funext X
    ext j
    simp only [J, WLo.J, Finset.mem_filter]
    rfl
  rw [hJ]
  have h : WLo.ZBound ↔ WLo.ABound :=
    ⟨WLo.forward hrh, fun h => WLo.backward hrh h WLo.closeScale WLo.gather⟩
  convert h using 1
  all_goals
    simp only [WLo.ZBound, WLo.ABound, WLo.cut, WLo.A, WLo.z, WLo.F, WLo.mult, WLo.B,
      WLo.complete, mult, complete, F, z, A, B, cut]
    congr! 25
  have filters (p : ℕ → Prop) (d e : DecidablePred p) :
      @Finset.filter ℕ p d = @Finset.filter ℕ p e := by
    rw [Subsingleton.elim d e]
  exact filters _ _ _
