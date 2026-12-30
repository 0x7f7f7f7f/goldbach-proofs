import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

theorem Conjectures.LanglandsBridges.DanusLeviLossMonotone : (by
  classical
  exact
    ∀ (g x y : Fin 6 → ℤ) (m n : ℤ),
      let C := fun (z : Fin 6 → ℤ) => ![2*z 0-z 1-z 2-z 4,2*z 1-z 0,
        2*z 2-z 0-z 3,2*z 3-z 2,2*z 4-z 0-z 5,2*z 5-z 4]
      let ok := fun (z : Fin 6 → ℤ) (t : ℤ) =>
        (∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ 1 ∧
         C z = g + ![0,0,0,-a,0,t-b])
      m ≤ n → ok x m → ok y n → ∀ i, x i ≤ y i) := by
  classical
  intro g x y m n C ok h hx hy i
  obtain ⟨a,b,ha,hb,hab,hx⟩ := hx
  obtain ⟨c,d,hc,hd,hcd,hy⟩ := hy
  have eq := congrArg₂ (fun u v : Fin 6 → ℤ => u - v) hy hx
  have e0 := congrFun eq 0
  have e1 := congrFun eq 1
  have e2 := congrFun eq 2
  have e3 := congrFun eq 3
  have e4 := congrFun eq 4
  have e5 := congrFun eq 5
  simp [C] at e0 e1 e2 e3 e4 e5
  have e : 3*(y 3-x 3) = 4*(a-c)+2*(n-m+b-d) := by linarith
  have hh : 0 ≤ 2*(a-c)+(n-m+b-d) ∧ 0 ≤ (a-c)+2*(n-m+b-d) := by
    clear e0 e1 e2 e3 e4 e5
    omega
  obtain ⟨h1,h2⟩ := hh
  fin_cases i <;> simp <;> linarith only [e0,e1,e2,e3,e4,e5,h1,h2]
