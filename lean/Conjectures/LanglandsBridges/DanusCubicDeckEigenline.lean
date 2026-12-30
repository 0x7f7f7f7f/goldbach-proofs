import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic

theorem Conjectures.LanglandsBridges.DanusCubicDeckEigenline : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (S : Module.End k V) (a b : k), a^3 = 1 → b^3 = 1 → S^3 = 1 →
      let L := {x : Fin 3 → V // (∀ i, x (i+1) = a • x i) ∧
        (∀ i, S (x (i+1)) = b • x i)}
      let E := {v : V // S v = (b/a) • v}
      ∃ e : L ≃ E, (∀ x, (e x).val = x.val 0) ∧
        (∀ v i, (e.symm v).val i = a^i.val • v.val)) := by
  intro k V _ _ _ _ S a b ha hb hS L E
  have hn : a ≠ 0 := by intro h; simp [h] at ha
  have good (x : L) : S (x.val 0) = (b/a) • x.val 0 := by
    have h := x.property.2 0
    rw [x.property.1,map_smul] at h
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hn]
  let F (v : E) := fun i : Fin 3 => a^i.val • v.val
  have step (v : E) (i : Fin 3) : F v (i+1) = a • F v i := by
    dsimp only [F]
    rw [smul_smul]
    fin_cases i
    · exact congrArg (fun t : k => t • v.val) (show a^1 = a*a^0 by simp)
    · exact congrArg (fun t : k => t • v.val) (show a^2 = a*a^1 by rw [pow_succ'])
    · change a^0 • v.val = (a * a^2) • v.val
      rw [← pow_succ',ha,pow_zero]
  have act (v : E) (i : Fin 3) : S (F v (i+1)) = b • F v i := by
    rw [step]
    dsimp only [F]
    rw [map_smul,map_smul,v.property,smul_comm (a^i.val),smul_smul,mul_div_cancel₀ _ hn]
  refine ⟨{ toFun := fun x => ⟨x.val 0,good x⟩
            invFun := fun v => ⟨F v,step v,act v⟩
            left_inv := ?_
            right_inv := ?_ },fun _ => rfl,fun _ _ => rfl⟩
  · intro x
    apply Subtype.ext
    funext i
    change a^i.val • x.val 0 = x.val i
    fin_cases i
    · exact show a^0 • x.val 0 = x.val 0 by simp
    · exact show a^1 • x.val 0 = x.val (0+1) by rw [pow_one,x.property.1]
    · change a^2 • x.val 0 = x.val (0+1+1)
      rw [x.property.1,x.property.1,smul_smul,pow_two]
  · intro v
    exact Subtype.ext (show a^0 • v.val = v.val by simp)
