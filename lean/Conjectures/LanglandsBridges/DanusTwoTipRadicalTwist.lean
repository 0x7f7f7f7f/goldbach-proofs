import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusTwoTipRadicalTwist : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] (a b : R), a ≠ 0 → b ≠ 0 →
      let U := fun x y z : R => (!![1,x,z; 0,1,y; 0,0,1] : Matrix (Fin 3) (Fin 3) R)
      let H := fun p q r : R => U (a*p) (b*q) (a*b*r)
      (∀ p q r s t u, H p q r * H s t u = H (p+s) (q+t) (r+u+p*t)) ∧
      (∀ x y z, ((a ∣ x ∧ b ∣ y ∧ a*b ∣ z) ↔
        (∃! v : R × R × R, H v.1 v.2.1 v.2.2 = U x y z))) ∧
      (∀ c : R, ((∃ p q, H p 0 0 * H 0 q 0 = U 0 0 c * H 0 q 0 * H p 0 0) ↔ (a*b ∣ c)))) := by
  classical
  intro R _ _ a b ha hb
  dsimp only
  let U : R → R → R → Matrix (Fin 3) (Fin 3) R := fun x y z => !![1,x,z; 0,1,y; 0,0,1]
  let H : R → R → R → Matrix (Fin 3) (Fin 3) R := fun p q r => U (a*p) (b*q) (a*b*r)
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro p q r s t u
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · intro x y z
    constructor
    · rintro ⟨⟨p, rfl⟩, ⟨q, rfl⟩, ⟨r, rfl⟩⟩
      refine ⟨(p, q, r), rfl, ?_⟩
      rintro ⟨p', q', r'⟩ hEq
      have h01 : a * p' = a * p := by
        have e := congr_fun (congr_fun hEq 0) 1
        simpa [H, U] using e
      have h12 : b * q' = b * q := by
        have e := congr_fun (congr_fun hEq 1) 2
        simpa [H, U] using e
      have h02 : a * b * r' = a * b * r := by
        have e := congr_fun (congr_fun hEq 0) 2
        simpa [H, U] using e
      exact Prod.ext (mul_left_cancel₀ ha h01)
        (Prod.ext (mul_left_cancel₀ hb h12) (mul_left_cancel₀ hab h02))
    · rintro ⟨⟨p, q, r⟩, hEq, _⟩
      have h01 : a * p = x := by
        have e := congr_fun (congr_fun hEq 0) 1
        simpa [H, U] using e
      have h12 : b * q = y := by
        have e := congr_fun (congr_fun hEq 1) 2
        simpa [H, U] using e
      have h02 : a * b * r = z := by
        have e := congr_fun (congr_fun hEq 0) 2
        simpa [H, U] using e
      exact ⟨⟨p, h01.symm⟩, ⟨q, h12.symm⟩, ⟨r, h02.symm⟩⟩
  · intro c
    constructor
    · rintro ⟨p, q, hEq⟩
      have h02 := congr_fun (congr_fun hEq 0) 2
      simp [H, U, Matrix.mul_apply, Fin.sum_univ_three] at h02
      refine ⟨p * q, ?_⟩
      rw [← h02]
      ring
    · rintro ⟨k, rfl⟩
      refine ⟨1, k, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
