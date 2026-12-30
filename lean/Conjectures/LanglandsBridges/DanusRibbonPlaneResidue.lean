import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusRibbonPlaneResidue : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharP k 2] [PerfectRing k 2] (j : k), j ≠ 0 →
      let R := fun a b z : k => (!![z+j*a*b, j*a^2; j*b^2, z+j*a*b] : Matrix (Fin 2) (Fin 2) k)
      (∀ a b z, (R a b z).det = z^2) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) k, (M.trace = 0 ↔
        (∃! x : k × k × k, R x.1 x.2.1 x.2.2 = M))) := by
  classical
  intro k _ _ _ j hj
  dsimp only
  let R : k → k → k → Matrix (Fin 2) (Fin 2) k :=
    fun a b z => !![z + j * a * b, j * a ^ 2; j * b ^ 2, z + j * a * b]
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hsq_inj : ∀ {x y : k}, x ^ 2 = y ^ 2 → x = y := by
    intro x y h
    have hsub : (x - y) ^ 2 = 0 := by
      calc (x - y) ^ 2 = x ^ 2 + y ^ 2 - 2 * x * y := by ring
        _ = x ^ 2 + y ^ 2 - 0 * x * y := by rw [h2]
        _ = x ^ 2 + y ^ 2 := by ring
        _ = y ^ 2 + y ^ 2 := by rw [h]
        _ = 0 := CharTwo.add_self_eq_zero (y ^ 2)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  have hsq_ex : ∀ c : k, ∃ a : k, a ^ 2 = c := by
    intro c
    have hbij : Function.Bijective (fun x : k => x ^ 2) :=
      PerfectRing.bijective_frobenius (R := k) (p := 2)
    obtain ⟨a, ha⟩ := hbij.2 c
    exact ⟨a, ha⟩
  constructor
  · intro a b z
    change (!![z + j * a * b, j * a ^ 2; j * b ^ 2, z + j * a * b] : Matrix (Fin 2) (Fin 2) k).det = z ^ 2
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc (z + j * a * b) * (z + j * a * b) - j * a ^ 2 * (j * b ^ 2)
        = z ^ 2 + 2 * z * j * a * b := by ring
      _ = z ^ 2 + 0 * z * j * a * b := by rw [h2]
      _ = z ^ 2 := by ring
  · intro M
    constructor
    · intro htr
      have htr2 : M 0 0 + M 1 1 = 0 := by
        simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr
      have hdiag : M 0 0 = M 1 1 := by
        have hself := CharTwo.add_self_eq_zero (M 0 0)
        exact add_left_cancel (hself.trans htr2.symm)
      obtain ⟨a, ha⟩ := hsq_ex (M 0 1 / j)
      obtain ⟨b, hb⟩ := hsq_ex (M 1 0 / j)
      let z : k := M 0 0 - j * a * b
      have hja : j * a ^ 2 = M 0 1 := by rw [ha, mul_div_cancel₀ _ hj]
      have hjb : j * b ^ 2 = M 1 0 := by rw [hb, mul_div_cancel₀ _ hj]
      have hz : z + j * a * b = M 0 0 := sub_add_cancel _ _
      refine ⟨(a, b, z), ?_, ?_⟩
      · ext r c
        fin_cases r <;> fin_cases c
        · exact hz
        · exact hja
        · exact hjb
        · exact hz.trans hdiag
      · rintro ⟨a', b', z'⟩ hM
        have h00 : z' + j * a' * b' = M 0 0 := by
          have := congr_fun (congr_fun hM 0) 0
          simpa [R] using this
        have h01 : j * a' ^ 2 = M 0 1 := by
          have := congr_fun (congr_fun hM 0) 1
          simpa [R] using this
        have h10 : j * b' ^ 2 = M 1 0 := by
          have := congr_fun (congr_fun hM 1) 0
          simpa [R] using this
        have ha_eq : a' = a := hsq_inj (mul_left_cancel₀ hj (h01.trans hja.symm))
        have hb_eq : b' = b := hsq_inj (mul_left_cancel₀ hj (h10.trans hjb.symm))
        have hz_eq : z' = z := by
          rw [ha_eq, hb_eq] at h00
          dsimp only [z]
          exact eq_sub_of_add_eq h00
        exact Prod.ext ha_eq (Prod.ext hb_eq hz_eq)
    · rintro ⟨⟨a, b, z⟩, hM, _⟩
      rw [← hM]
      simp only [R, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact CharTwo.add_self_eq_zero _
