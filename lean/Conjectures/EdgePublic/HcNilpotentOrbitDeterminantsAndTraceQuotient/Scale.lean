import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace NilOrb

theorem scale (F : Type) [Field F] (a : ℕ) (b : Fˣ) :
    let M := Matrix (Fin a) (Fin a) F
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    ∃ d : Mˣ,
        (∀ i j, (d : M) i j =
          if i = j then (b : F) ^ (2 * (a - 1 - i.val)) else 0) ∧
        Ad d J = (b : F) ^ 2 • J ∧
        Matrix.GeneralLinearGroup.det d = b ^ (a * (a - 1)) := by
  intro M J Ad
  let u (i : Fin a) := (b : F) ^ (2 * (a - 1 - i.val))
  have hs : (∑ i : Fin a, 2 * (a - 1 - i.val)) = a * (a - 1) := by
    have hr : (∑ i : Fin a, (a - 1 - i.val)) = ∑ i : Fin a, i.val := by
      rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin a => i.val)]
      apply Finset.sum_congr rfl
      intro i _
      change _ = i.rev.val
      rw [Fin.val_rev]
      omega
    simp_rw [two_mul]
    rw [Finset.sum_add_distrib]
    conv_lhs => rhs; rw [hr]
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin a, (a-1) := Finset.sum_congr rfl fun i _ => by omega
      _ = _ := by simp
  have hd : (Matrix.diagonal u).det = (b : F) ^ (a * (a - 1)) := by
    rw [Matrix.det_diagonal]
    unfold u
    rw [prod_pow_eq_pow_sum, hs]
  have hu : IsUnit (Matrix.diagonal u) := by
    rw [Matrix.isUnit_iff_isUnit_det, hd]
    exact (b.isUnit.pow _)
  let d : Mˣ := hu.unit
  refine ⟨d,fun i j => Matrix.diagonal_apply u i j,?_,?_⟩
  · have step : (d : M) * J = ((b:F)^2 • J) * (d:M) := by
      ext i j
      change (Matrix.diagonal u * J) i j = (((b:F)^2 • J) * Matrix.diagonal u) i j
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      by_cases hij : j.val = i.val + 1
      · simp only [J, hij, ↓reduceIte, mul_one, u]
        rw [← pow_add]
        congr 1
        omega
      · simp [J,hij]
    dsimp only [Ad]
    rw [step, mul_assoc, Units.mul_inv, mul_one]
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact hd

end NilOrb
