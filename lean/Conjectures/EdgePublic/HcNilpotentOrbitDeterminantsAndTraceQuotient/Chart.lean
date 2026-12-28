import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace NilOrb

section
variable {F : Type} [NontriviallyNormedField F] {a : ℕ}

private def stepJ : Matrix (Fin a) (Fin a) F :=
  fun i j => if j.val = i.val + 1 then 1 else 0

private theorem col_step (A : Matrix (Fin a) (Fin a) F) (i j t : Fin a) (ht : j.val = t.val + 1) :
    (A * (stepJ (a := a) (F := F))) i j = A i t := by
  rw [Matrix.mul_apply, sum_eq_single t]
  · simp [stepJ, ht]
  · intro b _ hb
    have h : j.val ≠ b.val + 1 := by omega
    simp [stepJ, h]
  · simp

private theorem col_zero (A : Matrix (Fin a) (Fin a) F) (i j : Fin a) (hj : j.val = 0) :
    (A * (stepJ (a := a) (F := F))) i j = 0 := by
  rw [Matrix.mul_apply]
  simp [stepJ, hj]

private theorem col_pow (A : Matrix (Fin a) (Fin a) F) (i j t : Fin a) (k : ℕ) (ht : j.val = t.val + k) :
    (A * (stepJ (a := a) (F := F)) ^ k) i j = A i t := by
  induction k generalizing j with
  | zero =>
    have : j = t := by omega
    simp [this]
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, col_step _ i j ⟨t.val+k, by omega⟩ (by simp; omega)]
    exact ih _ rfl

private theorem col_vanish (A : Matrix (Fin a) (Fin a) F) (i j : Fin a) (k : ℕ) (hk : j.val < k) :
    (A * (stepJ (a := a) (F := F)) ^ k) i j = 0 := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    by_cases hj : j.val = 0
    · exact col_zero _ _ _ hj
    rw [col_step _ i j ⟨j.val-1, by omega⟩ (by simp; omega)]
    exact ih _ (by simp; omega)

private theorem move_pow (g : (Matrix (Fin a) (Fin a) F)ˣ) (k : ℕ) :
    ((g : Matrix (Fin a) (Fin a) F) * (stepJ (a := a) (F := F)) * ((g⁻¹ : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F)) ^ k * (g : Matrix (Fin a) (Fin a) F) =
      (g : Matrix (Fin a) (Fin a) F) * (stepJ (a := a) (F := F)) ^ k := by
  have h : SemiconjBy (g : Matrix (Fin a) (Fin a) F) stepJ ((g : Matrix (Fin a) (Fin a) F) * (stepJ (a := a) (F := F)) * ((g⁻¹ : (Matrix (Fin a) (Fin a) F)ˣ) : Matrix (Fin a) (Fin a) F)) := by
    unfold SemiconjBy
    rw [mul_assoc _ (↑g⁻¹ : Matrix (Fin a) (Fin a) F) _, Units.inv_mul, mul_one]
  exact (h.pow_right k).symm

end
theorem sectional : ∀ (F : Type) [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F]
      (p a : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ a → p ∣ a →
    let M := Matrix (Fin a) (Fin a) F
    let J : M := fun i j => if j.val = i.val + 1 then 1 else 0
    let Ad := fun (g : Mˣ) (X : M) => (g : M) * X * ((g⁻¹ : Mˣ) : M)
    let O := Set.range (fun g : Mˣ => Ad g J)
    (∀ X : O, ∃ U : Set O, IsOpen U ∧ X ∈ U ∧
      ∃ s : U → Mˣ, Continuous s ∧ ∀ Y : U, Ad (s Y) J = Y.val.val) := by
  intro F _ _ _ p a _ _ ha _ M J Ad O X
  obtain ⟨g, hg⟩ := X.property
  let last : Fin a := ⟨a-1, by omega⟩
  let S : O → M := fun Y i j => (Y.val ^ (a - 1 - j.val) * (g : M)) i last
  have hS : Continuous S := by
    apply continuous_matrix
    intro i j
    have hpow : Continuous (fun Y : O => Y.val ^ (a - 1 - j.val)) :=
      continuous_subtype_val.pow _
    exact (hpow.mul (continuous_const (y := (g : M)))).matrix_elem i last
  have hX : S X = (g : M) := by
    ext i j
    change (X.val ^ (a - 1 - j.val) * (g : M)) i last = _
    rw [← hg]
    change (((g : M) * (stepJ (a := a) (F := F)) * ((g⁻¹ : Mˣ) : M)) ^ (a - 1 - j.val) * (g : M)) i last = _
    rw [move_pow]
    exact col_pow _ i last j _ (by dsimp [last]; omega)
  have hnil (Y : O) : Y.val ^ a = 0 := by
    obtain ⟨w, hw⟩ := Y.property
    apply w.isUnit.mul_right_cancel
    rw [zero_mul, ← hw]
    change ((w : M) * (stepJ (a := a) (F := F)) * ((w⁻¹ : Mˣ) : M)) ^ a * (w : M) = 0
    rw [move_pow]
    ext i j
    exact col_vanish _ i j _ j.isLt
  have hmul (Y : O) : S Y * J = Y.val * S Y := by
    ext i j
    have he : (Y.val * S Y) i j =
        (Y.val ^ (a - 1 - j.val + 1) * (g : M)) i last := by
      rw [pow_succ', mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
    rw [he]
    by_cases hj : j.val = 0
    · rw [show a - 1 - j.val + 1 = a by omega, hnil, zero_mul, Matrix.zero_apply]
      exact col_zero _ i j hj
    let t : Fin a := ⟨j.val - 1, by omega⟩
    have ht : j.val = t.val + 1 := by dsimp [t]; omega
    change (S Y * (stepJ (F := F) (a := a))) i j = _
    rw [col_step _ i j t ht, ← show a - 1 - t.val = a - 1 - j.val + 1 by omega]
  let U : Set O := {Y | (S Y).det ≠ 0}
  have hunit (Y : O) : Y ∈ U ↔ IsUnit (S Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rfl
  refine ⟨U, isOpen_ne_fun hS.matrix_det continuous_const, (hunit X).mpr (hX.symm ▸ g.isUnit), ?_⟩
  let s : U → Mˣ := fun Y => ((hunit Y.val).mp Y.property).unit
  have hs (Y : U) : (s Y : M) = S Y.val := IsUnit.unit_spec _
  refine ⟨s, Units.continuous_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact hS.comp continuous_subtype_val
  · change Continuous (fun Y : U => (((s Y)⁻¹ : Mˣ) : M))
    have hi : (fun Y : U => (((s Y)⁻¹ : Mˣ) : M)) =
        (fun Y : U => ((S Y.val).det)⁻¹ • (S Y.val).adjugate) := by
      funext Y
      exact (Matrix.coe_units_inv (s Y)).trans (by rw [hs, Matrix.inv_def, Ring.inverse_eq_inv])
    rw [hi]
    have hc : Continuous (fun Y : U => S Y.val) := hS.comp continuous_subtype_val
    exact (hc.matrix_det.inv₀ (fun Y => Y.property)).smul hc.matrix_adjugate
  · intro Y
    change (s Y : M) * J * (((s Y)⁻¹ : Mˣ) : M) = Y.val.val
    rw [hs, hmul, ← hs, mul_assoc, Units.mul_inv, mul_one]

end NilOrb
