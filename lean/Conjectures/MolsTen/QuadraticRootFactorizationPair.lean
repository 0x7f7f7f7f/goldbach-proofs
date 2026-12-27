import Mathlib

theorem Conjectures.MolsTen.QuadraticRootFactorizationPair : (∀ (K : Type) [Field K] (a b c r : K), a ≠ 0 → a * (r * r) + b * r + c = 0 → (∀ x : K, a * (x * x) + b * x + c = a * (x - r) * (x - (-b / a - r))) ∧ {x : K | a * (x * x) + b * x + c = 0} = {r, -b / a - r} ∧ (r = -b / a - r ↔ discrim a b c = 0)) := by
  intro K _ a b c r ha hr
  have hc : c = -(a * (r * r) + b * r) := by
    linear_combination hr
  have hf : ∀ x : K, a * (x * x) + b * x + c = a * (x - r) * (x - (-b / a - r)) := by
    intro x
    rw [hc]
    field_simp
    <;> ring
  refine ⟨hf, ?_, ?_⟩
  · ext x
    simp [hf, mul_eq_zero, ha, sub_eq_zero]
  · have hd : discrim a b c = (a * (r - (-b / a - r))) ^ 2 := by
      rw [hc]
      unfold discrim
      field_simp
      <;> ring
    rw [hd]
    simp [mul_eq_zero, ha, sub_eq_zero]
