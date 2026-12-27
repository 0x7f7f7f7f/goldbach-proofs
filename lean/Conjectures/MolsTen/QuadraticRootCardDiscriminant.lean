import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.QuadraticRootCardDiscriminant : ∀ (K : Type) [Field K] (a b c : K), a ≠ 0 → (∀ r : K, a * (r * r) + b * r + c = 0 → (discrim a b c = 0 → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 1) ∧ (discrim a b c ≠ 0 → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 2)) ∧ (discrim a b c ≠ 0 → (∃ x : K, a * (x * x) + b * x + c = 0) → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 2) ∧ (discrim a b c ≠ 0 → (¬ ∃ x : K, a * (x * x) + b * x + c = 0) → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 0) := by
  intro K _ a b c ha
  have hfac : ∀ r : K, a * (r * r) + b * r + c = 0 → ∀ x : K,
      a * (x * x) + b * x + c = a * (x - r) * (x - (-b / a - r)) := by
    intro r hr x
    field_simp
    linear_combination hr
  have hpair : ∀ r : K, a * (r * r) + b * r + c = 0 →
      {x : K | a * (x * x) + b * x + c = 0} = {r, -b / a - r} := by
    intro r hr
    ext x
    simp [hfac r hr x, ha, sub_eq_zero]
  have hother : ∀ r : K, a * (r * r) + b * r + c = 0 →
      (r = -b / a - r ↔ discrim a b c = 0) := by
    intro r hr
    have e : 2 * a * r + b = a * (r - (-b / a - r)) := by
      field_simp
      ring
    rw [discrim_eq_sq_of_quadratic_eq_zero hr, e]
    simp [ha, sub_eq_zero]
  have hcard : ∀ r : K, a * (r * r) + b * r + c = 0 →
      (discrim a b c = 0 → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 1) ∧
      (discrim a b c ≠ 0 → Nat.card {x : K // a * (x * x) + b * x + c = 0} = 2) := by
    intro r hr
    constructor
    · intro hd
      have heq : r = -b / a - r := (hother r hr).mpr hd
      change Set.ncard {x : K | a * (x * x) + b * x + c = 0} = 1
      rw [hpair r hr, ← heq]
      simp
    · intro hd
      have hne : r ≠ -b / a - r := fun h => hd ((hother r hr).mp h)
      change Set.ncard {x : K | a * (x * x) + b * x + c = 0} = 2
      rw [hpair r hr]
      exact Set.ncard_pair hne
  refine ⟨hcard, ?_, ?_⟩
  · intro hd h
    obtain ⟨r, hr⟩ := h
    exact (hcard r hr).2 hd
  · intro _ h
    have hempty : IsEmpty {x : K // a * (x * x) + b * x + c = 0} :=
      ⟨fun x => h ⟨_, x.property⟩⟩
    simp
