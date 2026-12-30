import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem Conjectures.LanglandsBridges.DanusDividedAntiInvariant : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDomain R] (t x y : R),
      (2 : R) ≠ 0 → (∀ z, (2 : R) ∣ t * z → (2 : R) ∣ z) →
      2 * x + t * y = 0 →
      ∃! u : R, y = 2 * u ∧ x = -t * u ∧
        ∀ (a : R) (b : Rˣ),
          y * (↑(b⁻¹) : R) = 2 * (↑(b⁻¹) * u) ∧
          x - a * y * ↑(b⁻¹) = -(2*a + b.val*t) * (↑(b⁻¹) * u)) := by
  classical
  intro R _ _ t x y h2ne h2t hrel
  have hdvd : (2 : R) ∣ t * y := ⟨-x, by linear_combination hrel⟩
  obtain ⟨u, hu⟩ := h2t y hdvd
  have hx : x = -t * u := by
    have hmul : (2 : R) * (x + t * u) = 0 := by
      linear_combination hrel - t * hu
    have h0 : x + t * u = 0 := (mul_eq_zero.mp hmul).resolve_left h2ne
    linear_combination h0
  refine ⟨u, ⟨hu, hx, ?_⟩, ?_⟩
  · intro a b
    have hbb : (b : R) * (↑(b⁻¹) : R) = 1 := by
      exact_mod_cast b.mul_inv
    refine ⟨by rw [hu]; ring, ?_⟩
    rw [hu, hx]
    linear_combination t * u * hbb
  · intro u' ⟨hu', _, _⟩
    exact mul_left_cancel₀ h2ne (hu'.symm.trans hu)
