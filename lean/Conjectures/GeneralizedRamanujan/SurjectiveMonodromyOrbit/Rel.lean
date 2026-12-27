import Mathlib

theorem smoRel {A W : Type} [Ring A] (J : Subgroup Aˣ) (r : W → Aˣ) (n x z : A)
    (u : Aˣ) (hu : u ∈ J) (hcr : ∀ w, Commute u (r w)) (hx : u.val * x = z * u.val) :
    (∃ g ∈ J, (∀ w, Commute g (r w)) ∧ g.val * n = z * g.val) ↔
      ∃ g ∈ J, (∀ w, Commute g (r w)) ∧ g.val * n = x * g.val := by
  have hi : (u⁻¹).val * z = x * (u⁻¹).val := by
    apply (Units.mul_right_inj u).mp
    rw [Units.mul_inv_cancel_left, ← mul_assoc, hx, Units.mul_inv_cancel_right]
  constructor
  · rintro ⟨g,hg,hc,he⟩
    refine ⟨u⁻¹ * g, J.mul_mem (J.inv_mem hu) hg, fun w => (hcr w).inv_left.mul_left (hc w), ?_⟩
    change (u⁻¹).val * g.val * n = x * ((u⁻¹).val * g.val)
    rw [mul_assoc, he, ← mul_assoc, hi, mul_assoc]
  · rintro ⟨g,hg,hc,he⟩
    refine ⟨u * g, J.mul_mem hu hg, fun w => (hcr w).mul_left (hc w), ?_⟩
    change u.val * g.val * n = z * (u.val * g.val)
    rw [mul_assoc, he, ← mul_assoc, hx, mul_assoc]
