import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.LanglandsBridges.DanusNormalFourierShearSum : (by
  classical
  exact
    ∀ (k U : Type) [Field k] [Fintype k] [AddCommGroup U] [Module k U] [Fintype U]
      (χ : k → ℂ) (L : U →ₗ[k] k) (a ρ : k) (F : k → ℂ),
      (∀ x y, χ (x+y) = χ x * χ y) → (∃ b, χ b ≠ 1) → L ≠ 0 →
      ∑ e : k, ∑ u : U, F (a - ρ * L u + e * ρ^2) * χ (-e) = 0) := by
  classical
  intro k U _ _ _ _ _ χ L a ρ F hχ hn hL
  obtain ⟨b,hb⟩ := hn
  obtain ⟨x,hx⟩ : ∃ x, L x ≠ 0 := by
    by_contra! h
    exact hL (LinearMap.ext h)
  let v := (-b*ρ/L x) • x
  have hv : L v = -b*ρ := by
    unfold v
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hx]
  apply eq_zero_of_mul_eq_self_left hb
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft (-b)) _ _ fun e => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u => ?_
  rw [Equiv.coe_addLeft,Equiv.coe_addLeft,map_add,hv,
    show a - ρ * (-b*ρ + L u) + (-b+e)*ρ^2 = a - ρ * L u + e*ρ^2 by ring,
    show -(-b+e) = b + -e by ring,hχ,mul_left_comm]
