import Mathlib

theorem Conjectures.LanglandsBridges.DanusProperGraphFourier : (by
  classical
  exact
    ∀ (G I : Type) [AddCommGroup G] [Fintype G] [Fintype I]
      (ψ : G → G → ℂ), (∀ x, ψ x 0 = 1) →
      (∀ x y z, ψ x (y+z) = ψ x y * ψ x z) →
      (∀ x y z, ψ (x+y) z = ψ x z * ψ y z) →
      (∀ z, z ≠ 0 → ∃ x, ψ x z ≠ 1) →
      ∀ (h : I → G) (w : I → ℂ) (ξ : G),
        (∑ x, ψ x (-ξ) * ∑ i, w i * ψ x (h i)) =
          (Fintype.card G : ℂ) * ∑ i, if h i = ξ then w i else 0) := by
  intro G I _ _ _ ψ hz ha hb sep h w ξ
  classical
  have vanish (z : G) (h0 : z ≠ 0) : ∑ x, ψ x z = 0 := by
    obtain ⟨a,ha'⟩ := sep z h0
    apply (mul_eq_zero.mp (show (ψ a z - 1) * (∑ x, ψ x z) = 0 from ?_)).resolve_left
    · exact sub_ne_zero.mpr ha'
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    simp_rw [← hb]
    exact Equiv.sum_comp (Equiv.addLeft a) (fun x => ψ x z)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (ψ _ _) (w i), ← ha, ← Finset.mul_sum]
  by_cases hi : h i = ξ
  · simp [hi,hz,mul_comm]
  · rw [ite_eq_right hi,vanish _ (by simpa [add_comm, ← sub_eq_add_neg] using sub_ne_zero.mpr hi),
      mul_zero, mul_zero]
