import Mathlib

theorem Conjectures.LanglandsBridges.DanusGerbeCharacterAverage : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [CharZero k] [Group G] [Fintype G]
      [AddCommGroup V] [Module k V] (ρ : Representation k G V) (χ ψ : G →* kˣ),
      let P := fun φ : G →* kˣ => (Fintype.card G : k)⁻¹ •
        ∑ g : G, ((φ g)⁻¹ : kˣ).val • ρ g
      P χ * P χ = P χ ∧
      (∀ v, v ∈ LinearMap.range (P χ) ↔ ∀ g, ρ g v = (χ g).val • v) ∧
      (χ ≠ ψ → P χ * P ψ = 0)) := by
  classical
  intro k G V _ _ _ _ _ _ ρ χ ψ P
  have rearr (φ : G →* kˣ) (g : G) (σ : Equiv.Perm G)
      (h : ∀ x, φ (σ x) = φ g * φ x) :
      (Fintype.card G : k)⁻¹ • (∑ x : G, ((φ x)⁻¹ : kˣ).val • ρ (σ x)) =
      (φ g).val • P φ := by
    unfold P
    rw [smul_comm (φ g).val]
    apply congrArg (fun m : Module.End k V => (Fintype.card G : k)⁻¹ • m)
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv σ _ _ ?_
    intro x
    rw [smul_smul, h]
    congr 1
    change _ = ((φ g * (φ g * φ x)⁻¹ : kˣ) : k)
    rw [mul_comm (φ g) (φ x), mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
  have hl (φ : G →* kˣ) (g : G) : ρ g * P φ = (φ g).val • P φ := by
    rw [← rearr φ g (Equiv.mulLeft g) (fun x => map_mul φ g x)]
    unfold P
    simp only [Algebra.mul_smul_comm, Finset.mul_sum, ← map_mul, Equiv.coe_mulLeft]
  have hr (g : G) : P χ * ρ g = (χ g).val • P χ := by
    rw [← rearr χ g (Equiv.mulRight g) (fun x => (map_mul χ x g).trans (mul_comm _ _))]
    unfold P
    simp only [Algebra.smul_mul_assoc, Finset.sum_mul, ← map_mul, Equiv.coe_mulRight]
  have eig (v : V) (g : G) : ρ g (P χ v) = (χ g).val • P χ v := by
    rw [← Module.End.mul_apply, hl]
    rfl
  have fixv (v : V) (h : ∀ g, ρ g v = (χ g).val • v) : P χ v = v := by
    unfold P
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, h, smul_smul, Units.inv_mul,
      one_smul, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]
  refine ⟨LinearMap.ext (fun v => fixv _ (eig v)), ?_, ?_⟩
  · intro v
    constructor
    · rintro ⟨w, rfl⟩
      exact eig w
    · exact fun h => ⟨v, fixv v h⟩
  · intro h
    by_contra hne
    apply h
    ext g
    have he : (χ g).val • (P χ * P ψ) = (ψ g).val • (P χ * P ψ) := by
      rw [← Algebra.smul_mul_assoc, ← hr, mul_assoc, hl, Algebra.mul_smul_comm]
    exact (smul_left_injective k hne) he
