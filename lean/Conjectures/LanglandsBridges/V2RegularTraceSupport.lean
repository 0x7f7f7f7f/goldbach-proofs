import Mathlib

theorem Conjectures.LanglandsBridges.V2RegularTraceSupport : (by
  classical
  exact
    ∀ (Z P k : Type) [Group Z] [Group P] [Fintype P] [Field k] [CharZero k]
      (q : Z →* P) (α : MulAut Z) (β : MulAut P),
      Function.Surjective q →
      (∀ h, q (α h) = β (q h)) →
      (∀ t ∈ q.ker, ∃ s ∈ q.ker, α s * s⁻¹ = t) →
      let O := Set.range (fun h : Z => α h * h⁻¹)
      let n := Fintype.card {u : P // β u = u}
      let R := fun z : Z => (Matrix.of fun i j : P =>
        if i = q z * β.symm j then (1 : k) else 0)
      0 < n ∧ ∀ z : Z,
        (z ∈ O ↔ ∃ u : P, q z = β u * u⁻¹) ∧
        Matrix.trace (R z) = if z ∈ O then (n : k) else 0) := by
  classical
  intro Z P k _ _ _ _ _ q α β hq he hs O n R
  refine ⟨Fintype.card_pos_iff.mpr ⟨⟨1,map_one β⟩⟩,?_⟩
  intro z
  have iffO : z ∈ O ↔ ∃ u : P, q z = β u * u⁻¹ := by
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨q a, by simp [he]⟩
    · rintro ⟨u,hu⟩
      obtain ⟨b,rfl⟩ := hq u
      have hk : (α b)⁻¹*z*b ∈ q.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,hu,he]
        group
      obtain ⟨s,_,h⟩ := hs _ hk
      refine ⟨b*s,?_⟩
      change α (b*s) * (b*s)⁻¹ = z
      rw [map_mul,mul_inv_rev,← mul_assoc, mul_assoc (α b),h]
      group
  refine ⟨iffO,?_⟩
  change (∑ i : P, if i = q z * β.symm i then (1 : k) else 0) = _
  by_cases ho : z ∈ O
  · rw [if_pos ho]
    obtain ⟨u,hu⟩ := iffO.mp ho
    have a : (∑ i : P, if β i = i then (1 : k) else 0) = (n : k) := by
      simp [n,Fintype.card_subtype,← Finset.sum_filter]
    rw [← a]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft (β u))
    intro i
    have eq : β u * i = q z * β.symm (β u * i) ↔ β i = i := by
      rw [hu,map_mul,β.symm_apply_apply, mul_assoc,inv_mul_cancel_left,mul_left_cancel_iff]
      exact β.eq_symm_apply
    simp only [Equiv.coe_mulLeft,eq]
  · rw [if_neg ho]
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro eq
    apply ho
    apply iffO.mpr
    exact ⟨β.symm i, by rw [β.apply_symm_apply]; exact (eq_mul_inv_iff_mul_eq).mpr eq.symm⟩
