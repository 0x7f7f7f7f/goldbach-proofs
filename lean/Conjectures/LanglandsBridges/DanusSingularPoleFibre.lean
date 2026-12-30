import Mathlib

theorem Conjectures.LanglandsBridges.DanusSingularPoleFibre : (by
  classical
  exact
    ∀ (k U Y : Type) [Field k] [AddCommGroup U] [Module k U]
      (C : (k × k) →ₗ[k] U) (ℓ : (k × k) →ₗ[k] k) (β : (k × k) → k)
      (ρ : (k × k) → Equiv.Perm Y) (u : U) (t : k) (y : Y),
      ℓ (0,1) ≠ 0 →
      let F := {p : (k × k) × U × (k × k) × Y //
        p.1 ≠ 0 ∧ p.2.1 + C p.1 = u ∧ β p.2.2.1 + ℓ p.1 = t ∧ ρ p.1 p.2.2.2 = y}
      let S := {x : k × (k × k) // x.1 ≠ 0 ∨ β x.2 ≠ t}
      ∃ e : F ≃ S, ∀ p, (e p).val = (p.val.1.1, p.val.2.2.1)) := by
  intro k U Y _ _ _ C ℓ β ρ u t y hl F S
  have hℓ : ∀ x : k × k, ℓ x = x.1 * ℓ (1,0) + x.2 * ℓ (0,1) := by
    intro x
    have h1 : x = x.1 • ((1,0) : k × k) + x.2 • ((0,1) : k × k) := by
      refine Prod.ext ?_ ?_ <;> simp
    conv_lhs => rw [h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hinS : ∀ p : (k × k) × U × (k × k) × Y,
      (p.1 ≠ 0 ∧ p.2.1 + C p.1 = u ∧ β p.2.2.1 + ℓ p.1 = t ∧ ρ p.1 p.2.2.2 = y) →
      (p.1.1 ≠ 0 ∨ β p.2.2.1 ≠ t) := by
    rintro ⟨⟨a, b⟩, v, q, y'⟩ ⟨h0, _, h2, _⟩
    by_contra hc
    push Not at hc
    obtain ⟨ha, hb⟩ := hc
    have ha' : a = 0 := ha
    have hb' : β q = t := hb
    have h2' : β q + ℓ (a, b) = t := h2
    rw [hℓ, ha', hb'] at h2'
    have h3 : b * ℓ (0,1) = 0 := by linear_combination h2'
    exact h0 (Prod.ext ha' ((mul_eq_zero.mp h3).resolve_right hl))
  refine ⟨Equiv.ofBijective (fun p : F => (⟨(p.val.1.1, p.val.2.2.1), hinS p.val p.2⟩ : S)) ⟨?_, ?_⟩,
    fun p => rfl⟩
  · rintro ⟨⟨⟨a, b⟩, v, q, y1⟩, h0, h1, h2, h3⟩ ⟨⟨⟨a', b'⟩, v', q', y1'⟩, h0', h1', h2', h3'⟩ he
    have he1 := congrArg Subtype.val he
    have ha : a = a' := congrArg Prod.fst he1
    have hq : q = q' := congrArg Prod.snd he1
    subst ha
    subst hq
    have h4 : β q + ℓ (a, b) = t := h2
    have h4' : β q + ℓ (a, b') = t := h2'
    rw [hℓ] at h4 h4'
    have hb : b = b' := by
      apply mul_right_cancel₀ hl
      linear_combination h4 - h4'
    subst hb
    have hv : v = v' := add_right_cancel (h1.trans h1'.symm)
    have hy : y1 = y1' := (ρ (a, b)).injective (h3.trans h3'.symm)
    subst hv
    subst hy
    rfl
  · rintro ⟨⟨a, q⟩, hS⟩
    obtain ⟨b, hb⟩ : ∃ b : k, β q + ℓ (a, b) = t := by
      refine ⟨(t - β q - a * ℓ (1,0)) / ℓ (0,1), ?_⟩
      rw [hℓ]
      field_simp
      ring
    refine ⟨⟨((a, b), u - C (a, b), q, (ρ (a, b)).symm y), ?_, sub_add_cancel _ _, hb,
      Equiv.apply_symm_apply _ _⟩, rfl⟩
    intro h0
    have h0' : ((a, b) : k × k) = 0 := h0
    rcases hS with h | h
    · exact h (congrArg Prod.fst h0')
    · apply h
      rw [h0', map_zero, add_zero] at hb
      exact hb
