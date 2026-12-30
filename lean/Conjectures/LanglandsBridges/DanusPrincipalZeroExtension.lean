import Mathlib

theorem Conjectures.LanglandsBridges.DanusPrincipalZeroExtension : (by
  classical
  exact
    ∀ (E Q : Type) [Group E] [Group Q] (p : E →* Q)
      (R J : Subgroup E) (h : ↥p.ker → ℂ) (S : Finset (↥p.ker)),
      R.map p ⊓ J.map p = ⊥ →
      (∀ (r x j : ↥p.ker), r.val ∈ R → j.val ∈ J → h (r*x*j) = h x) →
      (∀ x, h x ≠ 0 → ∃ y ∈ S, ∃ r j : ↥p.ker,
        r.val ∈ R ∧ j.val ∈ J ∧ x = r*y*j) →
      ∃! f : E → ℂ,
        (∀ r : ↥R, ∀ x : ↥p.ker, ∀ j : ↥J, f (r.val*x.val*j.val) = h x) ∧
        (∀ x, f x ≠ 0 → ∃ y ∈ S, ∃ r : ↥R, ∃ j : ↥J, x = r.val*y.val*j.val) ∧
        ∀ (r : ↥R) x (j : ↥J), f (r.val*x*j.val) = f x) := by
  intro E Q _ _ p R J h S hRJ hh hS
  classical
  let P : E → Prop := fun x => ∃ r : ↥R, ∃ y : ↥p.ker, ∃ j : ↥J, x = r.val * y.val * j.val
  let f : E → ℂ := fun x => if hx : P x then h hx.choose_spec.choose else 0
  have hf : ∀ (r : ↥R) (x : ↥p.ker) (j : ↥J), f (r.val * x.val * j.val) = h x := by
    intro r x j
    have hx : P (r.val * x.val * j.val) := ⟨r, x, j, rfl⟩
    simp only [f, dif_pos hx]
    obtain ⟨j', e⟩ := hx.choose_spec.choose_spec
    generalize hx.choose_spec.choose = y at e
    generalize hx.choose = r' at e
    have hp1 : ∀ k : ↥p.ker, p k.val = 1 := fun k => k.2
    have he := congrArg p e
    simp only [map_mul, hp1, mul_one] at he
    have hr : (r'⁻¹ * r).val ∈ p.ker := by
      have : p (r'⁻¹ * r).val ∈ R.map p ⊓ J.map p := by
        refine ⟨⟨_, (r'⁻¹ * r).2, rfl⟩, ⟨_, (j' * j⁻¹).2, ?_⟩⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
        rw [mul_inv_eq_iff_eq_mul, mul_assoc, he, inv_mul_cancel_left]
      rw [hRJ] at this; exact this
    have hj : (j * j'⁻¹).val ∈ p.ker := by
      have : p (j * j'⁻¹).val ∈ R.map p ⊓ J.map p := by
        refine ⟨⟨_, (r⁻¹ * r').2, ?_⟩, ⟨_, (j * j'⁻¹).2, rfl⟩⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv]
        rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← he, inv_mul_cancel_left]
      rw [hRJ] at this; exact this
    rw [← hh ⟨_, hr⟩ x ⟨_, hj⟩ (r'⁻¹ * r).2 (j * j'⁻¹).2]
    congr 1
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    calc y.val = r'.val⁻¹ * (r'.val * y.val * j'.val) * j'.val⁻¹ := by group
      _ = _ := by rw [← e]; group
  have hf0 : ∀ x, ¬ P x → f x = 0 := fun x hx => dif_neg hx
  refine ⟨f, ⟨hf, fun x hx => ?_, fun r x j => ?_⟩, fun g hg => funext fun x => ?_⟩
  · by_cases hP : P x
    · obtain ⟨r, y, j, rfl⟩ := hP
      rw [hf] at hx
      obtain ⟨z, hz, r', j', hr', hj', rfl⟩ := hS y hx
      exact ⟨z, hz, ⟨_, R.mul_mem r.2 hr'⟩, ⟨_, J.mul_mem hj' j.2⟩, by simp [mul_assoc]⟩
    · exact absurd (hf0 x hP) hx
  · by_cases hP : P x
    · obtain ⟨r', y, j', rfl⟩ := hP
      rw [hf, show r.val * (r'.val * y.val * j'.val) * j.val = (r * r').val * y.val * (j' * j).val by
        simp [mul_assoc], hf]
    · rw [hf0 x hP, hf0]
      rintro ⟨r', y, j', e⟩
      refine hP ⟨r⁻¹ * r', y, j' * j⁻¹, ?_⟩
      calc x = r.val⁻¹ * (r.val * x * j.val) * j.val⁻¹ := by group
        _ = _ := by rw [e]; simp [mul_assoc]
  · by_cases hP : P x
    · obtain ⟨r, y, j, rfl⟩ := hP
      rw [hf, hg.1]
    · rw [hf0 x hP]
      by_contra hne
      obtain ⟨y, _, r, j, e⟩ := hg.2.1 x hne
      exact hP ⟨r, y, j, e⟩
