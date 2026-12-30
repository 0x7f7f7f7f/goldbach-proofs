import Mathlib

theorem Conjectures.LanglandsBridges.DanusTameStalkCharacter : (by
  classical
  exact
    ∀ (G : Type) [CommGroup G] [Fintype G] [Fintype (G →* ℂˣ)] (m : (G →* ℂˣ) → ℤ),
      (∀ χ ψ, m χ = m ψ) →
      ∀ g : G, (∑ χ : G →* ℂˣ, (m χ : ℂ) * (χ g : ℂ)) =
        if g = 1 then Fintype.card G * (m 1 : ℂ) else 0) := by
  classical
  intro G _ _ _ m hm g
  let c : ℤ := m 1
  have hc : ∀ χ : G →* ℂˣ, m χ = c := fun χ ↦ hm χ 1
  have hsum_char : ∀ g : G, (∑ χ : G →* ℂˣ, (χ g : ℂ)) =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
    intro g
    by_cases hg : g = 1
    · subst g
      simp only [↓reduceIte]
      have hcard : Fintype.card (G →* ℂˣ) = Fintype.card G := by
        simpa only [Nat.card_eq_fintype_card] using
          (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G := G) (M := ℂ))
      calc
        (∑ χ : G →* ℂˣ, (χ 1 : ℂ)) = (Fintype.card (G →* ℂˣ) : ℂ) := by simp
        _ = (Fintype.card G : ℂ) := by rw [hcard]
    · simp only [hg, ↓reduceIte]
      obtain ⟨χ₀, hχ₀⟩ :=
        CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (G := G) (M := ℂ) (a := g) hg
      let e : (G →* ℂˣ) ≃ (G →* ℂˣ) := Equiv.mulLeft χ₀
      have hreindex :
          (∑ χ : G →* ℂˣ, ((χ₀ * χ) g : ℂ)) = ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
        exact Equiv.sum_comp e (fun χ : G →* ℂˣ => (χ g : ℂ))
      have hmul : (∑ χ : G →* ℂˣ, ((χ₀ * χ) g : ℂ)) =
          (χ₀ g : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
        calc
          (∑ χ : G →* ℂˣ, ((χ₀ * χ) g : ℂ))
              = ∑ χ : G →* ℂˣ, (χ₀ g : ℂ) * (χ g : ℂ) := by
                  apply Finset.sum_congr rfl
                  intro χ _
                  simp [Units.val_mul]
          _ = (χ₀ g : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
                  rw [Finset.mul_sum]
      have hfix : (∑ χ : G →* ℂˣ, (χ g : ℂ)) =
          (χ₀ g : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) :=
        hreindex.symm.trans hmul
      have h0 : (1 - (χ₀ g : ℂ)) * (∑ χ : G →* ℂˣ, (χ g : ℂ)) = 0 := by
        rw [sub_mul, one_mul]
        exact sub_eq_zero.mpr hfix
      have hne : (1 - (χ₀ g : ℂ)) ≠ 0 := by
        intro h
        apply hχ₀
        apply Units.ext
        exact (sub_eq_zero.mp h).symm
      exact (mul_eq_zero.mp h0).resolve_left hne
  calc
    (∑ χ : G →* ℂˣ, (m χ : ℂ) * (χ g : ℂ))
        = ∑ χ : G →* ℂˣ, (c : ℂ) * (χ g : ℂ) := by
            apply Finset.sum_congr rfl
            intro χ _
            rw [hc χ]
    _ = (c : ℂ) * ∑ χ : G →* ℂˣ, (χ g : ℂ) := by
            rw [Finset.mul_sum]
    _ = (c : ℂ) * (if g = 1 then (Fintype.card G : ℂ) else 0) := by
            rw [hsum_char]
    _ = if g = 1 then Fintype.card G * (m 1 : ℂ) else 0 := by
            split_ifs <;> simp [c, mul_comm]
