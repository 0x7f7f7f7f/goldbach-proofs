import Mathlib
import Conjectures.LanglandsBridges.PrincipalSectorAtLevel

theorem Conjectures.LanglandsBridges.DanusCharacterSectorInverse : (by
  classical
  exact
    ∀ (X B Y I : Type) [CommGroup B] [CommGroup Y] [Fintype Y] [MulAction Y I]
      (b : X → B) (χ : Y →* (B →* ℂˣ)) (σ : I)
      (T : Y →* Module.End ℂ (X → ℂ)) (P : I → Module.End ℂ (X → ℂ))
      (L : Submodule ℂ (X → ℂ)),
      (∀ a : B, a ≠ 1 → ∃ y, χ y a ≠ 1) →
      (∀ y f x, T y f x = (χ y (b x)).val * f x) →
      (∀ i f, P i (P i f) = P i f) →
      (∀ i j, i ≠ j → ∀ f, P i (P j f) = 0) →
      (∀ y i f, T y (P i f) = P (y • i) (T y f)) →
      (∀ y f, f ∈ L → T y f ∈ L) → (∀ i f, f ∈ L → P i f ∈ L) →
      let A := fun f : X → ℂ => fun x => if b x = 1 then f x else 0
      let W := ⨆ y : Y, LinearMap.range (P (y • σ))
      let S := {f | f ∈ L ∧ P σ f = f ∧ ∀ y : Y, y • σ = σ → T y f = f}
      let D := {z | z ∈ L ∧ ∃ w ∈ W, A w = z}
      let m := Nat.card {y : Y // y • σ = σ}
      ∃ e : ↥S ≃ ↥D, (∀ f, (e f).val = A f.val) ∧
        ∀ z, (e.symm z).val = ((Fintype.card Y : ℂ) / (m : ℂ)) • P σ z.val) := by
  intro X B Y I _ _ _ _ b χ σ T P L hsep hT hP hP0 hTP hTL hPL A W S D m
  classical
  have hA : ∀ f, (Fintype.card Y : ℂ)⁻¹ • (∑ y : Y, T y f) = A f := by
    intro f
    ext x
    simp only [Pi.smul_apply, Finset.sum_apply, hT, smul_eq_mul, ← Finset.sum_mul, A]
    split_ifs with hx
    · simp only [hx, map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
    · obtain ⟨y0, hy0⟩ := hsep _ hx
      have : ∑ y : Y, (χ y (b x)).val = 0 := by
        have e : ∑ y : Y, (χ (y0 * y) (b x)).val = ∑ y : Y, (χ y (b x)).val :=
          Equiv.sum_comp (Equiv.mulLeft y0) fun y => (χ y (b x)).val
        simp only [map_mul, MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at e
        have hne : (χ y0 (b x)).val ≠ 1 := fun h => hy0 (Units.ext h)
        have : ((χ y0 (b x)).val - 1) * ∑ y : Y, (χ y (b x)).val = 0 := by rw [sub_mul, e, one_mul, sub_self]
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
      rw [this, zero_mul, mul_zero]
  obtain ⟨h1, h2, h3, h4⟩ := Conjectures.LanglandsBridges.PrincipalSectorAtLevel ℂ (X → ℂ) Y I σ T P L
    hP hP0 hTP hTL hPL
  simp only [hA] at h1 h2 h3 h4
  refine ⟨⟨fun f => ⟨A f.val, h1 f.2⟩, fun z => ⟨_, h2 z.2⟩, fun f => Subtype.ext (h3 _ f.2),
    fun z => Subtype.ext (h4 _ z.2)⟩, fun _ => rfl, fun _ => rfl⟩
