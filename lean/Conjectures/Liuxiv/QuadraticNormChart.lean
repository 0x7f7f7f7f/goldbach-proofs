import Mathlib

private theorem quadratic_aut_card {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {σ : E ≃ₐ[F] E} (hd : Module.finrank F E = 2) (hs : σ ≠ 1) :
    Nat.card (E ≃ₐ[F] E) = 2 := by
  rw [Nat.card_eq_fintype_card]
  exact le_antisymm (AlgEquiv.card_le.trans_eq hd)
    (Fintype.one_lt_card_iff_nontrivial.mpr ⟨⟨σ, 1, hs⟩⟩)

private theorem quadratic_aut_fixed {F E : Type} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {σ : E ≃ₐ[F] E} (hd : Module.finrank F E = 2) (hs : σ ≠ 1) :
    (∀ x, σ (σ x) = x) ∧ ∀ z, σ z = z → ∃ a : F, algebraMap F E a = z := by
  have hcard := quadratic_aut_card hd hs
  have hg : IsGalois F E :=
    IsGalois.of_card_aut_eq_finrank (F := F) (E := E) (hcard.trans hd.symm)
  have unique := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp hcard
  constructor
  · have hsq := pow_card_eq_one' (x := σ)
    rw [hcard, sq] at hsq
    intro x
    change (σ * σ) x = x
    rw [hsq]
    rfl
  · intro z hz
    apply (IsGalois.mem_range_algebraMap_iff_fixed (F := F) z).mpr
    intro τ
    by_cases h : τ = 1
    · rw [h]
      rfl
    · rw [unique.unique h hs, hz]

theorem Conjectures.Liuxiv.QuadraticNormChart : (∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (σ : E ≃ₐ[F] E) (t : E), Module.finrank F E = 2 → σ t ≠ t →
  let c := fun x : F => (algebraMap F E x + t) / (algebraMap F E x + σ t)
  (∀ x, c x ≠ 1 ∧ c x * σ (c x) = 1) ∧
  ∀ u : E, u ≠ 1 → u * σ u = 1 → ∃! x : F, c x = u) := by
  intro F E _ _ _ _ σ t hd ht c
  have hs : σ ≠ 1 := by
    intro h
    apply ht
    rw [h]
    rfl
  obtain ⟨inv, fixed⟩ := quadratic_aut_fixed hd hs
  have num (x : F) : algebraMap F E x + t ≠ 0 := by
    intro h
    have h' := congrArg σ h
    rw [map_add, σ.commutes, map_zero] at h'
    exact ht (add_left_cancel (h'.trans h.symm))
  have den (x : F) : algebraMap F E x + σ t ≠ 0 := by
    intro h
    apply num x
    apply σ.injective
    rwa [map_add, σ.commutes, map_zero]
  constructor
  · intro x
    dsimp only [c]
    constructor
    · intro h
      exact ht (add_left_cancel ((div_eq_one_iff_eq (den x)).mp h).symm)
    · rw [map_div₀, map_add, map_add, σ.commutes, inv, div_mul_div_comm,
        mul_comm (algebraMap F E x + t), div_self (mul_ne_zero (den x) (num x))]
  · intro u hu hun
    have hu' : u - 1 ≠ 0 := sub_ne_zero.mpr hu
    let y := (t - u * σ t) / (u - 1)
    have hy : σ y = y := by
      have hv : σ u - 1 ≠ 0 := by
        intro e
        exact hu (σ.injective ((sub_eq_zero.mp e).trans (map_one σ).symm))
      dsimp only [y]
      rw [map_div₀, map_sub, map_mul, map_sub, map_one, inv, div_eq_div_iff hv hu']
      linear_combination (σ t - t) * hun
    have chart (x : F) : c x = u ↔ algebraMap F E x = y := by
      dsimp only [c, y]
      rw [div_eq_iff (den x), eq_div_iff hu']
      constructor <;> intro h <;> linear_combination -h
    obtain ⟨x, hx⟩ := fixed y hy
    refine ⟨x, (chart x).mpr hx, fun z hz => ?_⟩
    exact (algebraMap F E).injective (((chart z).mp hz).trans hx.symm)
