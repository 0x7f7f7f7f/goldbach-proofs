import Conjectures.LanglandsBridges.TorusTestModuleSpecialization.Assemble
import Conjectures.LanglandsBridges.TorusTestModuleSpecialization.Kill
import Conjectures.LanglandsBridges.TorusTestModuleSpecialization.Dense
import Conjectures.LanglandsBridges.TorusTestModuleSpecialization.Mul

theorem Conjectures.LanglandsBridges.TorusTestModuleSpecialization : (by
  classical
  exact
    ∀ (n : ℕ) (Ω : Set (Fin n → ℂ)) (R L : Type)
      [CommRing R] [IsDomain R] [Field L] [Algebra R L] [IsFractionRing R L]
      (e : AddMonoidAlgebra ℂ (Fin n → ℤ) ≃+* R) (ev : Ω → R →+* ℂ)
      (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M]
      (I : Type) (m : I → M) (b : I → R),
      IsOpen Ω → Ω.Nonempty →
      (∀ (x : Ω) (j : Fin n), x.val j ≠ 0) →
      (∀ (x : Ω) (v : Fin n → ℤ) (c : ℂ),
        ev x (e (AddMonoidAlgebra.single v c)) = c * ∏ j, x.val j ^ v j) →
      let solves : {F : Type} → [Field F] → (R →+* F) → (M → F) → Prop :=
        fun {_} [_] φ u =>
          (∀ s t : M, u (s + t) = u s + u t) ∧
          (∀ (r : R) (t : M), u (r • t) = φ r * u t) ∧
          (∀ i : I, u (m i) = φ (b i))
      (∀ x : Ω, ∃! u : M → ℂ, solves (ev x) u) →
      (∀ r : R, (∀ x : Ω, ev x r = 0) → r = 0) ∧
      ∃ f : M →ₗ[R] L,
        (∀ g : M → L, (solves (algebraMap R L) g ↔ g = ⇑f)) ∧
        ∀ x₀ : Ω, ∃ (p : R) (y : M →ₗ[R] R),
          p ≠ 0 ∧ ev x₀ p ≠ 0 ∧
          (∀ t : M, algebraMap R L (y t) = algebraMap R L p * f t) ∧
          ∀ (x : Ω) (u : M → ℂ), solves (ev x) u →
            ∀ t : M, ev x (y t) = ev x p * u t) := by
  intro n Ω R L _ _ _ _ _ e ev M _ _ _ I m b ho hn hx he solves hs
  have hd := TMSp.dense n Ω R e ev ho hn hx he
  refine ⟨hd, TMSp.assemble M m b ev hn.to_subtype hd L hs ?_⟩
  intro x₀
  have surj : Function.Surjective (ev x₀) := by
    intro c
    exact ⟨e (AddMonoidAlgebra.single 0 c), by rw [he]; simp⟩
  obtain ⟨p,hp,hk⟩ := TMSp.kill M m b (ev x₀) surj (hs x₀)
  obtain ⟨y,hy,hz⟩ := TMSp.multiple M m b ev hd p hk hs
  exact ⟨p,y,hp,hk,hy,hz⟩
