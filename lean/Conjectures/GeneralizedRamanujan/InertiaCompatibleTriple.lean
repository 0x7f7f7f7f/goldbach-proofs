import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.CompatibleTriple

theorem Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple :
  (by
  classical
  exact ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L]
    (S : LieSubalgebra ℂ L) [LieAlgebra.IsKilling ℂ S]
    (I : Type) [Group I] [Fintype I] (ι : I → L ≃ₗ⁅ℂ⁆ L)
    (σ : L ≃ₗ⁅ℂ⁆ L) (τ : Equiv.Perm I) (z : ℂˣ) (e : L),
    (∀ i j v, ι i (ι j v) = ι (i*j) v) →
    (∀ i v, σ (ι i v) = ι (τ i) (σ v)) →
    Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap →
    σ e = (z : ℂ) • e → (∀ i, ι i e = e) →
    e ∈ S → IsNilpotent (LieAlgebra.ad ℂ L e) →
    ∃ h f, (IsSl2Triple h e f ∨ (e = 0 ∧ h = 0 ∧ f = 0)) ∧
      σ h = h ∧ σ f = (↑z⁻¹ : ℂ) • f ∧ ∀ i, ι i h = h ∧ ι i f = f) := by
  intro L _ _ _ S _ I _ _ ι σ τ z e
  exact ResearchSupport.Defs.Ramanujan.tripleInAmbient L S I ι σ τ z e
