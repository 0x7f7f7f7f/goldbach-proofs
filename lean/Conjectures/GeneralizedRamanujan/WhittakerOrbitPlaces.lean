import Mathlib
import Conjectures.GeneralizedRamanujan.WhittakerEveryFactor
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere

theorem Conjectures.GeneralizedRamanujan.WhittakerOrbitPlaces : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π →
    ∃ (U : ResearchSupport.Defs.Ramanujan.C3.GroupModel F n) (h : U.geom ≤ G.group.geom) (ψ : U.adelic →* ℂˣ),
      ResearchSupport.Defs.Ramanujan.C3.IsUnipotentRadicalOf U.geom G.borel.geom ∧ ResearchSupport.Defs.Ramanujan.C3.RegularCharacter G U ψ ∧
      (U.diagonal k).range ≤ ψ.ker ∧
      ∀ w : ResearchSupport.Defs.Ramanujan.Place F,
        Continuous (ψ.comp (ResearchSupport.Defs.Ramanujan.atPlace U.level w)) ∧
        ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
          (ρ : G.group.localPoints w →* Module.End ℂ X), ResearchSupport.Defs.Ramanujan.C3.LocalFactor G π w ρ →
          ∃ l : X →ₗ[ℂ] ℂ, l ≠ 0 ∧ (∀ u x,
            l (ρ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.localMap h w u) x) =
              (ψ (ResearchSupport.Defs.Ramanujan.atPlace U.level w u) : ℂ) * l x) ∧
            ∃ x : X, l x ≠ 0 ∧
              ∀ (E : Type) [Field E] [Algebra (RatFunc k) E] [FunctionField k E],
              let P := {b : ValuationSubring E // IsDiscreteValuationRing b}
              let K := fun b : P => b.val.valuation.Completion
              let O := fun b : P => (Valued.v (R := K b)).valuationSubring
              let A := RestrictedProduct K (fun b => (O b : Set (K b))) Filter.cofinite
              ∀ [DecidableEq P] (d : E →+* A),
              (∀ y b, (d y) b = (↑(WithVal.toVal b.val.valuation y) : K b)) →
              ∀ χ : A → ℂˣ, Continuous χ → (∀ y z, χ (y+z) = χ y * χ z) →
                (∀ y, χ (d y) = 1) → (∃ y, χ y ≠ 1) →
                ∀ (b : P) (r : K b → U.localPoints w),
                  (∀ t, ψ (ResearchSupport.Defs.Ramanujan.atPlace U.level w (r t)) =
                    χ (RestrictedProduct.singleAddMonoidHom O b t)) →
                  ∃ t, l (ρ (ResearchSupport.Defs.Ramanujan.C3.GroupModel.localMap h w (r t)) x) ≠ l x) := by
  classical
  intro k F _ _ _ _ _ n G V _ _ π hπ
  obtain ⟨U,h,ψ,hu,hr,hk,hw⟩ := Conjectures.GeneralizedRamanujan.WhittakerEveryFactor k F n G V π hπ
  refine ⟨U,h,ψ,hu,hr,hk,?_⟩
  intro w
  refine ⟨(hw w).1,?_⟩
  intro X _ _ ρ hρ
  obtain ⟨l,hl,he⟩ := (hw w).2 X ρ hρ
  obtain ⟨x,hx⟩ : ∃ x, l x ≠ 0 := by
    by_contra! hn
    exact hl (LinearMap.ext hn)
  refine ⟨l,hl,he,x,hx,?_⟩
  intro E _ _ _ P K O A dec d hd χ hc ha htr hnt b r hcomp
  obtain ⟨d',hd',hdense,_⟩ := Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere k E b
  obtain ⟨z,hz⟩ := hnt
  by_contra! hn
  apply hz
  have hclosed : IsClosed {y : A | χ y = 1} := isClosed_eq hc continuous_const
  refine closure_minimal ?_ hclosed (hdense b z)
  rintro y ⟨a,⟨e,he'⟩,t,rfl⟩
  have had : a = d e := by
    rw [← he']
    apply RestrictedProduct.ext
    intro i
    exact (hd' e i).trans (hd e i).symm
  change χ (a + RestrictedProduct.singleAddMonoidHom O b t) = 1
  rw [ha, had, htr, one_mul, ← hcomp]
  apply Units.ext
  apply mul_right_cancel₀ hx
  rw [← he, hn, Units.val_one, one_mul]
