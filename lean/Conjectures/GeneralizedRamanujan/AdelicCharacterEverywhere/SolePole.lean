import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Regular
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower
open AlgebraicCurve IntermediateField
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]

theorem genusFromParameter [IsCurveOver k F] (v : AlgebraicCurve.Place k F)
    (t : F) (htr : Transcendental k t)
    (hfd : FiniteDimensional k⟮t⟯ F) (hsep : Algebra.IsSeparable k⟮t⟯ F) :
    StichtenothGenusExists k F := by
  let g := RatFunc.algEquivOfTranscendental t htr
  let e := (algebraMap k⟮t⟯ F).comp g.toRingEquiv.toRingHom
  let _ : Algebra (RatFunc k) k⟮t⟯ := g.toRingEquiv.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) F := e.toAlgebra
  let _ : IsScalarTower (RatFunc k) k⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (algebraMap k⟮t⟯ F) (g.commutes a)).symm
  have hg : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮t⟯) g.surjective
  have hf : Module.Finite (RatFunc k) F := Module.Finite.trans k⟮t⟯ F
  have hs : Algebra.IsSeparable (RatFunc k) k⟮t⟯ := by
    constructor
    intro x
    obtain ⟨z,rfl⟩ := g.surjective x
    change IsSeparable (RatFunc k) (algebraMap (RatFunc k) k⟮t⟯ z)
    exact isSeparable_algebraMap _
  have hs' : Algebra.IsSeparable (RatFunc k) F :=
    Algebra.IsSeparable.trans (RatFunc k) k⟮t⟯ F
  have _ : Nonempty (AlgebraicCurve.Place k F) := ⟨v⟩
  have _ := finiteRegular v
  exact RationalFunctionField.stichtenothGenusExists_of_ratFunc_tower k F

theorem solePoleFromGenus [IsCurveOver k F] (v : AlgebraicCurve.Place k F)
    (h : StichtenothGenusExists k F) : ∃ t, OnlyPole v.toValuationSubring t := by
  classical
  obtain ⟨_,h0,γ,D₀,hγ⟩ := h
  have _ : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  have hdeg : 0 < v.deg := Module.finrank_pos
  let n : ℤ := |γ| + (ell (0 : Divisor k F) : ℤ) + 1
  let D : Divisor k F := Finsupp.single v n
  have hbig : ell (0 : Divisor k F) < ell D := by
    have hh := hγ.isMax D
    rw [show D = Finsupp.single v n from rfl, Divisor.degree_single] at hh
    have hmul := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ v.deg by omega)
      (show 0 ≤ n by unfold n; positivity)
    rw [mul_one] at hmul
    change ell (0 : Divisor k F) < ell (Finsupp.single v n : Divisor k F)
    have hle : γ ≤ |γ| := le_abs_self γ
    unfold n at *
    omega
  have hn : ¬ LSpace D ≤ LSpace (0 : Divisor k F) := by
    intro hle
    exact not_le.mpr hbig (Submodule.finrank_mono hle)
  obtain ⟨x,hx,hx0⟩ := Set.not_subset.mp (show ¬ (LSpace D : Set F) ⊆ LSpace (0 : Divisor k F) from hn)
  have hne : x ≠ 0 := by rintro rfl; exact hx0 (Submodule.zero_mem _)
  have away (w : AlgebraicCurve.Place k F) (hw : w ≠ v) : 0 ≤ w.ord x := by
    have hh := ((mem_lSpace_iff_ord.mp hx).resolve_left hne) w
    simpa [D,Finsupp.single_eq_of_ne hw] using hh
  refine ⟨x, fun hxv => hx0 ?_, fun w hw he => ?_⟩
  · apply mem_lSpace_iff_ord.mpr
    right
    intro w
    by_cases hw : w = v
    · subst w; simpa using v.ord_nonneg_of_mem hxv
    · simpa using away w hw
  · let u := asCurvePlace k w
    exact u.mem_of_ord_nonneg hne (away u (fun h => he (congrArg AlgebraicCurve.Place.toValuationSubring h)))

theorem existsOnlyPole (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F]
    (v : ValuationSubring F) [IsDiscreteValuationRing v] : ∃ t, OnlyPole v t := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w := asCurvePlace k v
  obtain ⟨t,htr,hfd,hsep⟩ := coordinateFromLocalParameter w
  have _ := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  exact solePoleFromGenus w (genusFromParameter w t htr hfd hsep)

end
end ResearchSupport.Defs.Ramanujan
