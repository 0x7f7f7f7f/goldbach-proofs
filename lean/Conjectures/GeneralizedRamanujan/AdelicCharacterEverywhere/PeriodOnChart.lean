import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.GlobalPeriodToLocalGeneric
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.StrongApproximation

open IsDedekindDomain
namespace ResearchSupport.Defs.Ramanujan
noncomputable section
open MeasureTheory

/-- On any affine chart omitting just the chosen place, the density
hypothesis in globalPeriodToLocalGeneric is now a theorem. The data still
include the actual adelic representation, a realization of its local
factor, the compact unipotent quotient and the pinned root formulas.
This statement does not assert existence of a chart or of these data. -/
theorem periodToGenericOnChart
    {ι : Type} [DecidableEq ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : AdelicGroup K →* Module.End ℂ U) (N : Subgroup (AdelicGroup K))
    (Γ : Subgroup N) (ψ : N →* ℂˣ) (e : U →ₗ[ℂ] ℂ)
    [MeasurableSpace (N ⧸ Γ)] [MeasurableConstSMul N (N ⧸ Γ)]
    [CompactSpace (N ⧸ Γ)] [OpensMeasurableSpace (N ⧸ Γ)]
    (μ : Measure (N ⧸ Γ)) [SMulInvariantMeasure N (N ⧸ Γ) μ] [IsFiniteMeasureOnCompacts μ]
    (hψ : Γ ≤ ψ.ker) (hc : Continuous ψ)
    (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (hs : ∀ x, SmoothVector ρ x) (hi : SmoothIrreducible ρ)
    (hn : ∃ x, (∫ q, integrand ρ N Γ ψ e x q ∂μ) ≠ 0)
    (v : ι) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G v →* Module.End ℂ V) (ho : OccursAt K v ρ π)
    {R F k : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
    [IsFractionRing R F] [Field k] [Algebra F k] [TopologicalSpace k]
    (χ : FiniteAdeleRing R F × k → ℂˣ) (hcont : Continuous χ)
    (ha : ∀ x y, χ (x + y) = χ x * χ y)
    (hd : ∀ t, χ (diagonalAt R F k t) = 1) (hne : ∃ x, χ x ≠ 1)
    {I : Type} {E : I → Type} [∀ i, Field (E i)] [∀ i, Algebra k (E i)]
    [∀ i, FiniteDimensional k (E i)] [∀ i, Algebra.IsSeparable k (E i)]
    (root : ∀ i, E i → N.comap (atPlace K v))
    (a : ∀ i, E i) (hna : ∀ i, a i ≠ 0)
    (hr : ∀ i x, ψ ((atPlace K v).subgroupComap N (root i x)) =
      χ (placeInclusion R F k (Algebra.trace k (E i) (a i * x)))) :
    GenericAlong π (N.comap (atPlace K v)) (ψ.comp ((atPlace K v).subgroupComap N)) root := by
  apply globalPeriodToLocalGeneric K ρ N Γ ψ e μ hψ hc he hs hi hn v π ho
    (placeInclusion R F k) (diagonalAt R F k).range χ hcont ha _ hne
    diagonalPlusPlace root a hna hr
  rintro _ ⟨t,rfl⟩
  exact hd t

end
end ResearchSupport.Defs.Ramanujan
