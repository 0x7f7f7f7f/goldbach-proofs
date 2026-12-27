import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.GlobalCharacter
open MeasureTheory
namespace ResearchSupport.Defs.Ramanujan
noncomputable section

variable {F : Type} [Field F] [DecidableEq (Place F)]

/-- A unitary adelic character, trivial on the whole rational diagonal. -/
structure GlobalAdditive (k F : Type) [Field k] [Finite k] [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] where
  value : Adeles F → ℂˣ
  continuous : Continuous value
  add : ∀ x y, value (x + y) = value x * value y
  diagonal : ∀ a, value (globalDiagonal k a) = 1
  nontrivial : ∃ x, value x ≠ 1
  unitary : ∀ x, ‖(value x : ℂ)‖ = 1

variable {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem globalAdditiveExists (v : Place F) : Nonempty (GlobalAdditive k F) := by
  obtain ⟨χ,hc,ha,hd,hu,h⟩ := existsGlobalCharacter k v
  obtain ⟨t,ht⟩ := h v
  exact ⟨χ,hc,ha,hd,⟨_,ht⟩,hu⟩

/-- The sum of the pinned simple-root trace coordinates is encoded
by a homomorphism to the additive adele group. -/
def rootCharacter {A : Type} [Group A] (χ : GlobalAdditive k F)
    (s : A →* Multiplicative (Adeles F)) : A →* ℂˣ where
  toFun n := χ.value (s n).toAdd
  map_mul' n m := by rw [map_mul]; exact χ.add _ _
  map_one' := by
    rw [map_one]
    change χ.value 0 = 1
    simpa only [map_zero] using χ.diagonal 0

/-- Genericity for every actual occurring factor with the prescribed
pinned coordinates. The same global character and period work for all v.
The group realization and pinned root coordinates remain explicit. -/
theorem adelicPeriodDescent
    {G : Place F → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)]
    (K : ∀ i, Subgroup (G i)) [Fact (∀ i, IsOpen (K i : Set (G i)))]
    {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    (ρ : AdelicGroup K →* Module.End ℂ U) (N : Subgroup (AdelicGroup K))
    (Γ : Subgroup N) (χ : GlobalAdditive k F)
    (s : N →* Multiplicative (Adeles F)) (hsc : Continuous fun n => (s n).toAdd)
    (hrat : ∀ γ ∈ Γ, ∃ a : F, (s γ).toAdd = globalDiagonal k a)
    (e : U →ₗ[ℂ] ℂ)
    [MeasurableSpace (N ⧸ Γ)] [MeasurableConstSMul N (N ⧸ Γ)]
    [CompactSpace (N ⧸ Γ)] [OpensMeasurableSpace (N ⧸ Γ)]
    (μ : Measure (N ⧸ Γ)) [SMulInvariantMeasure N (N ⧸ Γ) μ] [IsFiniteMeasureOnCompacts μ]
    (he : ∀ γ ∈ Γ, ∀ x, e (ρ γ.val x) = e x)
    (hs : ∀ x, SmoothVector ρ x) (hi : SmoothIrreducible ρ)
    (hn : ∃ x, (∫ q, integrand ρ N Γ (rootCharacter χ s) e x q ∂μ) ≠ 0)
    (v : Place F) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : G v →* Module.End ℂ V) (ho : OccursAt K v ρ π)
    {I : Type} {E : I → Type} [∀ i, Field (E i)] [∀ i, Algebra (LocalField v) (E i)]
    [∀ i, FiniteDimensional (LocalField v) (E i)]
    [∀ i, Algebra.IsSeparable (LocalField v) (E i)]
    (root : ∀ i, E i → N.comap (atPlace K v))
    (a : ∀ i, E i) (hna : ∀ i, a i ≠ 0)
    (hr : ∀ i x, (s ((atPlace K v).subgroupComap N (root i x))).toAdd =
      singleLocal v (Algebra.trace (LocalField v) (E i) (a i * x))) :
    GenericAlong π (N.comap (atPlace K v))
      ((rootCharacter χ s).comp ((atPlace K v).subgroupComap N)) root := by
  have hψ : Γ ≤ (rootCharacter χ s).ker := by
    intro γ hγ
    obtain ⟨b,hb⟩ := hrat γ hγ
    change χ.value (s γ).toAdd = 1
    rw [hb, χ.diagonal]
  have hc : Continuous (rootCharacter χ s) := χ.continuous.comp hsc
  have hw := periodAtEveryPlace K ρ N Γ (rootCharacter χ s) e μ hψ hc he hs hi hn v π ho
  have hloc := globalCharacterEverywhere v k χ.value χ.continuous χ.add χ.diagonal χ.nontrivial
  exact genericAlongTrace π _ _ root a hna (χ.value ∘ singleLocal v) hloc
    (fun i x => congrArg χ.value (hr i x)) hw


end
end ResearchSupport.Defs.Ramanujan
