import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords

namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Field
variable {F V : Type} [Field F] [AddCommGroup V] [Module ℂ V]

abbrev Place (F : Type) [Field F] :=
  {v : ValuationSubring F // IsDiscreteValuationRing v}

def Above (v : Place F) (A : ValuationSubring (AlgebraicClosure F)) : Prop :=
  A.comap (algebraMap F (AlgebraicClosure F)) = v.val

def UnramifiedAt {H : Type} [Group H] (σ : absoluteGaloisGroup F →* H) (v : Place F) : Prop :=
  ∀ A : ValuationSubring (AlgebraicClosure F), Above v A →
    ∀ g : A.inertiaSubgroup F, σ g.val.val = 1

/-- Global labels use the ℓ-adic topology before passage to the fixed
complex realization. The local unitary degree twist is not part of σ. -/
structure GlobalLabel (F : Type) [Field F] (ℓ : ℕ) [Fact ℓ.Prime]
    (ι : PadicAlgCl ℓ ≃+* ℂ) (B : DualFrame (absoluteGaloisGroup F) V) where
  different : ringChar F ≠ ℓ
  σ : absoluteGaloisGroup F →* B.G
  overAction : ∀ a, B.proj (σ a) = B.action a
  continuous : ∀ x : V, ∀ l : V →ₗ[ℂ] ℂ, Continuous fun a => ι.symm (l ((σ a).val.val x))
  semisimple : Representation.IsSemisimpleRepresentation ((Units.coeHom _).comp (B.G.subtype.comp σ) :
    Representation ℂ (absoluteGaloisGroup F) V)
  ramification : Set.Finite {v : Place F | ¬ UnramifiedAt σ v}

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  {B : DualFrame (absoluteGaloisGroup F) V}

def CompatibleAtLevel {U M : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup M] [Module ℂ M]
    (T : ExcursionWord (absoluteGaloisGroup F) B.G B.J → Module.End ℂ U)
    (j : M →ₗ[ℂ] U) (s : GlobalLabel F ℓ ι B) : Prop :=
  OccursOnFullSum T j s.σ

theorem unramifiedInertia (s : GlobalLabel F ℓ ι B) (v : Place F)
    (hu : UnramifiedAt s.σ v) (A : ValuationSubring (AlgebraicClosure F))
    (ha : Above v A) (g : A.inertiaSubgroup F) :
    (s.σ g.val.val).val.val = 1 := by rw [hu A ha g]; rfl

end
end ResearchSupport.Defs.Ramanujan.C3
