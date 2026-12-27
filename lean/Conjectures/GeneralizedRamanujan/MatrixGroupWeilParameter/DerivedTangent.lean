import Conjectures.GeneralizedRamanujan.MatrixGroupWeilParameter.MatrixWeilLift
import Conjectures.GeneralizedRamanujan.TangentLinearSpace
import Conjectures.GeneralizedRamanujan.TangentCommutator
import Conjectures.GeneralizedRamanujan.TangentConjugation
import Conjectures.GeneralizedRamanujan.SemisimpleConjugation

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing
variable {V : Type} [AddCommGroup V] [Module ℂ V] (G : Subgroup (Module.End ℂ V)ˣ)

def derivedSpace : Submodule ℂ (Module.End ℂ V) :=
  Submodule.span ℂ {a | ∃ x y, Tangent G x ∧ Tangent G y ∧ a = x*y - y*x}

theorem derivedTangent (x : Module.End ℂ V) (hx : x ∈ derivedSpace G) : Tangent G x := by
  obtain ⟨S,hS⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) G
  apply (hS x).mp
  have h : derivedSpace G ≤ S := by
    apply Submodule.span_le.mpr
    rintro a ⟨u,v,hu,hv,rfl⟩
    exact (hS _).mpr (Conjectures.GeneralizedRamanujan.TangentCommutator _ G u v hu hv)
  exact h hx

def derivedLie : LieSubalgebra ℂ (Module.End ℂ V) where
  toSubmodule := derivedSpace G
  lie_mem' := fun {x y} hx hy =>
    Submodule.subset_span ⟨x,y,derivedTangent G x hx,derivedTangent G y hy,rfl⟩

theorem derivedConjugation (u : (Module.End ℂ V)ˣ) (hu : ∀ g ∈ G, u*g*u⁻¹ ∈ G)
    (x : Module.End ℂ V) (hx : x ∈ derivedSpace G) : conjMap u x ∈ derivedSpace G := by
  have ht (a : Module.End ℂ V) (ha : Tangent G a) : Tangent G (conjMap u a) :=
    Conjectures.GeneralizedRamanujan.TangentConjugation _ G u hu a ha
  have h : derivedSpace G ≤ (derivedSpace G).comap (conjMap u) := by
    apply Submodule.span_le.mpr
    rintro a ⟨b,c,hb,hc,rfl⟩
    exact Submodule.subset_span ⟨_,_,ht b hb,ht c hc,conj_bracket u b c⟩
  exact h hx

theorem derivedStable (u : (Module.End ℂ V)ˣ) (hu : u ∈ G)
    (x : Module.End ℂ V) (hx : x ∈ derivedLie G) : conjMap u x ∈ derivedLie G :=
  derivedConjugation G u (fun _ hg => G.mul_mem (G.mul_mem hu hg) (G.inv_mem hu)) x hx

end
end ResearchSupport.Defs.Ramanujan.Integration
