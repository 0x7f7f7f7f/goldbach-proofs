import Mathlib
import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LocalWD
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyLines
import Conjectures.GeneralizedRamanujan.TangentLinearSpace
section SourceTwistedMonodromySpace
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Integration
variable {V W : Type} [AddCommGroup V] [Module ℂ V]
    [Group W] [TopologicalSpace W] {B : DualFrame W V} {D : WeilFrame W}
    (P Q : LocalWD D B)

def LocalWD.twisted (Y : Module.End ℂ V) : Prop :=
  Tangent B.J Y ∧ ∀ w, conjMap (P.r w).val Y = (D.half w : ℂ)^2 • Y

def LocalWD.openOrbit : Prop :=
  ∃ q : MatrixPolynomial (Module.End ℂ V), atMatrix q P.N ≠ 0 ∧
    ∀ Y, P.twisted Y → atMatrix q Y ≠ 0 →
      ∃ a : B.G, a.val ∈ B.J ∧ (∀ w, a * P.r w * a⁻¹ = P.r w) ∧ conjMap a.val P.N = Y

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTwistedMonodromySpace
namespace ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open Module Integration
noncomputable section
variable {W V : Type} [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {D : WeilFrame W} {B : DualFrame W V} (Q : LocalWD D B)

omit [FiniteDimensional ℂ V] in
theorem open_zero (hop : Q.openOrbit) (hz : Q.N = 0) (X : End ℂ V)
    (hw : ∀ t : ℂ, Q.twisted (t • X)) : X = 0 := by
  obtain ⟨q,hq,ho⟩ := hop
  rw [hz] at hq
  obtain ⟨f,hf⟩ := restrictLine q 0 X
  have hn : f * Polynomial.X ≠ 0 := by
    apply mul_ne_zero _ Polynomial.X_ne_zero
    intro e
    exact hq (by simpa [e] using (hf 0).symm)
  obtain ⟨t,ht⟩ := (Polynomial.finite_setOfPred_isRoot hn).exists_notMem
  change (f * Polynomial.X).eval t ≠ 0 at ht
  rw [Polynomial.eval_mul,hf,smul_zero,zero_add,Polynomial.eval_X,mul_ne_zero_iff] at ht
  obtain ⟨g,_,_,he⟩ := ho _ (hw t) ht.1
  rw [hz,map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left ht.2
end
end ResearchSupport.Defs.Ramanujan.C3.SplitSatake
open ResearchSupport.Defs.Ramanujan.C3 ResearchSupport.Defs.Ramanujan.C3.SplitSatake
theorem Conjectures.GeneralizedRamanujan.ZeroOrbitCriterion : (by
  classical
  exact ∀ (W V : Type) [Group W] [TopologicalSpace W] [AddCommGroup V] [Module ℂ V]
    (D : ResearchSupport.Defs.Ramanujan.C3.WeilFrame W) (B : ResearchSupport.Defs.Ramanujan.C3.DualFrame W V) (Q : ResearchSupport.Defs.Ramanujan.C3.LocalWD D B),
    Q.N = 0 →
    ((∃ q : ResearchSupport.Defs.Ramanujan.MatrixPolynomial (Module.End ℂ V),
      ResearchSupport.Defs.Ramanujan.atMatrix q Q.N ≠ 0 ∧
      ∀ Y : Module.End ℂ V, (ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J Y ∧
        ∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (Q.r w).val Y = (D.half w : ℂ)^2 • Y) →
        ResearchSupport.Defs.Ramanujan.atMatrix q Y ≠ 0 →
        ∃ a : B.G, a.val ∈ B.J ∧ (∀ w, a * Q.r w * a⁻¹ = Q.r w) ∧ ResearchSupport.Defs.Ramanujan.Integration.conjMap a.val Q.N = Y) ↔
    (∀ X : Module.End ℂ V, ResearchSupport.Defs.Ramanujan.Integration.Tangent B.J X →
       (∀ w, ResearchSupport.Defs.Ramanujan.Integration.conjMap (Q.r w).val X = (D.half w : ℂ)^2 • X) → X = 0))) := by
  intro W V _ _ _ _ D B Q hz
  change Q.openOrbit ↔ _
  constructor
  · intro op X ht he
    apply open_zero Q op hz
    intro t
    obtain ⟨L,hL⟩ := Conjectures.GeneralizedRamanujan.TangentLinearSpace (Module.End ℂ V) B.J
    refine ⟨(hL _).mp (L.smul_mem t ((hL _).mpr ht)),fun w => ?_⟩
    rw [map_smul,he,smul_comm]
  intro h
  refine ⟨1,by simp [ResearchSupport.Defs.Ramanujan.atMatrix],?_⟩
  intro Y hy _
  refine ⟨1,B.J.one_mem,fun w => by simp,?_⟩
  rw [hz,map_zero,h Y hy.1 hy.2]
