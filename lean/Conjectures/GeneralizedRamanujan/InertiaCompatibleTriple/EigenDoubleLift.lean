import Conjectures.GeneralizedRamanujan.InertiaCompatibleTriple.DoubleBracketLift

namespace ResearchSupport.Defs.Ramanujan
noncomputable section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L]

theorem eigenDoubleLift (e : L) (σ : L ≃ₗ⁅ℂ⁆ L) (z : ℂˣ)
    (hs : Module.End.IsSemisimple σ.toLinearEquiv.toLinearMap) (hz : σ e = (z : ℂ) • e)
    (hl : ∃ a : L, ⁅e, ⁅e,a⁆⁆ = (-2 : ℂ) • e) :
    ∃ x : L, ⁅e, ⁅e,x⁆⁆ = (-2 : ℂ) • e ∧ (z : ℂ) • σ x = x := by
  let T : Module.End ℂ L := σ.toLinearEquiv.toLinearMap
  let D := (LieAlgebra.ad ℂ L e) ^ 2
  have cov (x : L) : σ (D x) = (z : ℂ) • (z : ℂ) • D (σ x) := by
    change σ ⁅e, ⁅e,x⁆⁆ = (z : ℂ) • (z : ℂ) • ⁅e, ⁅e,σ x⁆⁆
    rw [LieEquiv.map_lie, LieEquiv.map_lie, hz, smul_lie, smul_lie, lie_smul]
  have hi : LinearMap.ker D ∈ T.invtSubmodule := by
    intro x hx
    have hc := cov x
    rw [LinearMap.mem_ker.mp hx, map_zero] at hc
    exact LinearMap.mem_ker.mpr ((smul_eq_zero_iff_right (Units.ne_zero z)).mp
      ((smul_eq_zero_iff_right (Units.ne_zero z)).mp hc.symm))
  obtain ⟨S,hS,hc⟩ := Module.End.isSemisimple_iff.mp hs _ hi
  obtain ⟨a,ha⟩ := hl
  obtain ⟨b,hb,x,hx,rfl⟩ := Submodule.mem_sup.mp
    (show a ∈ LinearMap.ker D ⊔ S by rw [hc.sup_eq_top]; trivial)
  have he : D x = (-2 : ℂ) • e := by
    change D (b+x) = _ at ha
    rwa [map_add, LinearMap.mem_ker.mp hb, zero_add] at ha
  refine ⟨x,he,?_⟩
  have hk : (z : ℂ) • σ x - x ∈ LinearMap.ker D := by
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_smul]
    apply (smul_right_injective L (Units.ne_zero z))
    dsimp only
    rw [← cov, he, map_smul, hz, smul_comm]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp hc.disjoint _ hk
    (S.sub_mem (S.smul_mem _ (hS hx)) hx))

end
end ResearchSupport.Defs.Ramanujan
