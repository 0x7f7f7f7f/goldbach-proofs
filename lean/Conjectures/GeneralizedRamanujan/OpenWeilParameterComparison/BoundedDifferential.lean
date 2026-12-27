import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.LowerScaling
import Conjectures.GeneralizedRamanujan.MonodromyComparison.MonodromyOrbit
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
variable {W : Type} [Group W] {J G : Subgroup (Module.End ℂ V)ˣ}
  {r : W →* G} {z : W →* ℂˣ} {ψ : W × SL →* G}

theorem boundedDifferential (L : Submodule ℂ (Module.End ℂ V))
    (hl : ∀ a ∈ L, ∀ b ∈ L, weightOp a b ∈ L)
    (hg : ∀ u ∈ G, ∀ a ∈ L, conjMap u a ∈ L)
    (N : monodromySpace L (G.subtype.comp r) (z^2))
    (p : TripleRealization J G r z N.val ψ)
    (hb : BoundedAdjoint (weilUnits ψ)) (w : W) (hw : ‖(z w : ℂ)‖ < 1)
    (B : monodromySpace L (G.subtype.comp r) (z^2)) :
    ∃ Y ∈ L, (∀ a, Commute (r a).val.val Y) ∧ Y*N.val-N.val*Y = B.val := by
  let D := monodromySpace L (G.subtype.comp r) (z^2)
  let E := weightOp N.val
  let F := weightOp p.f
  have hf : p.f ∈ L := by
    rw [lowerReflect p]
    exact hg _ (ψ (1,reflectRoot)).property _ (L.neg_mem N.property.1)
  have wt (x : D) (a : W) : conjMap (r a).val x.val = (z a : ℂ)^2 • x.val :=
    x.property.2 a
  have fix (x : D) (a : W) : conjMap (r a).val (F x.val) = F x.val := by
    unfold F
    rw [conjWeight,lowerScale p,wt x a,map_smul]
    change (z a : ℂ)^2 • ((((z a : ℂ)^2)⁻¹ • p.f)*x.val - x.val*(((z a : ℂ)^2)⁻¹ • p.f)) = _
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub,smul_inv_smul₀ (pow_ne_zero 2 (z a).ne_zero)]
    rfl
  have stable (x : Module.End ℂ V) (hx : x ∈ D) : E (F x) ∈ D := by
    refine ⟨hl _ N.property.1 _ (hl _ hf _ hx.1),fun a => ?_⟩
    change conjMap (r a).val (weightOp N.val (F x)) = (z a : ℂ)^2 • E (F x)
    rw [conjWeight,fix ⟨x,hx⟩ a,wt N a]
    change ((z a : ℂ)^2 • N.val)*F x - F x*((z a : ℂ)^2 • N.val) = _
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    rfl
  let T : Module.End ℂ D := (E.comp F).restrict stable
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero T).mpr
    intro x hx
    obtain ⟨ef,eh,hf⟩ := adjointRelations p
    have hh : E (F x.val) = 0 := congrArg Subtype.val hx
    exact Subtype.ext (noLowest p hb w hw x.val (wt x) (efKernel _ _ _ ef eh hf _ hh))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective inj B
  have he : N.val * F x.val - F x.val * N.val = B.val := congrArg Subtype.val hx
  refine ⟨-F x.val,L.neg_mem (hl _ hf _ x.property.1),fun a => ?_,?_⟩
  · have eq := fix x a
    rw [conj_apply] at eq
    change (r a).val.val * (-F x.val) = (-F x.val) * (r a).val.val
    rw [mul_neg,neg_mul]
    congr 1
    exact (by simpa [mul_assoc] using congrArg (fun y => y * (r a).val.val) eq)
  · rw [neg_mul,mul_neg,← he]; abel

end
end ResearchSupport.Defs.Ramanujan.Integration
