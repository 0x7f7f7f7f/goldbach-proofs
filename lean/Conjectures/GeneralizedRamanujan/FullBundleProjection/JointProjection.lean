import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U I : Type} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
variable (T : I → Module.End ℂ U) (hc : ∀ i j, Commute (T i) (T j))

def jointSpace (c : I → ℂ) := ⨅ i, (T i).maxGenEigenspace (c i)

omit [Module.Finite ℂ U] in
theorem memJoint (c : I → ℂ) (x : U) : x ∈ jointSpace T c ↔ JointVector T c x := by
  simp only [jointSpace,Submodule.mem_iInf,Module.End.mem_maxGenEigenspace,JointVector]

include hc in
theorem jointTotal : ⨆ c, jointSpace T c = ⊤ :=
  Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    T (fun i j _ => hc i j) (fun i => (T i).iSup_maxGenEigenspace_eq_top)

include hc in
theorem jointSpan : SpannedByJoint T := by
  apply top_unique
  rw [← jointTotal T hc]
  exact iSup_le fun c x hx => Submodule.subset_span ⟨c,(memJoint T c x).mp hx⟩

include hc in
theorem jointProject (c : I → ℂ) : ∃! P, JointProjection T c P := by
  classical
  have hi : iSupIndep (jointSpace T) :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
      (fun i j => Module.End.mapsTo_maxGenEigenspace_of_comm (hc j i))
  let L := ⨆ b : I → ℂ, ⨆ _ : b ≠ c, jointSpace T b
  have inc (b : I → ℂ) (hb : b ≠ c) : jointSpace T b ≤ L :=
    le_iSup_of_le b (le_iSup_of_le hb le_rfl)
  have he : IsCompl (jointSpace T c) L := by
    refine ⟨hi c,?_⟩
    rw [codisjoint_iff_le_sup,← jointTotal T hc]
    apply iSup_le
    intro b
    by_cases h : b = c
    · rw [h]; exact le_sup_left
    · exact (inc b h).trans le_sup_right
  let P := (jointSpace T c).projection L he
  have hp : JointProjection T c P := by
    refine ⟨fun x => (memJoint T c _).mp (Submodule.projection_apply_mem he x),?_,?_⟩
    · intro x hx
      exact Submodule.projection_apply_of_mem_left he ((memJoint T c x).mpr hx)
    · intro b hb x hx
      exact (Submodule.projection_apply_eq_zero_iff he).mpr (inc b hb ((memJoint T b x).mpr hx))
  exact ⟨P,hp,fun _ h => projectionUnique (jointSpan T hc) h hp⟩

omit [Module.Finite ℂ U] in
theorem projectCommutes (hs : SpannedByJoint T) (c : I → ℂ) (P : Module.End ℂ U)
    (hp : JointProjection T c P) (S : Module.End ℂ U) (hS : ∀ i, Commute S (T i)) :
    Commute P S := by
  have stable (b : I → ℂ) (x : U) (hx : JointVector T b x) : JointVector T b (S x) := by
    rw [← memJoint,jointSpace,Submodule.mem_iInf] at hx ⊢
    exact fun i => Module.End.mapsTo_maxGenEigenspace_of_comm (hS i).symm (b i) (hx i)
  change P*S = S*P
  ext x
  have hx : x ∈ Submodule.span ℂ {x | ∃ ν, JointVector T ν x} :=
    hs.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℂ U))
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,hb⟩ := hv
    change P (S v) = S (P v)
    by_cases h : b = c
    · subst b; rw [hp.2.1 _ (stable c _ hb),hp.2.1 _ hb]
    · rw [hp.2.2 _ h _ (stable b _ hb),hp.2.2 _ h _ hb,map_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,map_add,hx,hy]
  | smul a x _ hx => rw [map_smul,map_smul,hx]

end
end ResearchSupport.Defs.Ramanujan.C3
