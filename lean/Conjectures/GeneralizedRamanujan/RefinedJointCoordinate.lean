import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords

/- EDGE II V1 item 2 and IV C3. Compare a single excursion word before projection. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U I : Type} [AddCommGroup U] [Module ℂ U]
  {T : I → Module.End ℂ U} {χ : I → ℂ} {P : Module.End ℂ U}

theorem joint_coordinate_split (hs : SpannedByJoint T) (hp : JointProjection T χ P)
    (i : I) (x : U) :
    ∃ y ∈ (T i).maxGenEigenspace (χ i),
      x - y ∈ (⨆ b, ⨆ _ : b ≠ χ i, (T i).maxGenEigenspace b) ∧ P x = P y := by
  have hx : x ∈ Submodule.span ℂ {z | ∃ μ, JointVector T μ z} := by
    rw [show Submodule.span ℂ {z | ∃ μ, JointVector T μ z} = ⊤ from hs]
    trivial
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨μ,hμ⟩ := hz
    have hm : z ∈ (T i).maxGenEigenspace (μ i) := by
      rw [Module.End.mem_maxGenEigenspace]; exact hμ i
    by_cases he : μ i = χ i
    · exact ⟨z,he ▸ hm,by simp,rfl⟩
    · refine ⟨0,Submodule.zero_mem _,?_,?_⟩
      · rw [sub_zero]
        exact Submodule.mem_iSup_of_mem (μ i) (Submodule.mem_iSup_of_mem he hm)
      · rw [hp.2.2 μ (fun h => he (congrFun h i)) z hμ,map_zero]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hx,px⟩ := hx
    obtain ⟨v,hv,hy,py⟩ := hy
    refine ⟨u+v,add_mem hu hv,?_,by rw [map_add,px,py,map_add]⟩
    rw [add_sub_add_comm]
    exact add_mem hx hy
  | smul a x _ hx =>
    obtain ⟨u,hu,hx,px⟩ := hx
    refine ⟨a • u,Submodule.smul_mem _ a hu,?_,by rw [map_smul,px,map_smul]⟩
    rw [← smul_sub]
    exact Submodule.smul_mem _ a hx

end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U I : Type} [AddCommGroup U] [Module ℂ U]
  {T : I → Module.End ℂ U} {χ : I → ℂ} {P : Module.End ℂ U}

theorem joint_coordinate_value (hs : SpannedByJoint T) (hp : JointProjection T χ P)
    (i : I) (x : U) (hx : P x ≠ 0) (c : ℂ)
    (he : x ∈ (T i).maxGenEigenspace c) : c = χ i := by
  by_contra hc
  obtain ⟨y,hy,hz,eq⟩ := joint_coordinate_split hs hp i x
  let Z := ⨆ b, ⨆ _ : b ≠ χ i, (T i).maxGenEigenspace b
  have h : x ∈ Z := Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc he)
  have h' : y ∈ Z := by simpa using Z.sub_mem h hz
  have h0 := Submodule.disjoint_def.mp ((T i).independent_maxGenEigenspace (χ i)) y hy h'
  exact hx (eq.trans (by rw [h0,map_zero]))

theorem joint_coordinate_scalar (hs : SpannedByJoint T) (hp : JointProjection T χ P)
    (i : I) (x : U) (hx : P x ≠ 0) (c : ℂ) (he : T i x = c • x) : c = χ i := by
  apply joint_coordinate_value hs hp i x hx c
  rw [Module.End.mem_maxGenEigenspace]
  exact ⟨1,by simp [he]⟩

end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {U I : Type} [AddCommGroup U] [Module ℂ U]
  {T : I → Module.End ℂ U} {χ : I → ℂ} {P : Module.End ℂ U}

theorem joint_coordinate_refined {V : Type} [AddCommGroup V] [Module ℂ V]
    (hs : SpannedByJoint T) (hp : JointProjection T χ P)
    (i : I) (x : U) (hx : P x ≠ 0) (f : U →ₗ[ℂ] V) (hf : Function.Injective f)
    (S : Module.End ℂ V) (he : ∀ u, f (T i u) = S (f u)) (c : ℂ)
    (hc : f x ∈ S.maxGenEigenspace c) : c = χ i := by
  apply joint_coordinate_value hs hp i x hx c
  rw [Module.End.mem_maxGenEigenspace] at hc ⊢
  obtain ⟨k,hk⟩ := hc
  refine ⟨k,hf ?_⟩
  have eq (j : ℕ) : f (((T i - c • 1)^j) x) = ((S - c • 1)^j) (f x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
      simp only [LinearMap.sub_apply,LinearMap.smul_apply,one_apply_eq_self,map_sub,
        map_smul,he,ih]
  rw [eq,hk,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.RefinedJointCoordinate :
  (by
  classical
  exact ∀ (I U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] (T : I → Module.End ℂ U) (χ : I → ℂ) (P : Module.End ℂ U), ResearchSupport.Defs.Ramanujan.C3.SpannedByJoint T → ResearchSupport.Defs.Ramanujan.C3.JointProjection T χ P → ∀ (i : I) (x : U), P x ≠ 0 → ∀ (f : U →ₗ[ℂ] V), Function.Injective f → ∀ (S : Module.End ℂ V), (∀ u, f (T i u) = S (f u)) → ∀ c : ℂ, f x ∈ S.maxGenEigenspace c → c = χ i) := by
  classical
  intro I U V _ _ _ _ T χ P hs hp i x hx f hf S he c hc
  exact ResearchSupport.Defs.Ramanujan.C3.joint_coordinate_refined hs hp i x hx f hf S he c hc
