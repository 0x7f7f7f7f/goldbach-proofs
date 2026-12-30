import Mathlib

set_option maxHeartbeats 1360000 in
theorem Conjectures.LanglandsBridges.DanusDenseInertiaNormalClosure : (by
  classical
  exact
    ∀ (Γ H : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
      [Group H] [TopologicalSpace H] [T1Space H]
      (W N : Subgroup Γ) [N.Normal] (S : Set Γ) (ρ : ↥W →* H),
      Dense (W : Set Γ) → N ≤ W → S ⊆ N →
      IsClosed (N : Set Γ) → ContinuousOn ρ {x : ↥W | x.val ∈ N} →
      (∀ x : ↥W, x.val ∈ S → ρ x = 1) →
      (Subgroup.normalClosure S).topologicalClosure ≤ ρ.ker.map W.subtype) := by
  classical
  intro Γ H _ _ _ _ _ _ W N _ S ρ hd hn hs hc hρ hz
  let j := Subgroup.inclusion hn
  let M := (ρ.comp j).ker
  let K := M.map N.subtype
  have hcont : Continuous (ρ.comp j) := by
    have cj : Continuous j := by
      change Continuous (fun x : N => (⟨x.val,hn x.property⟩ : W))
      exact continuous_subtype_val.subtype_mk _
    exact hρ.comp_continuous cj (fun x => x.property)
  have hcl : IsClosed (K : Set Γ) := by
    have hM : IsClosed (M : Set N) := (isClosed_singleton (x := (1:H))).preimage hcont
    exact hc.isClosedMap_subtype_val _ hM
  have hK : Subgroup.normalClosure S ≤ K := by
    rw [Subgroup.normalClosure,Subgroup.closure_le]
    intro x hx
    obtain ⟨a,ha,hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g,rfl⟩ := isConj_iff.mp hax
    let F := fun w : Γ => w * a * w⁻¹
    have hf : Continuous F := by unfold F; fun_prop
    have sub : (W : Set Γ) ⊆ F ⁻¹' (K : Set Γ) := by
      intro w hw
      have h1 : w*a*w⁻¹ ∈ N := Subgroup.Normal.conj_mem a (hs ha) w
      refine ⟨⟨_,h1⟩,?_,rfl⟩
      let b : W := ⟨w,hw⟩
      let t : W := ⟨a,hn (hs ha)⟩
      change ρ (b*t*b⁻¹) = 1
      rw [map_mul,map_mul,map_inv,hz t ha,mul_one,mul_inv_cancel]
    exact closure_minimal sub (hcl.preimage hf) (hd g)
  have le : (Subgroup.normalClosure S).topologicalClosure ≤ K :=
    closure_minimal hK hcl
  intro x hx
  obtain ⟨y,hy,rfl⟩ := le hx
  exact ⟨j y,hy,rfl⟩
