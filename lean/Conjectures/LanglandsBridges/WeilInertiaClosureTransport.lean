import Mathlib

theorem Conjectures.LanglandsBridges.WeilInertiaClosureTransport : (by
  classical
  exact
    ∀ (W Γ : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
      [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
      (j : W →* Γ) (d : W →* Multiplicative ℤ) (S : Set W),
      Continuous j → DenseRange j → Function.Injective j → Continuous d →
      IsCompact (d.ker : Set W) → S ⊆ d.ker →
      let N := (Subgroup.normalClosure S).topologicalClosure
      let M := (Subgroup.normalClosure (j '' S)).topologicalClosure
      N ≤ d.ker ∧ IsCompact (N : Set W) ∧ N.map j = M ∧ M.comap j = N ∧
      ∃ e : ↥N ≃ₜ* ↥M, ∀ x, (e x).val = j x.val) := by
  classical
  intro W Γ _ _ _ _ _ _ _ j d S hj dense inj hd hk hs N M
  have below : N ≤ d.ker := by
    apply Subgroup.topologicalClosure_minimal
    · exact Subgroup.normalClosure_le_normal hs
    exact isClosed_eq hd continuous_const
  have hN : IsClosed (N : Set W) := Subgroup.isClosed_topologicalClosure _
  have compact : IsCompact (N : Set W) := hk.of_isClosed_subset hN below
  have closed : IsClosed (N.map j : Set Γ) := (compact.image hj).isClosed
  haveI nn : N.Normal := Subgroup.is_normal_topologicalClosure _
  haveI nm : (N.map j).Normal := by
    constructor
    rintro _ ⟨x,hx,rfl⟩ g
    refine dense.induction_on (p := fun z => z * j x * z⁻¹ ∈ N.map j) g ?_ ?_
    · exact closed.preimage ((continuous_id.mul continuous_const).mul continuous_id.inv)
    intro a
    exact ⟨a*x*a⁻¹,nn.conj_mem _ hx a,by simp⟩
  have eq : N.map j = M := by
    apply le_antisymm
    · apply Subgroup.map_le_iff_le_comap.mpr
      apply Subgroup.topologicalClosure_minimal
      · exact Subgroup.map_le_iff_le_comap.mp
          ((Subgroup.map_normalClosure_le S j).trans (Subgroup.le_topologicalClosure _))
      exact (Subgroup.isClosed_topologicalClosure _).preimage hj
    · apply Subgroup.topologicalClosure_minimal _ _ closed
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure hx),rfl⟩
  refine ⟨below,compact,eq,by rw [← eq,N.comap_map_eq_self_of_injective inj],?_⟩
  let f : N →* M :=
    { toFun := fun x => ⟨j x.val,by rw [← eq]; exact ⟨x,x.property,rfl⟩⟩
      map_one' := Subtype.ext j.map_one
      map_mul' := fun a b => Subtype.ext (j.map_mul a b) }
  have bij : Function.Bijective f := by
    refine ⟨fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),?_⟩
    rintro ⟨y,hy⟩
    rw [← eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hx⟩,rfl⟩
  let e := MulEquiv.ofBijective f bij
  haveI : CompactSpace N := isCompact_iff_compactSpace.mp compact
  have ec : Continuous e := (hj.comp continuous_subtype_val).subtype_mk _
  let home := e.toEquiv.toHomeomorphOfContinuousClosed ec ec.isClosedMap
  exact ⟨{e with continuous_toFun := ec, continuous_invFun := home.symm.continuous},fun _ => rfl⟩
