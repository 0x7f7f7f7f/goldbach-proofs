import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.AlgebraicIntegration

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

theorem efKernel (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (x : V) (hx : E (F x) = 0) : F x = 0 := by
  obtain ⟨n,hn⟩ := rootNilpotent E H eh
  let T := F.comp (E.comp F)
  have incl : LinearMap.range F ≤ LinearMap.range T := by
    rw [LinearMap.range_le_iff_comap]
    apply top_unique
    rw [← stringSpan E H F ef eh hf n hn]
    apply Submodule.span_le.mpr
    rintro _ ⟨m,v,k,_,hv,hw,hk,rfl⟩
    change F ((F^k) v) ∈ LinearMap.range T
    by_cases h : k = m
    · subst k
      rw [← mul_apply_eq_comp,← pow_succ',lowerLast E H F ef hf v m hv hw]
      exact Submodule.zero_mem _
    let c := ((k : ℂ)+1)*((m : ℂ)-k)
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast (show k+1 ≠ 0 by omega))
      (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm h)))
    have eq : E (F ((F^k) v)) = c • (F^k) v := by
      rw [show F ((F^k) v) = (F^(k+1)) v by rw [pow_succ',mul_apply_eq_comp]]
      exact lowerFormula E H F ef hf v m hv hw k
    refine ⟨c⁻¹ • (F^k) v,?_⟩
    change F (E (F _)) = _
    rw [map_smul,map_smul,eq,inv_smul_smul₀ hc]
  have hk : LinearMap.ker F ≤ LinearMap.ker T := by
    intro v hv
    change F v = 0 at hv
    change F (E (F v)) = 0
    rw [hv,map_zero,map_zero]
  have eq : LinearMap.ker F = LinearMap.ker T := by
    apply Submodule.eq_of_le_of_finrank_le hk
    have := Submodule.finrank_mono incl
    have h1 := F.finrank_range_add_finrank_ker
    have h2 := T.finrank_range_add_finrank_ker
    omega
  apply LinearMap.mem_ker.mp
  rw [eq]
  change F (E (F x)) = 0
  rw [hx,map_zero]

end
end ResearchSupport.Defs.Ramanujan.Integration
