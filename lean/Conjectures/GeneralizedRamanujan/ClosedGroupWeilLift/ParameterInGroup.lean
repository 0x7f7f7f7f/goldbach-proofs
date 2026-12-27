import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.RootContainment
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section

/-- Integrate a Weil-compatible infinitesimal triple inside the specified
relatively Zariski closed group, retaining the entire corrected Weil restriction. -/
theorem parameterInGroup (V : Type) [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (G : Subgroup (Module.End ℂ V)ˣ) (hc : RelativelyClosed G)
    (W : Type) [Group W] (r : W →* G) (z : W →* ℂˣ)
    (E H F : Module.End ℂ V)
    (ef : ∀ v, E (F v) = F (E v) + H v)
    (eh : ∀ v, E (H v) = H (E v) - (2 : ℂ) • E v)
    (hf : ∀ v, H (F v) = F (H v) - (2 : ℂ) • F v)
    (te : Tangent G E) (tf : Tangent G F)
    (ce : ∀ w, (r w).val.val * E = ((z w : ℂ)^2 • E) * (r w).val.val)
    (cf : ∀ w, (r w).val.val * F = ((↑(z w)⁻¹ : ℂ)^2 • F) * (r w).val.val) :
    ∃ (n : ℕ) (ψ : W × SL →* G), 2 ≤ n ∧ E ^ n = 0 ∧ F ^ n = 0 ∧
      (∀ w, ψ (w,diagonal (z w)) = r w) ∧
      (∀ t, (ψ (1,upper t)).val.val = truncated n E t) ∧
      (∀ t, (ψ (1,lower t)).val.val = truncated n F t) ∧
      ∀ v : V, ∀ l : V →ₗ[ℂ] ℂ, ∃ p : Poly, ∀ g,
        l ((ψ (1,g)).val.val v) = MvPolynomial.eval (entries g) p := by
  obtain ⟨n,ρ,hn,hE,hF,hu,hl,hp⟩ := algebraicIntegration E H F ef eh hf
  obtain ⟨φ,⟨hs,hr⟩,_⟩ := correctedParameter (G.subtype.comp r) z ρ E F n hu hl ce cf
  have hm (x : W × SL) : φ x ∈ G := by
    obtain ⟨w,s⟩ := x
    rw [show (w,s) = (w,diagonal (z w)) * ((1 : W),(diagonal (z w))⁻¹ * s) by simp,
      map_mul,hr,hs]
    exact G.mul_mem (r w).property (lands G hc ρ n hn E F te tf hu hl _)
  let ψ := φ.codRestrict G hm
  refine ⟨n,ψ,hn,hE,hF,fun w => Subtype.ext (hr w),?_,?_,?_⟩
  · intro t
    change (φ (1,upper t)).val = _
    rw [hs]
    exact hu t
  · intro t
    change (φ (1,lower t)).val = _
    rw [hs]
    exact hl t
  · intro v l
    obtain ⟨p,h⟩ := hp v l
    refine ⟨p,fun g => ?_⟩
    change l ((φ (1,g)).val v) = _
    rw [hs]
    exact h g

end
end ResearchSupport.Defs.Ramanujan.Integration
