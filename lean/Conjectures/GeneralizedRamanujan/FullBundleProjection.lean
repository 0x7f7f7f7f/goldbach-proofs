import Conjectures.GeneralizedRamanujan.FullBundleProjection.JointProjection

open ResearchSupport.Defs.Ramanujan.C3

/- EDGE-Public II Appendix A.1, IV C3.
The family of word operators need not preserve the neutral summand. -/
theorem Conjectures.GeneralizedRamanujan.FullBundleProjection :
  (by
  classical
  exact ∀ (U I : Type) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (T : I → Module.End ℂ U), (∀ i j, Commute (T i) (T j)) →
    let V := fun (c : I → ℂ) (x : U) => ∀ i, ∃ k : ℕ, ((T i - c i • 1)^k) x = 0
    Submodule.span ℂ {x | ∃ c, V c x} = ⊤ ∧ ∀ c : I → ℂ, ∃! P : Module.End ℂ U,
      (∀ x, V c (P x)) ∧ (∀ x, V c x → P x = x) ∧
      (∀ b : I → ℂ, b ≠ c → ∀ x, V b x → P x = 0) ∧
      ∀ S : Module.End ℂ U, (∀ i, Commute S (T i)) → Commute P S) := by
  intro U I _ _ _ T hc V
  have hs := jointSpan T hc
  refine ⟨hs,fun c => ?_⟩
  obtain ⟨P,hP,huniq⟩ := jointProject T hc c
  exact ⟨P,⟨hP.1,hP.2.1,hP.2.2,projectCommutes T hs c P hP⟩,
    fun Q h => huniq Q ⟨h.1,h.2.1,h.2.2.1⟩⟩
