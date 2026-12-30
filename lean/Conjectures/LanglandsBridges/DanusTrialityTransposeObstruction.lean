import Mathlib

theorem Conjectures.LanglandsBridges.DanusTrialityTransposeObstruction : (by
  classical
  exact
    ∀ (k M V : Type) [Field k] [CharP k 3] [AddCommGroup M] [Module k M]
      [AddCommGroup V] [Module k V] (i : M →ₗ[k] V) (T : V →ₗ[k] M)
      (P : M ≃ₗ[k] Module.Dual k M) (Q : V ≃ₗ[k] Module.Dual k V)
      (σ : Module.End k V) (ε : Module.Dual k V),
      (∀ v m, P (T v) m = Q v (i m)) →
      (∀ v, i (T v) = v + σ v + σ (σ v)) →
      (∀ v, ε (σ v) = ε v) → (∃ m, ε (i m) = 1) →
      ¬ Function.Surjective T ∧ ¬ Function.Injective i) := by
  intro k M V _ _ _ _ _ _ i T P Q σ ε hp hn he hw
  have ns : ¬ Function.Surjective T := by
    intro hs
    obtain ⟨m,hm⟩ := hw
    obtain ⟨v,rfl⟩ := hs m
    rw [hn,map_add,map_add,he,he,he] at hm
    have hz : (3 : k) = 0 := CharP.cast_eq_zero k 3
    have h : ε v + ε v + ε v = 0 := by
      rw [show ε v + ε v + ε v = 3 * ε v by ring,hz,zero_mul]
    exact zero_ne_one (h.symm.trans hm)
  refine ⟨ns,fun hi => ns ?_⟩
  obtain ⟨s,hs⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  intro m
  obtain ⟨v,hv⟩ := Q.surjective ((P m).comp s)
  refine ⟨v,P.injective ?_⟩
  apply LinearMap.ext
  intro z
  rw [hp,hv,LinearMap.comp_apply,show s (i z) = z from LinearMap.congr_fun hs z]
