import Mathlib

set_option maxHeartbeats 1000000 in

theorem Conjectures.LanglandsBridges.DanusConicPermutationExtension : (by
  classical
  exact
    ∀ (H G P V k : Type) [Group H] [Group G] [Group P] [Field k]
      [AddCommGroup V] [Module k V] (q : H →* G) (ρ : Representation k G V)
      (a : P →* MulAut G) (b : P →* MulAut H)
      (T : P → V ≃ₗ[k] V),
      Function.Surjective q → (∀ p h, q (b p h) = a p (q h)) →
      (∀ p h x, T p (ρ (q h) x) = ρ (q (b p h)) (T p x)) →
      (∀ p r x, T (p*r) x = T p (T r x)) →
      ∃! F : P →* (V ≃ₗ[k] V),
        (∀ p, F p = T p) ∧ ∀ p g x, F p (ρ g x) = ρ (a p g) (F p x)) := by
  classical
  intro H G P V k _ _ _ _ _ _ q ρ a b T sur eq act mul
  let F : P →* (V ≃ₗ[k] V) := MonoidHom.mk' T (fun p r => LinearEquiv.ext (mul p r))
  refine ⟨F,⟨fun _ => rfl,?_⟩,fun R h => DFunLike.ext _ _ h.1⟩
  intro p g x
  obtain ⟨u,rfl⟩ := sur g
  rw [←eq]
  exact act _ _ _
