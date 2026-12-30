import Mathlib

set_option maxHeartbeats 900000 in
theorem Conjectures.LanglandsBridges.DanusCubicOrbitGrowth : (by
  classical
  exact
    ∀ (k V I : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [Fintype I] (m : ℕ) (U : Submodule k V) (c : I → Module.End k V)
      (d : I → Fin 27 → Fin 27 → ℕ) (g : Matrix (Fin 27) (Fin 27) k → Module.End k V),
      Function.Injective d → (∀ i, ∑ a, ∑ b, d i a b = m) →
      (∀ A, g A = ∑ i, (∏ a, ∏ b, A a b ^ d i a b) • c i) →
      Module.finrank k (Submodule.span k {v | ∃ (A : Matrix (Fin 27) (Fin 27) k) (u : V),
        A.det ≠ 0 ∧ u ∈ U ∧ g A u = v}) ≤ Nat.choose (m+728) 728 * Module.finrank k U) := by
  classical
  intro k V I _ _ _ _ _ m U c d g hd hm hg
  let J := Fin 27 × Fin 27
  let E (i : I) : {p : J → ℕ // ∑ z, p z = m} :=
    ⟨fun z => d i z.1 z.2,by rw [Fintype.sum_prod_type]; exact hm i⟩
  have hi : Function.Injective E := by
    intro i j h
    apply hd
    funext a b
    exact congrFun (congrArg Subtype.val h) (a,b)
  have hc : Fintype.card I ≤ Nat.choose (m+728) 728 := by
    let e := (Sym.equivNatSumOfFintype J m).symm
    have h := Fintype.card_le_of_injective (e ∘ E) (e.injective.comp hi)
    rw [Sym.card_sym_eq_choose,show Fintype.card J = 729 by simp [J],
      show 729 + m - 1 = m + 728 by omega] at h
    rwa [← Nat.choose_symm (show m ≤ m+728 by omega), Nat.add_sub_cancel_left] at h
  let F : (I → ↥U) →ₗ[k] V :=
    ∑ i : I, (c i).comp (U.subtype.comp (LinearMap.proj i))
  apply le_trans _ ((LinearMap.finrank_range_le F).trans (show
      Module.finrank k (I → ↥U) ≤ Nat.choose (m+728) 728 * Module.finrank k U by
    rw [Module.finrank_pi_fintype]
    simpa using Nat.mul_le_mul_right (Module.finrank k U) hc))
  apply Submodule.finrank_mono
  rw [Submodule.span_le]
  rintro _ ⟨A,u,_,hu,rfl⟩
  let r (i : I) := ∏ a, ∏ b, A a b ^ d i a b
  refine ⟨fun i => r i • (⟨u,hu⟩ : ↥U),?_⟩
  rw [hg]
  unfold F
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change c i (r i • u) = r i • c i u
  exact map_smul _ _ _
