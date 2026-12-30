import Mathlib

theorem Conjectures.LanglandsBridges.DanusCartanConjugateLines : (by
  classical
  exact
    ∀ (k G V : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [FiniteDimensional k V] (ρ : Representation k G V) (l : Module.Dual k V),
      (∀ U : Submodule k V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      l ≠ 0 →
      ∃ s : Finset G, s.card = Module.finrank k V ∧
        Function.Bijective (fun x : V => fun g : s => l (ρ g.val x))) := by
  classical
  intro k G V _ _ _ _ _ ρ l hirr hl
  let f : G → Module.Dual k V := fun g => l.comp (ρ g)
  let T : V →ₗ[k] (G → k) := LinearMap.pi f
  have hstable : ∀ g x, x ∈ T.ker → ρ g x ∈ T.ker := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    funext h
    change l (ρ h (ρ g x)) = 0
    have he : l (ρ (h * g) x) = 0 := congrFun hx (h * g)
    simpa only [map_mul, mul_apply_eq_comp] using he
  have hker : T.ker = ⊥ := by
    rcases hirr T.ker hstable with h | h
    · exact h
    · exfalso
      apply hl
      ext x
      have hx : T x = 0 := LinearMap.mem_ker.mp (by rw [h]; trivial)
      have he : l (ρ 1 x) = 0 := congrFun hx 1
      simpa using he
  have hspan : Submodule.span k (Set.range f) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    by_contra! hn
    exact hx (LinearMap.ker_eq_bot'.mp hker x (funext fun g => hn (f g) ⟨g, rfl⟩))
  obtain ⟨ι, a, ha, hsp, hi⟩ := exists_linearIndependent' k f
  rw [hspan] at hsp
  let b := Module.Basis.mk hi hsp.ge
  have : Finite ι := hi.finite
  let _ := Fintype.ofFinite ι
  let s := Finset.univ.image a
  have hc : s.card = Module.finrank k V := by
    unfold s
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ,
      ← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  let F : V →ₗ[k] (s → k) := LinearMap.pi fun g : s => f g.val
  have hinj : Function.Injective F := by
    intro x y hxy
    have he : Module.Dual.eval k V x = Module.Dual.eval k V y := by
      apply b.ext
      intro i
      have hm : a i ∈ s := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      rw [show b i = f (a i) from Module.Basis.mk_apply hi hsp.ge i]
      exact congrFun hxy ⟨a i, hm⟩
    apply LinearMap.ker_eq_bot.mp hker
    funext g
    exact LinearMap.congr_fun he (f g)
  have hd : Module.finrank k V = Module.finrank k (s → k) := by
    rw [Module.finrank_pi, Fintype.card_coe, hc]
  exact ⟨s, hc, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := F) hd).mp hinj⟩
