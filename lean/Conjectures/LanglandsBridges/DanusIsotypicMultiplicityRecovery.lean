import Mathlib

theorem Conjectures.LanglandsBridges.DanusIsotypicMultiplicityRecovery : (by
  classical
  exact
    ∀ (k G V B : Type) [Field k] [Group G]
      [AddCommGroup V] [Module k V] [Nontrivial V]
      [AddCommGroup B] [Module k B] [FiniteDimensional k B]
      (ρ : Representation k G V)
      (U : Submodule k (V →ₗ[k] TensorProduct k B V)),
      (∀ f : Module.End k V, (∀ g, Commute f (ρ g)) → ∃ a : k, f = a • 1) →
      (∀ f, f ∈ U ↔ ∀ g x, f (ρ g x) =
        TensorProduct.map (LinearMap.id : B →ₗ[k] B) (ρ g) (f x)) →
      ∃ e : B ≃ₗ[k] U, ∀ b x, (e b).val x = TensorProduct.tmul k b x) := by
  classical
  intro k G V B _ _ _ _ _ _ _ _ ρ U hSchur hU
  let d := Module.finrank k B
  let β := Module.finBasis k B
  let p : Fin d → TensorProduct k B V →ₗ[k] V := fun i =>
    (TensorProduct.lid k V).toLinearMap.comp
      (TensorProduct.map (β.coord i) (LinearMap.id : V →ₗ[k] V))
  have hp (i : Fin d) (b : B) (x : V) :
      p i (TensorProduct.tmul k b x) = β.repr b i • x := by
    rfl
  have hrec (z : TensorProduct k B V) :
      (∑ i : Fin d, TensorProduct.tmul k (β i) (p i z)) = z := by
    induction z using TensorProduct.inductionOn with
    | tmul b x =>
      simp only [hp, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      exact congrArg (fun y : B => TensorProduct.tmul k y x) (β.sum_repr b)
    | add a b ha hb =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ha, hb]
  have heq (i : Fin d) (g : G) (z : TensorProduct k B V) :
      p i (TensorProduct.map (LinearMap.id : B →ₗ[k] B) (ρ g) z) = ρ g (p i z) := by
    induction z using TensorProduct.inductionOn with
    | tmul b x => simp only [TensorProduct.map_tmul, LinearMap.id_apply, hp, map_smul]
    | add a b ha hb => simp only [map_add, ha, hb]
  let L : B →ₗ[k] U := (TensorProduct.mk k B V).codRestrict U (by
    intro b
    apply (hU _).mpr
    intro g x
    rfl)
  have hinj : Function.Injective L := by
    intro b c h
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    apply β.repr.injective
    apply Finsupp.ext
    intro i
    apply smul_left_injective k hx
    exact congrArg (fun f : U => p i (f.val x)) h
  have hsurj : Function.Surjective L := by
    intro f
    have hscalar (i : Fin d) : ∃ a : k, (p i).comp f.val = a • (1 : Module.End k V) := by
      apply hSchur
      intro g
      apply LinearMap.ext
      intro x
      change p i (f.val (ρ g x)) = ρ g (p i (f.val x))
      rw [(hU _).mp f.property g x, heq]
    choose a ha using hscalar
    refine ⟨∑ i, a i • β i, Subtype.ext ?_⟩
    apply LinearMap.ext
    intro x
    change TensorProduct.tmul k (∑ i, a i • β i) x = f.val x
    rw [TensorProduct.sum_tmul]
    refine Eq.trans ?_ (hrec (f.val x))
    apply Finset.sum_congr rfl
    intro i _
    have hix : p i (f.val x) = a i • x := LinearMap.congr_fun (ha i) x
    rw [hix, TensorProduct.smul_tmul]
  exact ⟨LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun _ _ => rfl⟩
