import Mathlib

theorem Conjectures.LanglandsBridges.DanusMixedHighestKernelStep : (∀ (k V W N Z : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    (e : V →ₗ[k] W) (g : TensorProduct k V N →ₗ[k] Z) (a : Module.End k (TensorProduct k V N))
    (U : Submodule k V) (v : N) (l : ℕ), v ≠ 0 → Set.InjOn e U →
    (∀ x ∈ U, a (TensorProduct.tmul k x v) = (8 + 6 * (l:k)) • TensorProduct.tmul k x v) →
    LinearMap.ker g ≤ LinearMap.ker ((e.rTensor N).comp (a - (7 + 5 * (l:k)) • LinearMap.id)) →
    Set.InjOn (fun x => g (TensorProduct.tmul k x v)) U) := by
  intro k V W N Z _ _ _ _ _ _ _ _ _ _ e g a U v l hv he ha hker x hx y hy hxy
  have hd : x - y ∈ U := U.sub_mem hx hy
  have hgd : TensorProduct.tmul k (x - y) v ∈ LinearMap.ker g := by
    rw [LinearMap.mem_ker, TensorProduct.sub_tmul, map_sub, sub_eq_zero]
    exact hxy
  have h0 := hker hgd
  rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, ha (x - y) hd, ← sub_smul] at h0
  have hcoeff : (8 + 6 * (l : k)) - (7 + 5 * (l : k)) = ((l + 1 : ℕ) : k) := by
    push_cast
    ring
  rw [hcoeff, map_smul, LinearMap.rTensor_tmul] at h0
  have hne : ((l + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  have ht : TensorProduct.tmul k (e (x - y)) v = 0 := (smul_eq_zero.mp h0).resolve_left hne
  have hinj : LinearMap.ker (LinearMap.toSpanSingleton k N v) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    simpa [LinearMap.toSpanSingleton_apply, hv] using hc
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.toSpanSingleton k N v) hinj
  have hφv : φ v = 1 := by
    have := LinearMap.congr_fun hφ 1
    simpa [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply] using this
  have hed : e (x - y) = 0 := by
    have := congrArg (fun t => TensorProduct.rid k W (φ.lTensor W t)) ht
    simpa [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφv] using this
  rw [map_sub, sub_eq_zero] at hed
  exact he hx hy hed
