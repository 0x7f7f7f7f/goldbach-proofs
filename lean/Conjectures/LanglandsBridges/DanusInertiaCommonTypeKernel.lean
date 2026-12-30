import Mathlib

set_option maxHeartbeats 950000 in
theorem Conjectures.LanglandsBridges.DanusInertiaCommonTypeKernel : (by
  classical
  exact
    ∀ (k G V W : Type) [Field k] [Group G] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
      (H : Subgroup G) [H.Normal] (f : V →ₗ[k] W),
      (∀ U : Submodule k V, (∀ g x, x ∈ U → ρ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      (∀ U : Submodule k W, (∀ g x, x ∈ U → σ g x ∈ U) → U = ⊥ ∨ U = ⊤) →
      f ≠ 0 → (∀ h : H, ∀ x, f (ρ h.val x) = σ h.val (f x)) →
      ∀ h : H, ((ρ h.val = 1) ↔ (σ h.val = 1))) := by
  classical
  intro k G V W _ _ _ _ _ _ ρ σ H hn f ir is hf he h
  have detect {X : Type} [AddCommGroup X] [Module k X] (r : Representation k G X)
      (irr : ∀ U : Submodule k X, (∀ g x, x ∈ U → r g x ∈ U) → U = ⊥ ∨ U = ⊤)
      (D : X →ₗ[k] W) (hd : D ≠ 0) (x : X) (hx : ∀ g, D (r g x) = 0) : x = 0 := by
    let U := ⨅ g, LinearMap.ker (D.comp (r g))
    have mem (y) : y ∈ U ↔ ∀ g, D (r g y) = 0 := by simp [U]
    have st (g y) (hy : y ∈ U) : r g y ∈ U := by
      apply (mem _).mpr
      intro a
      rw [← mul_apply_eq_comp, ← map_mul]
      exact (mem _).mp hy _
    rcases irr U st with e|e
    · simpa only [e, Submodule.mem_bot] using (mem x).mpr hx
    · apply (hd _).elim
      ext y
      simpa using (mem y).mp (by rw [e]; trivial) 1
  constructor
  · intro hh
    by_contra hs
    apply hf
    ext x
    apply detect σ is (σ h.val - 1) (sub_ne_zero.mpr hs)
    intro g
    let t : H := ⟨_, hn.conj_mem' _ h.property g⟩
    have ht : ρ t.val = 1 := by
      change ρ (g⁻¹ * h.val * g) = 1
      rw [map_mul, map_mul, hh, mul_one, ← map_mul, inv_mul_cancel, map_one]
    have e : σ h.val * σ g = σ g * σ t.val := by
      rw [← map_mul, ← map_mul]
      simp [t, ← mul_assoc]
    rw [LinearMap.sub_apply, one_apply_eq_self, ← mul_apply_eq_comp, e,
      mul_apply_eq_comp, ← he, ht, one_apply_eq_self, sub_self]
  · intro hh
    ext x
    apply sub_eq_zero.mp
    apply detect ρ ir f hf
    intro g
    let t : H := ⟨_, hn.conj_mem _ h.property g⟩
    have ht : σ t.val = 1 := by
      change σ (g * h.val * g⁻¹) = 1
      rw [map_mul, map_mul, hh, mul_one, ← map_mul, mul_inv_cancel, map_one]
    have e : ρ g * ρ h.val = ρ t.val * ρ g := by
      rw [← map_mul, ← map_mul]
      simp [t, mul_assoc]
    rw [map_sub, one_apply_eq_self, ← mul_apply_eq_comp, e,
      mul_apply_eq_comp, map_sub, he, ht, one_apply_eq_self, sub_self]
