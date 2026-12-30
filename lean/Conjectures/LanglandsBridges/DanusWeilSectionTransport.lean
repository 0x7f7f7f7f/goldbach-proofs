import Mathlib

theorem Conjectures.LanglandsBridges.DanusWeilSectionTransport : (by
  classical
  exact
    ∀ (G H W : Type) [Group G] [Group H] [Group W]
      (α : W →* MulAut G) (β : W →* MulAut H)
      (f : G →* H) (a : W → H),
      ((∀ w u, a (w*u) = a w * β w (a u)) ∧
       (∀ w x, f (α w x) = a w * β w (f x) * (a w)⁻¹)) ↔
      (∃! r : SemidirectProduct G W α →* SemidirectProduct H W β,
        (∀ x w, r ⟨x,w⟩ = ⟨f x * a w,w⟩) ∧
        (∀ x w u,
          f (α u x) * a (u*w*u⁻¹) =
          a u * β u (f x * a w) * (β (u*w*u⁻¹) (a u))⁻¹) ∧
        ∀ w : W, ∀ m : ℕ, α (w^m) = 1 → β (w^m) = 1 →
          (∀ y, Commute (a (w^m)) (f y)) ∧
          ∀ x : G, ((r ⟨x,w⟩)^m).left =
            f (((⟨x,w⟩ : SemidirectProduct G W α)^m).left) * a (w^m))) := by
  intro G H W _ _ _ α β f a
  constructor
  · rintro ⟨ha, hα⟩
    have ha1 : a 1 = 1 := by
      have h := ha 1 1
      simpa using h.symm
    let r : SemidirectProduct G W α →* SemidirectProduct H W β :=
      { toFun := fun p => ⟨f p.left * a p.right, p.right⟩
        map_one' := by
          ext <;> simp [ha1]
        map_mul' := fun p q => by
          ext
          · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
              map_mul, ha, hα]
            group
          · simp }
    refine ⟨r, ⟨fun x w => rfl, ?_, ?_⟩, ?_⟩
    · intro x w u
      have hauinv : a u⁻¹ = (β u⁻¹ (a u))⁻¹ := by
        have h1 : a u * β u (a u⁻¹) = 1 := by
          rw [← ha u u⁻¹, mul_inv_cancel, ha1]
        have h2 : β u (a u⁻¹) = (a u)⁻¹ := eq_inv_of_mul_eq_one_right h1
        simpa [map_inv] using congrArg (β u⁻¹) h2
      rw [hα, mul_assoc u w u⁻¹, ha u (w * u⁻¹), ha w u⁻¹, hauinv]
      simp only [map_mul, map_inv, MulAut.mul_apply]
      group
    · intro w m hαm hβm
      constructor
      · intro y
        have h := hα (w ^ m) y
        rw [hαm, hβm] at h
        simp only [MulAut.one_apply] at h
        exact (eq_mul_inv_iff_mul_eq.mp h).symm
      · intro x
        have hpow := congrArg SemidirectProduct.left (r.map_pow ⟨x, w⟩ m).symm
        have hright : ∀ k : ℕ, ((⟨x, w⟩ : SemidirectProduct G W α) ^ k).right = w ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ, SemidirectProduct.mul_right, ih, pow_succ]
        change ((r ⟨x, w⟩) ^ m).left = f ((⟨x, w⟩ : SemidirectProduct G W α) ^ m).left *
          a ((⟨x, w⟩ : SemidirectProduct G W α) ^ m).right at hpow
        rwa [hright m] at hpow
    · intro r' hr'
      ext p
      · exact congrArg SemidirectProduct.left (hr'.1 p.left p.right)
      · exact congrArg SemidirectProduct.right (hr'.1 p.left p.right)
  · rintro ⟨r, ⟨hr, _, _⟩, _⟩
    constructor
    · intro w u
      have h := congrArg SemidirectProduct.left
        (show r (⟨1, w⟩ * ⟨1, u⟩) = r ⟨1, w⟩ * r ⟨1, u⟩ from r.map_mul _ _)
      simpa [hr] using h
    · intro w x
      have ha1 : a 1 = 1 := by
        have h1 := congrArg SemidirectProduct.left r.map_one
        change (r ⟨1, 1⟩).left = 1 at h1
        simpa [hr] using h1
      have h := congrArg SemidirectProduct.left
        (show r (⟨1, w⟩ * ⟨x, 1⟩) = r ⟨1, w⟩ * r ⟨x, 1⟩ from r.map_mul _ _)
      simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
        mul_one, one_mul, map_one, hr, ha1] at h
      exact eq_mul_inv_of_mul_eq h
