import Mathlib

theorem Conjectures.LanglandsBridges.V2D4QuadraticActionTransport : (by
  classical
  exact
    ∀ (Γ G : Type) [Group Γ] [Group G]
      (p q : Γ →* Equiv.Perm (Fin 3)) (r : Equiv.Perm (Fin 3) →* MulAut G)
      (u : Γ → G),
      Nat.card p.range = 2 → Nat.card q.range = 2 → p.ker = q.ker →
      (∀ a b, u (a*b) = u a * r (p a) (u b)) →
      ∃ s : Equiv.Perm (Fin 3), (∀ a, q a = s * p a * s⁻¹) ∧
        let v := fun a => r s (u a)
        (∀ a b, v (a*b) = v a * r (q a) (v b)) ∧
        ∀ x : G, ((∀ a, x * u a = u a * r (p a) x) ↔
          ∀ a, r s x * v a = v a * r (q a) (r s x))) := by
  classical
  intro Γ G _ _ p q r u hp hq hker hu
  have two : ∀ f : Γ →* Equiv.Perm (Fin 3), Nat.card f.range = 2 →
      ∃ x, x ≠ 1 ∧ x * x = 1 ∧ (∃ a, f a = x) ∧ ∀ a, f a ≠ 1 → f a = x := by
    intro f hf
    obtain ⟨⟨x, a, ha⟩, hx, hx'⟩ := (Nat.card_eq_two_iff' (1 : f.range)).1 hf
    refine ⟨x, fun h => hx (Subtype.ext h), ?_, ⟨a, ha⟩, fun b hb => ?_⟩
    · have := pow_card_eq_one' (x := (⟨x, a, ha⟩ : f.range))
      rw [hf, pow_two] at this
      exact congrArg Subtype.val this
    · exact congrArg Subtype.val (hx' ⟨f b, b, rfl⟩ (fun h => hb (congrArg Subtype.val h)))
  obtain ⟨x, x1, x2, -, hx⟩ := two p hp
  obtain ⟨y, y1, y2, -, hy⟩ := two q hq
  obtain ⟨s, hs⟩ : ∃ s : Equiv.Perm (Fin 3), y = s * x * s⁻¹ := by
    have h : ∀ x y : Equiv.Perm (Fin 3), x ≠ 1 → x * x = 1 → y ≠ 1 → y * y = 1 →
      ∃ s : Equiv.Perm (Fin 3), y = s * x * s⁻¹ := by decide
    exact h x y x1 x2 y1 y2
  have hc : ∀ a, q a = s * p a * s⁻¹ := by
    intro a
    have hk : p a = 1 ↔ q a = 1 := by
      rw [← MonoidHom.mem_ker, hker, MonoidHom.mem_ker]
    by_cases h : p a = 1
    · rw [hk.1 h, h, mul_one, mul_inv_cancel]
    · rw [hx a h, hy a (fun e => h (hk.2 e)), hs]
  have hr : ∀ a g, r (q a) (r s g) = r s (r (p a) g) := by
    intro a g
    rw [hc, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
  refine ⟨s, hc, fun a b => ?_, fun x => forall_congr' fun a => ?_⟩
  · change r s (u (a*b)) = r s (u a) * r (q a) (r s (u b))
    rw [hr, hu, map_mul]
  · change _ ↔ r s x * r s (u a) = r s (u a) * r (q a) (r s x)
    rw [hr, ← map_mul, ← map_mul, (r s).injective.eq_iff]
