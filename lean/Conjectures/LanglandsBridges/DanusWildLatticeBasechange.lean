import Mathlib

theorem Conjectures.LanglandsBridges.DanusWildLatticeBasechange : (by
  classical
  exact
    ∀ (R G V W : Type) [CommRing R] [Group G] [Fintype G]
      [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
      (ρ : Representation R G V) (τ : Representation R G W)
      (f : V →ₗ[R] W) (t : R),
      IsUnit (Fintype.card G : R) → Function.Surjective f →
      (∀ g x, f (ρ g x) = τ g (f x)) →
      (∀ x, f x = 0 ↔ ∃ v, t • v = x) →
      (∀ y, (∀ g, τ g y = y) → ∃ x, f x = y ∧ ∀ g, ρ g x = x) ∧
      (∀ x, (∀ g, ρ g x = x) → f x = 0 →
        ∃ v, t • v = x ∧ ∀ g, ρ g v = v)) := by
  classical
  intro R G V W _ _ _ _ _ _ _ ρ τ f t hcard hsurj heq hker
  obtain ⟨u, hu⟩ := hcard
  let ci : R := u.inv
  have hci : ci * (Fintype.card G : R) = 1 := by
    dsimp only [ci]; rw [← hu]; exact u.inv_val
  let avg : V → V := fun x => ci • ∑ g : G, ρ g x
  have havg_inv : ∀ x (h : G), ρ h (avg x) = avg x := fun x h => by
    dsimp only [avg]
    rw [map_smul, map_sum]
    congr 1
    symm
    rw [← Equiv.sum_comp (Equiv.mulLeft h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    change ρ (h * g) x = ρ h (ρ g x)
    rw [map_mul]; rfl
  have havg_fix : ∀ x, (∀ g : G, ρ g x = x) → avg x = x := fun x hx => by
    dsimp only [avg]
    simp only [hx, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hci, one_smul]
  constructor
  · intro y hy
    obtain ⟨x0, hx0⟩ := hsurj y
    refine ⟨avg x0, ?_, havg_inv x0⟩
    dsimp only [avg]
    rw [map_smul, map_sum]
    have hterm : ∀ g : G, f (ρ g x0) = y := fun g => by rw [heq g x0, hx0, hy g]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R,
      smul_smul, hci, one_smul]
  · intro x hx hfx
    obtain ⟨v0, hv0⟩ := (hker x).mp hfx
    refine ⟨avg v0, ?_, havg_inv v0⟩
    calc t • avg v0 = ci • ∑ g : G, ρ g (t • v0) := by
            dsimp only [avg]
            rw [smul_comm t ci, Finset.smul_sum]
            congr 1
            exact Finset.sum_congr rfl fun g _ => (map_smul (ρ g) t v0).symm
      _ = avg x := by rw [hv0]
      _ = x := havg_fix x hx
