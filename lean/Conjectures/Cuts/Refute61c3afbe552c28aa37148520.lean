import Mathlib

theorem Conjectures.Cuts.Refute61c3afbe552c28aa37148520 : ¬ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (B : LinearMap.BilinForm K V) (W : Submodule K V),
  (2 : K) ≠ 0 → B.IsSymm → B.Nondegenerate →
  let P := {x : V | ∀ w ∈ W, B w x = 0}
  (∀ w ∈ W, w ∈ P) → 2 * Module.finrank K W < Module.finrank K V →
  let G := V ≃ₗ[K] V
  let O := fun g : G => ∀ x y, B (g x) (g y) = B x y
  let δ := fun g : G => LinearMap.det g.toLinearMap
  let S := fun g : G => O g ∧ δ g = 1
  let L := fun (a b : G) (x y : V) => a.symm x ∈ P ∧ b.symm y - a.symm x ∈ W
  (∃ t : G, O t ∧ δ t = -1 ∧ (∀ w ∈ W, t w = w) ∧
    ∀ x y, L t t x y ↔ L (LinearEquiv.refl K V) (LinearEquiv.refl K V) x y) ∧
  (∀ a b c d : G, O a → O b → O c → O d → δ a * δ b = δ c * δ d →
    ∃ u v : G, S u ∧ S v ∧ ∀ x y, L a b x y ↔ L c d (u x) (v y)) ∧
  (∀ a b : G, (∀ x, L a b x 0 ↔ a.symm x ∈ W) ∧
    (∀ y, L a b 0 y ↔ b.symm y ∈ W)) ∧
  (W = ⊥ → ∀ u v : G, S u → S v →
    (∀ x y, L u v x y ↔ x = y) ↔ u = v)) := by
  intro h
  let B : LinearMap.BilinForm ℚ ℚ := LinearMap.mul ℚ ℚ
  have hs : B.IsSymm := ⟨fun x y => mul_comm x y⟩
  have hn : B.Nondegenerate := by
    constructor
    · intro x hx
      exact (mul_one x).symm.trans (hx 1)
    · intro x hx
      exact (one_mul x).symm.trans (hx 1)
  have h0 := h ℚ ℚ B ⊥ (by norm_num) hs hn (by simp) (by simp)
  obtain ⟨t, _, ht, _⟩ := h0.1
  have he : t = LinearEquiv.refl ℚ ℚ := by
    apply (h0.2.2.2 rfl t (LinearEquiv.refl ℚ ℚ)).mp
    intro hS
    have bad : (-1 : ℚ) = 1 := ht.symm.trans hS.2
    norm_num at bad
  have hi : LinearMap.det t.toLinearMap = 1 := by
    rw [he]
    exact LinearMap.det_id
  have bad : (-1 : ℚ) = 1 := ht.symm.trans hi
  norm_num at bad
