import Mathlib

namespace PrefixH

theorem apart : (∀ (G X P : Type) [Group G] [MulAction G P]
      (N I : Subgroup G) [MulAction N X] (a : X → P) (C V : Set X),
      (∀ (n : N) x, a (n • x)=n.val • a x) →
      (∀ i ∈ I, ∀ x ∈ C, i • a x=a x) →
      (∀ x, ∃ n : N, ∃ c ∈ C, x=n • c) →
      (∀ n : N, ∀ x, x ∈ V ↔ n • x ∈ V) →
      (∀ g : G, ∃ i ∈ I, ∃ n : N, ∃ j ∈ I, g=i*n.val*j) →
      (∀ (g h : G) (x y : X), ∃ k : G, ∃ s t : X,
        g • a x=k • a s ∧ h • a y=k • a t) ∧
      ∀ (g h : G) (x y : X), x ∈ V → y ∈ V → ∃ k : G, ∃ s ∈ V, ∃ t ∈ V,
        g • a x=k • a s ∧ h • a y=k • a t) := by
  intro G X P _ _ N I _ a C V heq hfix hcover hV hdouble
  have both (g h : G) (x y : X) :
      ∃ (k : G) (s t : X), g • a x = k • a s ∧ h • a y = k • a t ∧
        (x ∈ V → s ∈ V) ∧ (y ∈ V → t ∈ V) := by
    obtain ⟨nx, c, hc, rfl⟩ := hcover x
    obtain ⟨ny, d, hd, rfl⟩ := hcover y
    obtain ⟨i, hi, n, j, hj, he⟩ := hdouble ((g * nx.val)⁻¹ * (h * ny.val))
    have hm : h * ny.val = (g * nx.val * i) * n.val * j := by
      rw [inv_mul_eq_iff_eq_mul] at he
      simpa only [mul_assoc] using he
    refine ⟨g * nx.val * i, c, n • d, ?_, ?_, (hV nx c).mpr, ?_⟩
    · rw [heq, mul_smul (g * nx.val) i, hfix i hi c hc, mul_smul]
    · rw [heq, ← mul_smul, hm, mul_smul _ j, hfix j hj d hd, mul_smul, heq]
    · exact fun hy => (hV n d).mp ((hV ny d).mpr hy)
  constructor
  · intro g h x y
    obtain ⟨k, s, t, hx, hy, _, _⟩ := both g h x y
    exact ⟨k, s, t, hx, hy⟩
  · intro g h x y hx hy
    obtain ⟨k, s, t, hs, ht, vs, vt⟩ := both g h x y
    exact ⟨k, s, vs hx, t, vt hy, hs, ht⟩

end PrefixH
