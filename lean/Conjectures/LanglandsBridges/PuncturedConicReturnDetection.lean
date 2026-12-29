import Mathlib

theorem Conjectures.LanglandsBridges.PuncturedConicReturnDetection : (by
  classical
  exact
    (∀ (C : Type) [CategoryTheory.Category.{0} C]
      (R X Y Z P A B V : C),
      let H : C → C → Type := fun x y => Quiver.Hom x y
      let c : {x y z : C} → H x y → H y z → H x z :=
        fun {x y z} f g => CategoryTheory.CategoryStruct.comp f g
      ∀ (s : H R X) (r : H X Y) (e : H Y Z)
        (p : H X P) (j : H P Z) (t : H P R) (h : H Z R)
        (d : H Z V) (v : H V R) (a : H Y A) (b : H A B) (u : H B V),
        c r e = c p j → c s (c p t) = CategoryTheory.CategoryStruct.id R →
        c j h = t → c d v = h → c a (c b u) = c e d →
        ∃ (i : H R A) (o : H V R), c i (c b (c u o)) = CategoryTheory.CategoryStruct.id R) ∧
    (∀ (p m : ℕ) [Fact p.Prime], p ≠ 2 → 0 < m →
      let E := AlgebraicClosure (Padic p)
      let K := fun n : ℕ => Fin n → E
      ∀ (σ : Equiv.Perm (Fin m)) (t x y z h l n : ℕ),
        let D := K (651 ^ m * t)
        let sign := (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E)
        let cycles := (m - σ.cycleType.sum) + σ.cycleType.card
        ∀ (f : K x →ₗ[E] K y) (g : K x →ₗ[E] K z) (j : K z →ₗ[E] K y)
          (i : D →ₗ[E] K z) (π : K z →ₗ[E] D) (q : K y →ₗ[E] D)
          (a : K h →ₗ[E] K l) (d : K n →ₗ[E] K l) (v : K l →ₗ[E] K t)
          (w : K t →ₗ[E] K n) (A : Module.End E (K x)) (B : Module.End E (K y))
          (C : Module.End E D) (U : Module.End E (K h)) (V : Module.End E (K l))
          (Z : Module.End E (K n)) (F : Module.End E (K t)),
          (∀ r, f r = j (g r)) → (∀ z, q (j z) = π z) →
          (∀ r, π (i r) = r ∧ i r ∈ LinearMap.range g) →
          (∀ r, f (A r) = B (f r)) → (∀ r, q (B r) = C (q r)) →
          (∀ r, v (d (w r)) = r ∧ d (w r) ∈ LinearMap.range a) →
          (∀ r, a (U r) = V (a r)) → (∀ r, d (Z r) = V (d r)) →
          (∀ r, v (d (Z r)) = sign • F (v (d r))) →
          (∀ r ∈ LinearMap.range f, B r ∈ LinearMap.range f ∧ q (B r) = C (q r)) ∧
          (∀ r, ∃ x ∈ LinearMap.range f, q x = r) ∧
          651 ^ m * t ≤ Module.finrank E ↥(LinearMap.range f) ∧
          (∃ W : Submodule E (K l), W ≤ LinearMap.range a ∧
            (∀ r ∈ W, V r ∈ W ∧ v (V r) = sign • F (v r)) ∧
            (∀ r, ∃ x ∈ W, v x = r)) ∧
          (-1 : E) ^ m * LinearMap.trace E (K t) (sign • F) =
            (-1 : E) ^ cycles * LinearMap.trace E (K t) F)) := by
  classical
  constructor
  · intro C _ R X Y Z P A B V H c s r e p j t h d v a b u h1 h2 h3 h4 h5
    refine ⟨c s (c r a), v, ?_⟩
    dsimp only [c] at *
    rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
      ← CategoryTheory.Category.assoc b, ← CategoryTheory.Category.assoc a, h5,
      CategoryTheory.Category.assoc e, h4, ← CategoryTheory.Category.assoc r, h1,
      CategoryTheory.Category.assoc p, h3, h2]
  intro p m _ hp hm E K σ t x y z h l n D sign cycles f g j i π q a d v w A B C U V Z F
    hf hj hi hA hB hw hU hZ hF
  have surj : ∀ r, ∃ x ∈ LinearMap.range f, q x = r := by
    intro r
    obtain ⟨u,hu⟩ := (hi r).2
    exact ⟨f u, ⟨u,rfl⟩, by rw [hf,hu,hj,(hi r).1]⟩
  refine ⟨?_, surj, ?_, ?_, ?_⟩
  · rintro _ ⟨r,rfl⟩
    exact ⟨⟨A r,hA r⟩, hB _⟩
  · have hh : Function.Surjective (q.comp (LinearMap.range f).subtype) := by
      intro r
      obtain ⟨x,hx,e⟩ := surj r
      exact ⟨⟨x,hx⟩,e⟩
    simpa [D,K] using LinearMap.finrank_le_finrank_of_surjective hh
  · refine ⟨LinearMap.range a ⊓ LinearMap.range d, inf_le_left, ?_, ?_⟩
    · rintro _ ⟨⟨r,hr⟩,⟨s,rfl⟩⟩
      exact ⟨⟨⟨U r, by rw [hU,hr]⟩, ⟨Z s,hZ s⟩⟩, by rw [← hZ,hF]⟩
    · intro r
      exact ⟨d (w r), ⟨(hw r).2, ⟨w r,rfl⟩⟩, (hw r).1⟩
  · have hs : sign = (-1 : E) ^ (σ.cycleType.sum + σ.cycleType.card) := by
      simp [sign, Equiv.Perm.sign_of_cycleType]
    have hl : σ.cycleType.sum ≤ m := by simpa using σ.sum_cycleType_le
    rw [map_smul, smul_eq_mul, ← mul_assoc, hs, ← pow_add,
      show m + (σ.cycleType.sum + σ.cycleType.card) = cycles + 2 * σ.cycleType.sum by unfold cycles; omega,
      pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
