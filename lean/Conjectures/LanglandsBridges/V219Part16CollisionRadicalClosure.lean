import Mathlib

theorem Conjectures.LanglandsBridges.V219Part16CollisionRadicalClosure : (by
  classical
  exact
    ∀ (I B C : Type) [CommRing B] [CommRing C] (π : B →+* C)
      (R A : I → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
      [∀ i, CommRing (A i)] [∀ i, Algebra (R i) (A i)]
      [∀ i, Module.Finite (R i) (A i)] [∀ i, Module.Free (R i) (A i)]
      (f : ∀ i, B →+* A i) (r : ℕ),
      (∀ i, Module.finrank (R i) (A i) = r) →
      (∀ b, (∀ i, f i b = 0) → π b = 0) →
      ∀ b, (∀ i, IsNilpotent (f i b)) →
        (∀ i, f i b ^ r = 0) ∧ IsNilpotent (π b)) := by
  classical
  intro I B C _ _ π R A _ _ _ _ _ _ f r hr hπ b hb
  have h1 : ∀ i, f i b ^ r = 0 := by
    intro i
    have h2 : IsNilpotent (Algebra.lmul (R i) (A i) (f i b)) := (hb i).map _
    have h3 := (LinearMap.isNilpotent_iff_charpoly _).mp h2
    have h4 := LinearMap.aeval_self_charpoly (Algebra.lmul (R i) (A i) (f i b))
    rw [h3, hr, map_pow, Polynomial.aeval_X, ← map_pow] at h4
    have h5 := LinearMap.congr_fun h4 1
    have h6 : Algebra.lmul (R i) (A i) (f i b ^ r) 1 = f i b ^ r := mul_one _
    rw [← h6, h5]; rfl
  exact ⟨h1, r, by rw [← map_pow]; exact hπ _ fun i => by rw [map_pow, h1]⟩
