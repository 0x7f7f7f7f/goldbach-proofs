import Mathlib

theorem Conjectures.LanglandsBridges.PolarizedShearCovariance : (by
  classical
  exact
    ∀ (V R : Type) [AddCommGroup V] [AddCommGroup R]
      (B : V →+ (V →+ R)) (L : V →+ V) (Q : V → R) (ψ : R → ℂ),
      ψ 0 = 1 →
      (∀ a b, ψ (a + b) = ψ a * ψ b) →
      (∀ u v, Q (u + v) = Q u + Q v + B (L u) v) →
      (∀ u, B (L u) u = Q u + Q u) →
      let P := fun (x y : V) (t : R) (f : V → ℂ) (u : V) =>
        ψ (t + B y (u + x)) * f (u + x)
      let N := fun (f : V → ℂ) (u : V) => ψ (-Q u) * f u
      (∀ x y t a b s f, P x y t (P a b s f) =
        P (x + a) (y + b) (t + s - B y a) f) ∧
      (∀ x y t f, N (P x y t f) = P x (y + L x) (t - Q x) (N f))) := by

  intro V R _ _ B L Q ψ _ hψ hQ hB P N
  constructor
  · intro x y t a b s f
    funext u
    dsimp [P]
    rw [← mul_assoc, ← hψ, ← add_assoc u x a]
    congr 2
    simp only [map_add, AddMonoidHom.add_apply]
    abel
  · intro x y t f
    funext u
    dsimp [P,N]
    rw [← mul_assoc, ← hψ, ← mul_assoc, ← hψ]
    congr 2
    rw [add_comm u x, hQ]
    simp only [map_add, AddMonoidHom.add_apply, hB]
    abel
