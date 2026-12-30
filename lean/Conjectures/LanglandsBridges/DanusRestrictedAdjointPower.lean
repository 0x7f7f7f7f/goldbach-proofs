import Mathlib

theorem Conjectures.LanglandsBridges.DanusRestrictedAdjointPower : (by
  classical
  exact
    ∀ (A : Type) [Ring A] [CharP A 3] (x : A),
      let D : A →+ A := AddMonoidHom.mulLeft x - AddMonoidHom.mulRight x
      (∀ y, (D^[27]) y = x^27 * y - y * x^27) ∧
        ((∀ y, (D^[27]) y = 0) ↔ ∀ y, Commute (x^27) y)) := by
  intro A _ _ x D
  have h3 : (3 : A) = 0 := by exact_mod_cast CharP.cast_eq_zero A 3
  let f : A → A → A := fun x y => x * y - y * x
  have hD : (D : A → A) = f x := by
    funext y
    simp [D, f]
  have hf : ∀ x, (f x)^[3] = f (x^3) := by
    intro x
    funext y
    change f x (f x (f x y)) = f (x^3) y
    have h : f x (f x (f x y)) - f (x^3) y = 3 * (x*y*x*x - x*x*y*x) := by
      simp only [f]
      noncomm_ring
    rw [h3, zero_mul] at h
    exact sub_eq_zero.mp h
  have key : ∀ y, (D^[27]) y = x^27 * y - y * x^27 := by
    intro y
    rw [hD, show 27 = 3 * (3 * 3) from rfl, Function.iterate_mul, hf, Function.iterate_mul, hf, hf,
      ← pow_mul, ← pow_mul]
  refine ⟨key, ?_⟩
  constructor
  · intro h y
    have h1 := h y
    rw [key] at h1
    exact sub_eq_zero.mp h1
  · intro h y
    rw [key]
    exact sub_eq_zero.mpr (h y)
