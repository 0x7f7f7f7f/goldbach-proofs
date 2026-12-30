import Mathlib

theorem Conjectures.LanglandsBridges.DanusPolarRadicalDescent : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
      (q : V → k) (B : V →ₗ[k] V →ₗ[k] k),
      (∀ x y, q (x+y) = q x + q y + B x y) →
      (∀ x ∈ LinearMap.ker B, q x = 0) →
      ∃ f : (V ⧸ LinearMap.ker B) → k,
        (∀ x, f (Submodule.Quotient.mk x) = q x) ∧
        (∀ u, (∀ v, f (u+v) = f u + f v) → u = 0)) := by
  intro k V _ _ _ _ q B h hq
  have hsym : ∀ x y, B x y = B y x := by
    intro x y
    have h1 := h x y
    have h2 := h y x
    rw [add_comm y x] at h2
    linear_combination h2 - h1
  have hinv : ∀ x n, n ∈ LinearMap.ker B → q (x + n) = q x := by
    intro x n hn
    have h1 : B n = 0 := hn
    rw [h, hq n hn, hsym, h1]
    simp
  refine ⟨Quotient.lift q ?_, fun _ => rfl, ?_⟩
  · intro x y hxy
    have h1 : -x + y ∈ LinearMap.ker B := QuotientAddGroup.leftRel_apply.mp hxy
    have h2 := hinv x _ h1
    rw [add_neg_cancel_left] at h2
    exact h2.symm
  · intro u
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    intro hu
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    change B x = 0
    apply LinearMap.ext
    intro y
    have h1 : q (x + y) = q x + q y := hu (Submodule.Quotient.mk y)
    rw [h] at h1
    change B x y = 0
    linear_combination h1
