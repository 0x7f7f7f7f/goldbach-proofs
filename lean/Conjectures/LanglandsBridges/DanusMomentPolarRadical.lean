import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusMomentPolarRadical : (∀ (k V : Type) [Field k] [NeZero (2:k)] [AddCommGroup V] [Module k V]
    (B : V →ₗ[k] V →ₗ[k] k) (A : Module.End k V),
    (∀ x y, B x y = -B y x) → (∀ x, (∀ y, B y x = 0) → x = 0) →
    (∀ x y, B (A x) y + B x (A y) = 0) →
    let q := fun x => B x (A x) / 2
    ∀ x, ((∀ y, q (x+y) = q x + q y) ↔ x ∈ LinearMap.ker A)) := by
  intro k V _ _ _ _ B A hsk hnd hadj
  change ∀ x, (∀ y, B (x + y) (A (x + y)) / 2 =
    B x (A x) / 2 + B y (A y) / 2) ↔ x ∈ LinearMap.ker A
  have hsym (x y : V) : B x (A y) = B y (A x) := by
    have h := hadj x y
    rw [hsk (A x) y, neg_add_eq_sub, sub_eq_zero] at h
    exact h
  have hpolar (x y : V) : B (x + y) (A (x + y)) / 2 =
      B x (A x) / 2 + B y (A y) / 2 + B y (A x) := by
    simp only [map_add, LinearMap.add_apply]
    rw [hsym x y]
    field_simp [NeZero.ne (2 : k)]
    ring
  intro x
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply hnd (A x)
    intro y
    have hy := h y
    rw [hpolar x y] at hy
    exact add_left_cancel (hy.trans (add_zero (B x (A x) / 2 + B y (A y) / 2)).symm)
  · intro hx y
    rw [hpolar x y]
    simp [hx]
