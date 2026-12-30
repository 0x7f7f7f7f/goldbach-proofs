import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.LanglandsBridges.DanusJacquetTranslationKernel : (by
  classical
  exact
    ∀ (k G : Type) [Field k] [AddCommGroup G] [Fintype G],
      let D := Submodule.span k {g : G → k | ∃ (a : G) (f : G → k),
          g = fun x => f (x+a) - f x}
      ∀ g : G → k, (g ∈ D ↔ ∑ x, g x = 0)) := by
  intro k G _ _ _
  classical
  let S : Set (G → k) := {g | ∃ (a : G) (f : G → k),
    g = fun x => f (x+a) - f x}
  change ∀ g, g ∈ Submodule.span k S ↔ ∑ x, g x = 0
  intro g
  constructor
  · intro hg
    refine Submodule.span_induction (p := fun f _ => ∑ x, f x = 0) ?_ ?_ ?_ ?_ hg
    · intro u hu
      rcases hu with ⟨a, f, rfl⟩
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight a) f)
    · simp
    · intro u v _ _ hu hv
      simp only [Pi.add_apply, Finset.sum_add_distrib, hu, hv, add_zero]
    · intro c u _ hu
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu, mul_zero]
  · intro hg
    let v : G → G → k := fun x y =>
      (if y = x then g x else 0) - (if y = 0 then g x else 0)
    have hv (x : G) : v x ∈ Submodule.span k S := by
      apply Submodule.subset_span
      refine ⟨-x, fun y => if y = 0 then g x else 0, ?_⟩
      funext y
      simp only [v, ← sub_eq_add_neg, sub_eq_zero]
    have hs : (∑ x, v x) ∈ Submodule.span k S :=
      Submodule.sum_mem _ (fun x _ => hv x)
    have he : (∑ x, v x) = g := by
      funext y
      rw [Finset.sum_apply]
      change (∑ x : G, ((if y = x then g x else 0) -
        (if y = 0 then g x else 0))) = g y
      rw [Finset.sum_sub_distrib]
      have h₁ : (∑ x : G, if y = x then g x else 0) = g y := by
        simp
      have h₂ : (∑ x : G, if y = 0 then g x else 0) = 0 := by
        by_cases hy : y = 0
        · simpa only [ite_eq_left hy] using hg
        · simp only [ite_eq_right hy, Finset.sum_const_zero]
      rw [h₁, h₂, sub_zero]
    rw [← he]
    exact hs
