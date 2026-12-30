import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

theorem Conjectures.LanglandsBridges.DanusOrthogonalTripleExclusion : (by
  classical
  exact
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V]
      (B : V →ₗ[ℚ] V →ₗ[ℚ] ℚ) (r : Fin 3 → V) (x : V),
      (∀ i j, B (r i) (r j) = if i = j then 2 else 0) →
      B x x = 2 → (∀ i, |B x (r i)| ≤ 1) →
      x ∉ Submodule.span ℚ (Set.range r)) := by
  classical
  intro V _ _ B r x hgram hxx hbound hxmem
  have hexp : ∀ y ∈ Submodule.span ℚ (Set.range r),
      y = ∑ i : Fin 3, (B y (r i) / 2) • r i := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      rw [Finset.sum_eq_single j]
      · rw [hgram j j]
        simp
      · intro i _ hij
        rw [hgram j i, if_neg (Ne.symm hij)]
        simp
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    | zero =>
      simp
    | add y1 y2 _ _ ih1 ih2 =>
      conv_lhs => rw [ih1, ih2]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_add, LinearMap.add_apply, add_div, add_smul]
    | smul c y _ ih =>
      conv_lhs => rw [ih]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_assoc, smul_smul]
  have hx_eq := hexp x hxmem
  have hBxx : B x x = ∑ i : Fin 3, (B x (r i) / 2) * B x (r i) := by
    conv_lhs => arg 2; rw [hx_eq]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
  rw [hxx, Fin.sum_univ_three] at hBxx
  have hsq : ∀ i : Fin 3, B x (r i) * B x (r i) ≤ 1 := by
    intro i
    have hi := abs_le.mp (hbound i)
    nlinarith
  have h0 := hsq 0
  have h1 := hsq 1
  have h2 := hsq 2
  linarith
