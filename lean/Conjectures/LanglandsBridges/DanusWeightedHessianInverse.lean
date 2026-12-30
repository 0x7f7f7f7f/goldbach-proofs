import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusWeightedHessianInverse : (∀ (k I : Type) [Field k] [CharP k 3] [Fintype I] (d : I → k),
    (∀ i, d i ≠ 0) → (∑ i, d i) ≠ 1 →
    ∃ e : (I → k) ≃ₗ[k] (I → k), (∀ x i, e x i = d i * ((∑ j, d j * x j) - x i)) ∧
      ∀ y i, e.symm y i = (∑ j, y j) / ((∑ j, d j) - 1) - y i / d i) := by
  classical
  intro k I _ _ _ d hd hD
  let D : k := ∑ i, d i
  let S : (I → k) → k := fun x => ∑ i, d i * x i
  let T : (I → k) → (I → k) := fun x i => d i * (S x - x i)
  let V : (I → k) → (I → k) := fun y i => (∑ j, y j) / (D - 1) - y i / d i
  have hD' : D - 1 ≠ 0 := sub_ne_zero.mpr hD
  have hST : ∀ x, (∑ i, T x i) = (D - 1) * S x := by
    intro x
    dsimp [T]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change D * S x - S x = _
    ring
  have hSV : ∀ y, S (V y) = (∑ j, y j) / (D-1) := by
    intro y
    dsimp [S,V]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hs : ∑ i, d i * (y i / d i) = ∑ i, y i := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [hd i]
    rw [hs]
    change D * ((∑ j, y j) / (D-1)) - ∑ j, y j = _
    field_simp [hD']
    ring
  let e : (I → k) ≃ₗ[k] (I → k) :=
    { toFun := T
      invFun := V
      left_inv := by
        intro x
        funext i
        dsimp [V]
        rw [hST]
        dsimp [T]
        field_simp [hD', hd i]
        ring
      right_inv := by
        intro y
        funext i
        dsimp [T]
        rw [hSV]
        dsimp [V]
        field_simp [hd i]
        ring
      map_add' := by
        intro x y
        have hs : S (x+y) = S x+S y := by
          simp [S, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        funext i
        dsimp [T]
        rw [hs]
        ring
      map_smul' := by
        intro c x
        have hs : S (c • x) = c * S x := by
          dsimp [S]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        funext i
        dsimp [T]
        rw [hs]
        ring }
  exact ⟨e, fun _ _ => rfl, fun _ _ => rfl⟩
