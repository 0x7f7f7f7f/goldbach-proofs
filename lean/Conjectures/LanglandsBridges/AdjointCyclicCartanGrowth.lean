import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Adjoint

theorem Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
      let V := LieAlgebra.e₈ K
      let X : Set V := {x | x ≠ 0 ∧ ∀ y : V, ∃ a : K, ⁅x, ⁅x, y⁆⁆ = a • x}
      let h := fun m : ℕ =>
        Module.finrank K (Submodule.span K
          (Set.range fun p : Fin m → Module.Dual K V =>
            fun x : ↥X => ∏ i, p i x.val))
      let A : PowerSeries ℝ :=
        (PowerSeries.mk (fun j : ℕ => (-1 : ℝ) ^ j * (h j : ℝ)))⁻¹
      let R := (sSup {t : ℝ | 0 ≤ t ∧
        Summable (fun j : ℕ => |PowerSeries.coeff j A| * t ^ j)})⁻¹
      let W := fun n : ℕ => MultilinearMap (RingHom.id K) (fun _ : Fin n => V) K
      let word : ∀ n : ℕ, (Fin n → V) → Module.Dual K (W n) :=
        fun _ v => { toFun := fun f => f v
                     map_add' := by intros; rfl
                     map_smul' := by intros; rfl }
      let rel := fun n : ℕ => Submodule.span K {z : Module.Dual K (W n) |
        (∃ (v : Fin n → V) (i : Fin n), i.val + 1 < n ∧ v i ∈ X ∧
          v i = v (finRotate n i) ∧ z = word n v) ∨
        (∃ (v : Fin n → V) (k : ℕ), k ≤ n ∧
          z = word n v - ((-1 : K) ^ (k * (n - k))) •
            word n (v ∘ (finRotate n ^ k : Equiv.Perm (Fin n))))}
      let c := fun n : ℕ => Module.finrank K ((Module.Dual K (W n)) ⧸ rel n)
      let T := fun n : ℕ => Submodule.span K {f : W n |
        (∀ v : (Fin n → V), f (v ∘ finRotate n) = (-1 : K) ^ (n - 1) * f v) ∧
        (∀ (v : Fin n → V) (i : Fin n), v i ∈ X →
          v i = v (finRotate n i) → f v = 0)}
      39 < R ∧
      (∀ n : ℕ, 2 ≤ n → c n = Module.finrank K (T n)) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        R ^ n ≤ 5 * (n : ℝ) * (c n : ℝ) ∧
        4 * (n : ℝ) * (c n : ℝ) ≤ 9 * R ^ n)) := by
  intro K _ _ _
  exact ACG.adjoint_growth K
