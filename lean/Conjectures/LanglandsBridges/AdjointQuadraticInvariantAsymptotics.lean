import Mathlib
import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.Conclusion

theorem Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K],
      let V := LieAlgebra.e₈ K
      let X : Set V := {x | x ≠ 0 ∧ ∀ y : V, ∃ a : K, ⁅x, ⁅x, y⁆⁆ = a • x}
      let h := fun m : ℕ =>
        Module.finrank K (Submodule.span K
          (Set.range fun p : Fin m → Module.Dual K V =>
            fun x : ↥X => ∏ i, p i x.val))
      let F : PowerSeries ℝ :=
        (PowerSeries.mk (fun j : ℕ => (-1 : ℝ) ^ j * (h j : ℝ)))⁻¹
      let R := (sSup {t : ℝ | 0 ≤ t ∧
        Summable (fun j : ℕ => |PowerSeries.coeff j F| * t ^ j)})⁻¹
      let U := TensorAlgebra K V
      let i : V →ₗ[K] U := TensorAlgebra.ι K
      let I : RingCon U := ringConGen (fun x y : U =>
        ∃ v ∈ X, x = i v * i v ∧ y = 0)
      let Q := I.Quotient
      let q : U →ₐ[K] Q := RingCon.mkₐ K I
      let e : V →ₗ[K] Q := q.toLinearMap.comp i
      let dim : Submodule K Q → ℕ := fun P => Module.finrank K ↥P
      let L : ℕ → Submodule K Q :=
        Nat.rec (motive := fun _ => Submodule K Q) (LinearMap.range e)
          (fun j B => Submodule.span K {z : Q |
            ∃ (v : V) (b : Q), b ∈ B ∧
              z = e v * b - ((-1 : K) ^ (j + 1)) • (b * e v)})
      let act := fun g : V ≃ₗ⁅K⁆ V =>
        TensorAlgebra.lift K (e.comp g.toLinearEquiv.toLinearMap)
      let inv := fun m : ℕ => Submodule.span K {z : Q |
        z ∈ L m ∧ ∀ (g : V ≃ₗ⁅K⁆ V) (w : U), q w = z → act g w = z}
      let l := fun a : ℕ => dim (L (a - 1))
      let u := fun a : ℕ => dim (inv (a - 1))
      15 ≤ R ∧
      (∀ a : ℕ, 1 ≤ a → 0 < l a) ∧
      Filter.Tendsto (fun a : ℕ => (a : ℝ) * (l a : ℝ) / R ^ a)
        Filter.atTop (nhds 1) ∧
      (∃ C : ℝ, 0 < C ∧
        Filter.Tendsto (fun a : ℕ => (a : ℝ) ^ 125 * (u a : ℝ) / R ^ a)
          Filter.atTop (nhds C))) := by
  intro K _ _
  exact AQ.result K
