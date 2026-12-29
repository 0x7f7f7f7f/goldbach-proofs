import Mathlib
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Endpoint

theorem Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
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
      let act := fun g : (V ≃ₗ⁅K⁆ V) × Kˣ =>
        TensorAlgebra.lift K
          ((g.2 : K)⁻¹ • (e.comp g.1.toLinearEquiv.toLinearMap))
      ∀ (C : Submodule K V) (H : Set ((V ≃ₗ⁅K⁆ V) × Kˣ)),
        Module.finrank K ↥C = 8 →
        (∀ x ∈ C, ∀ y ∈ C, ⁅x, y⁆ = 0) →
        (∀ x ∈ C, Submodule.span K {y : V | ∃ c : K, ⁅x, y⁆ = c • y} = ⊤) →
        (∀ g : V ≃ₗ⁅K⁆ V, (∀ x ∈ C, g x = x) → (g, 1) ∈ H) →
        let fixed := fun z : Q => ∀ g ∈ H, ∀ w : U, q w = z → act g w = z
        let D := fun n : ℕ => Submodule.span K {z : Q |
          ∃ (i j : ℕ) (x y : Q), i + j + 2 = n ∧
            x ∈ L i ∧ fixed x ∧ y ∈ L j ∧
            z = x * y - ((-1 : K) ^ ((i + 1) * (j + 1))) • (y * x)}
        let b := fun n : ℕ =>
          dim (L (n - 1)) - dim (D n)
        Filter.limsup (fun n : ℕ => (b n : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop = R ∧
          Real.sqrt (7562 / 58) ≤ R) := by
  intro K _ _ _
  exact ATQ.target K
