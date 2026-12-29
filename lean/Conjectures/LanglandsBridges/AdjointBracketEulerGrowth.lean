import Mathlib
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Endpoint

theorem Conjectures.LanglandsBridges.AdjointBracketEulerGrowth : (by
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
      ∀ (H : Set ((V ≃ₗ⁅K⁆ V) × Kˣ)) (g : ℕ), 1 < g →
        let stable := fun P : Submodule K V =>
          ∀ x ∈ P, ∀ a ∈ H, a.1 x ∈ P
        (∀ P, stable P → ∃ U', stable U' ∧ IsCompl P U') →
        (∃ m : ℕ, 0 < m ∧ ∀ a ∈ H, a.2 ^ m = 1) →
        let fixed := fun z : Q => ∀ g ∈ H, ∀ w : U, q w = z → act g w = z
        let D := fun n : ℕ => Submodule.span K {z : Q |
          ∃ (i j : ℕ) (x y : Q), i + j + 2 = n ∧
            x ∈ L i ∧ fixed x ∧ y ∈ L j ∧
            z = x * y - ((-1 : K) ^ ((i + 1) * (j + 1))) • (y * x)}
        let b := fun n : ℕ =>
          dim (L (n - 1)) - dim (D n)
        let d := fun k : ℕ => Module.finrank K
          (Submodule.span K {x : V | ∀ a ∈ H, (a.2 : K) ^ k • a.1 x = x})
        let inv := fun n : ℕ => Submodule.span K {z : Q |
          z ∈ L (n - 1) ∧ ∀ a ∈ H, ∀ w : U, q w = z → act a w - z ∈ D n}
        let mult := fun n : ℕ => (g - 1) * b n + (dim (inv n) - dim (D n))
        let Z : PowerSeries ℝ := PowerSeries.X
        let p := fun n : ℕ => PowerSeries.coeff n
          (∏ j ∈ Finset.Icc 1 n,
            (if Odd j then 1 + Z ^ j else (1 - Z ^ j)⁻¹) ^ mult j)
        Real.sqrt (7562 / 58) ≤ R ∧
        (d 1 ≤ 16 → 0 < b 2) ∧
        ((∀ a ∈ H, a.2 ^ 2 = 1) → d 0 ≤ 8 → d 1 ≤ 16 ∧ 0 < b 2) ∧
        (H.Infinite →
          Filter.limsup (fun n : ℕ => (b n : ℝ) ^ (n : ℝ)⁻¹) Filter.atTop = R ∧
          (0 < b 2 →
            Filter.Tendsto (fun n : ℕ => p n ^ (n : ℝ)⁻¹) Filter.atTop (nhds R) ∧
            ∀ (t : ℤ → ℕ) (s : ℕ → ℤ → ℕ),
              (∀ (n : ℕ) (i : ℤ), 30 * (2 * g - 2) < n →
                (t i : ℝ) * p n ≤ (s n i : ℝ)) →
              ∀ i : ℤ, 0 < t i → ∀ r : ℝ, r < R →
                ∃ N : ℕ, ∀ n : ℕ, N ≤ n → r < (s n i : ℝ) ^ (n : ℝ)⁻¹))) := by
  intro K _ _ _
  exact ABEG.target K
