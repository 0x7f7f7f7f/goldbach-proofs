import Mathlib
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.ConeBasis
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.HilbertCone
import Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.GrowthBounds
import Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.SeriesIdentities
import Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.SuperPBWBasis

theorem Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharZero K],
      let V := LieAlgebra.e₈ K
      let X : Set V := {x | x ≠ 0 ∧ ∀ y : V, ∃ a : K, ⁅x, ⁅x, y⁆⁆ = a • x}
      let h := fun m : ℕ =>
        Module.finrank K (Submodule.span K
          (Set.range fun p : Fin m → Module.Dual K V =>
            fun x : ↥X => ∏ i, p i x.val))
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
      let words := fun m : ℕ => Submodule.span K
        (Set.range fun v : Fin m → V => (List.ofFn fun j => e (v j)).prod)
      let a := fun m : ℕ => dim (words m)
      let l := fun m : ℕ => dim (L (m - 1))
      let t := (Polynomial.X : Polynomial ℝ)
      let Uc := fun n : ℕ =>
        PowerSeries.coeff n (∏ d ∈ Finset.Icc 1 n,
          let y := PowerSeries.C (t ^ (d - 1)) * PowerSeries.X ^ d
          if d % 2 = 1 then (∑ j ∈ Finset.range (n + 1), y ^ j) ^ (l d)
          else (1 + y) ^ (l d))
      let H := PowerSeries.mk (fun j : ℕ => (h j : ℝ))
      let J := PowerSeries.mk (fun j : ℕ => (-1 : ℝ) ^ j * (h j : ℝ))
      let S := PowerSeries.mk (fun j : ℕ => if j % 2 = 0 then (h (j / 2) : ℝ) else 0)
      let G := fun x : ℝ => PowerSeries.mk (fun n : ℕ => Polynomial.eval x (Uc n))
      (PowerSeries.mk (fun n : ℕ => (a n : ℝ))) * J = 1 ∧
      G (-1) = H ∧ G 1 * J = S ∧
      (∀ n : ℕ, 0 < n →
        (Uc n).coeff (n - 1) = (l n : ℝ) ∧
        (Real.sqrt (7562 / 58)) ^ n ≤ (a n : ℝ) ∧
        (a n : ℝ) ≤ Polynomial.eval 1 (Uc n)) ∧
      (∀ x : ℝ, 0 ≤ x → x < Real.sqrt (7562 / 58) →
        ∀ N : ℕ, ∃ n : ℕ, N < n ∧ x ^ n < (l n : ℝ))) := by
  intro K _ _ V X h U i I Q q e dim L words a l t Uc H J S G
  obtain ⟨B, hb⟩ := ACG.cone_basis K
  have hh : h = ACG.numH ACG.Std := ACG.h_eq_numH hb
  have ha : a = ACG.numN ACG.Std Finset.univ :=
    funext (Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.finrank_wordsSub_eq_numN
      B X ACG.std_poset hb)
  have hpbw : ∀ n : ℕ, (a n : ℝ) = PowerSeries.coeff n
      (∏ d ∈ Finset.Icc 1 n,
        if d % 2 = 1 then (1 + PowerSeries.X ^ d) ^ (l d)
        else (∑ j ∈ Finset.range (n + 1), (PowerSeries.X ^ d) ^ j) ^ (l d)) :=
    Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.finrank_wordsSub_eq_pbw_coeff B X
  have ha12 : ∀ n : ℕ, 0 < n → (12 : ℝ) ^ n ≤ (a n : ℝ) := by
    intro n hn
    rw [ha]
    exact Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.twelve_pow_le_numN_univ hn
  obtain ⟨hAJ, hG_neg1, hG1_J, ha_le_G1⟩ :=
    Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.series_identities
      (l := l) hh ha hpbw
  refine ⟨hAJ, hG_neg1, hG1_J, ?_, ?_⟩
  · intro n hn
    exact ⟨Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.Uc_coeff_pred l hn,
      Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.sqrt_bound_pow_le_of_twelve
        ha12 hn,
      ha_le_G1 n⟩
  · intro x hx0 hx N
    exact Conjectures.LanglandsBridges.AdjointCollisionHilbertProducts.limsup_l_ge_sqrt
      ha12 hpbw x hx0 hx N
