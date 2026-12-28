import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

theorem weights (p h r : ℕ) [Fact p.Prime] (a : Fin h → Fin r → ℤ)
    (k : Fin h → ℕ) (m : ℕ) :
    let det := fun (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) =>
      (Matrix.of fun x y => a (I x) (J y)).det
    let B := fun i : Fin h => ((p : ℚ_[p]) ^ k i)⁻¹ • (fun j => (a i j : ℚ_[p]))
    let val := fun (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) =>
      ‖(Matrix.of fun i j => B (I i) (J j)).det‖
    (∀ t I J, val t I J ≤ (p : ℝ)^m) →
    (∃ t I J, val t I J = (p : ℝ)^m) →
      (∀ t I J, det t I J ≠ 0 →
        (∑ i, k (I i)) ≤ m + padicValInt p (det t I J)) ∧
      (∃ t I J, det t I J ≠ 0 ∧
        (∑ i, k (I i)) = m + padicValInt p (det t I J)) := by
  intro det B val upper hit
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : 0 < (p : ℝ) := zero_lt_one.trans hp
  have raw (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) :
      val t I J = (p : ℝ) ^ (∑ i, k (I i)) * ‖(det t I J : ℚ_[p])‖ := by
    let M := Matrix.of fun i j => a (I i) (J j)
    have he : (Matrix.of fun i j => B (I i) (J j)).det =
        (∏ i, ((p : ℚ_[p]) ^ k (I i))⁻¹) * (M.det : ℚ_[p]) := by
      rw [Int.cast_det]
      exact Matrix.det_mul_column (fun i => ((p : ℚ_[p]) ^ k (I i))⁻¹)
        (M.map (Int.castRingHom ℚ_[p]))
    unfold val
    rw [he, norm_mul, norm_prod]
    simp only [norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv, prod_pow_eq_pow_sum]
    rfl
  have formula (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) (hn : det t I J ≠ 0) :
      val t I J = (p : ℝ) ^ (∑ i, k (I i)) / (p : ℝ) ^ padicValInt p (det t I J) := by
    rw [raw, Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hn),
      Padic.valuation_intCast, zpow_neg, zpow_natCast, div_eq_mul_inv]
  constructor
  · intro t I J hn
    have hu := upper t I J
    rw [formula t I J hn, div_le_iff₀ (pow_pos hp0 _), ← pow_add,
      pow_le_pow_iff_right₀ hp] at hu
    exact hu
  · obtain ⟨t, I, J, hv⟩ := hit
    have hn : det t I J ≠ 0 := by
      intro hz
      rw [raw, hz, Int.cast_zero, norm_zero, mul_zero] at hv
      exact (pow_pos hp0 m).ne hv
    refine ⟨t, I, J, hn, ?_⟩
    rw [formula t I J hn, div_eq_iff (pow_pos hp0 _).ne', ← pow_add] at hv
    exact pow_right_injective₀ hp0 hp.ne' hv

end JumpMax
