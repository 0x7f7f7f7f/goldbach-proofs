import Mathlib

open Matrix
open scoped ComplexOrder

namespace EP

theorem invert (m d : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)
    (ha : A.conjTranspose = A) (P : Matrix (Fin m) (Fin m) ℂ) (hp : A * P = 0)
    (hfix : ∀ u, A.mulVec u = 0 → P.mulVec u = u)
    (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    let D := fun z : ℂ => (1 - z⁻¹ * (t : ℂ)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℂ) - C * C.conjTranspose
    (A * (1-P) + D (t:ℂ) * P).det ≠ 0
    := by
  intro D hdet
  obtain ⟨u, hu, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.mul_sub, Matrix.mul_one, hp, sub_zero, Matrix.add_mulVec,
    ← Matrix.mulVec_mulVec] at he
  have hv : P *ᵥ u = 0 := by
    by_contra hn
    have haz : A *ᵥ (P *ᵥ u) = 0 := by rw [mulVec_mulVec, hp, zero_mulVec]
    have hz : star (P *ᵥ u) ᵥ* A = 0 := by
      simpa only [star_mulVec, ha, star_zero] using congrArg star haz
    have hh := congrArg (fun x => star (P *ᵥ u) ⬝ᵥ x) he
    dsimp only [D] at hh
    rw [dotProduct_add, dotProduct_mulVec, hz, zero_dotProduct, zero_add,
      sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, dotProduct_zero, sub_eq_zero] at hh
    have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr ht'
    have hc : (1 : ℂ) < (t : ℂ)⁻¹ * (t : ℂ)⁻¹ := by
      simpa only [Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv] using
        Complex.real_lt_real.mpr (one_lt_mul_of_lt_of_le hi hi.le)
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hc)
      (dotProduct_star_self_pos_iff.mpr hn)
    rw [hh] at hneg
    exact (not_lt_of_ge ((posSemidef_self_mul_conjTranspose C).dotProduct_mulVec_nonneg _)) hneg
  rw [hv, mulVec_zero, add_zero] at he
  exact hu ((hfix u he).symm.trans hv)

end EP
