import Mathlib

theorem Conjectures.LanglandsBridges.DanusCliffordSkewNorm : (by
  classical
  exact
    ∀ (k A : Type) [Field k] [CharZero k] [Ring A] [Algebra k A]
      (u v : A) (a b c d : k),
      u*u = algebraMap k A a → v*v = algebraMap k A b →
      u*v + v*u = algebraMap k A c →
      let C := u*v - algebraMap k A (c/2)
      let N := d^2 + a*b - c^2/4
      let D := algebraMap k A d
      (D+C)*(D-C) = algebraMap k A N ∧
      (D-C)*(D+C) = algebraMap k A N ∧
      (N ≠ 0 → IsUnit (D+C) ∧
        (D+C) * u * (D-C) ∈ Submodule.span k ({u,v} : Set A))) := by
  intro k A _ _ _ _ u v a b c d hu hv huv
  rw [Algebra.algebraMap_eq_smul_one] at hu hv huv
  have hvu : v*u = c • (1:A) - u*v := by rw [← huv]; abel
  have h1 : v*(u*v) = c • v - b • u := by
    rw [← mul_assoc, hvu, sub_mul, mul_assoc, hv, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have h2 : u*(v*u) = c • u - a • v := by
    rw [hvu, mul_sub, ← mul_assoc, hu, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  intro C N D
  have hC : C = u*v - (c/2) • (1:A) := by
    simp only [C]
    rw [Algebra.algebraMap_eq_smul_one]
  have hD : D = d • (1:A) := Algebra.algebraMap_eq_smul_one d
  have hN : algebraMap k A N = (d^2 + a*b - c^2/4) • (1:A) := Algebra.algebraMap_eq_smul_one _
  have hCC : C*C = (c^2/4 - a*b) • (1:A) := by
    rw [hC]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc, h1, hu]
    module
  have hCu : C*u = (c/2) • u - a • v := by
    rw [hC, sub_mul, mul_assoc, h2, smul_mul_assoc, one_mul]
    module
  have huC : u*C = a • v - (c/2) • u := by
    rw [hC, mul_sub, ← mul_assoc, hu, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  have hCv : C*v = b • u - (c/2) • v := by
    rw [hC, sub_mul, mul_assoc, hv, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  have hvC : v*C = (c/2) • v - b • u := by
    rw [hC, mul_sub, h1, mul_smul_comm, mul_one]
    module
  clear_value C D
  have e1 : (D+C)*(D-C) = algebraMap k A N := by
    rw [hN, hD]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hCC]
    module
  have e2 : (D-C)*(D+C) = algebraMap k A N := by
    rw [hN, hD]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hCC]
    module
  refine ⟨e1, e2, fun hN0 => ⟨?_, ?_⟩⟩
  · refine ⟨⟨D+C, N⁻¹ • (D-C), ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, e1, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN0, one_smul]
    · rw [smul_mul_assoc, e2, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hN0, one_smul]
  · rw [Submodule.mem_span_pair]
    refine ⟨d^2 - a*b + c^2/4 + d*c, -(2*d*a), ?_⟩
    rw [hD]
    simp only [add_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hCu, huC, hvC]
    module
