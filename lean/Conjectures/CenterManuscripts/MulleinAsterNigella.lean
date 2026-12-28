import Mathlib

theorem Conjectures.CenterManuscripts.MulleinAsterNigella : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); let I := fun p q r : ℚ => p ^ 2 + 12 * r; let J := fun p q r : ℚ => - 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2; let F := fun p q r u : ℚ => u ^ 4 + p * u ^ 2 + q * u + r; let H := fun p q r u : ℚ => 24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2); let T := fun p q r u : ℚ => (4 * u ^ 3 + 2 * p * u + q) * H p q r u - F p q r u * (96 * p * u ^ 3 + 216 * q * u ^ 2 + (288 * r - 24 * p ^ 2) * u - 12 * p * q); ∀ p q r u v : ℚ, v ^ 2 = F p q r u → v ≠ 0 → ((W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).b₂ = 0 ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).b₄ = - 864 * I p q r ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).b₆ = - 6912 * J p q r ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).b₈ = - 186624 * (I p q r) ^ 2 ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).c₄ = 20736 * I p q r ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).c₆ = 1492992 * J p q r ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).Δ = 1289945088 * (4 * (I p q r) ^ 3 - (J p q r) ^ 2) ∧ ((W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).Δ ≠ 0 ↔ 4 * (I p q r) ^ 3 - (J p q r) ^ 2 ≠ 0) ∧ (- (H p q r u) ^ 3 + 432 * I p q r * H p q r u * (F p q r u) ^ 2 - 1728 * J p q r * (F p q r u) ^ 3 = 9 * (T p q r u) ^ 2) ∧ (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).toAffine.Equation (- H p q r u / v ^ 2) (3 * T p q r u / v ^ 3) ∧ ((3 * T p q r u / v ^ 3) ^ 2 = (- H p q r u / v ^ 2) ^ 3 - 432 * I p q r * (- H p q r u / v ^ 2) - 1728 * J p q r))) := by
  intro W I J F H T p q r u v hv hv0
  have hId : - (H p q r u) ^ 3 + 432 * I p q r * H p q r u * (F p q r u) ^ 2 - 1728 * J p q r * (F p q r u) ^ 3 = 9 * (T p q r u) ^ 2 := by
    show - (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) ^ 3 + 432 * (p ^ 2 + 12 * r) * (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) * (u ^ 4 + p * u ^ 2 + q * u + r) ^ 2 - 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2) * (u ^ 4 + p * u ^ 2 + q * u + r) ^ 3 = 9 * ((4 * u ^ 3 + 2 * p * u + q) * (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) - (u ^ 4 + p * u ^ 2 + q * u + r) * (96 * p * u ^ 3 + 216 * q * u ^ 2 + (288 * r - 24 * p ^ 2) * u - 12 * p * q)) ^ 2
    ring
  have hDelta : (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).Δ = 1289945088 * (4 * (I p q r) ^ 3 - (J p q r) ^ 2) := by
    show - ((0 : ℚ) ^ 2 + 4 * 0) ^ 2 * (0 ^ 2 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)) + 4 * 0 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)) - 0 * 0 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0 ^ 2 - (- 432 * (p ^ 2 + 12 * r)) ^ 2) - 8 * (2 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0) ^ 3 - 27 * (0 ^ 2 + 4 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2))) ^ 2 + 9 * ((0 : ℚ) ^ 2 + 4 * 0) * (2 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0) * (0 ^ 2 + 4 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2))) = 1289945088 * (4 * (p ^ 2 + 12 * r) ^ 3 - (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2) ^ 2)
    ring
  have hEq : (3 * T p q r u / v ^ 3) ^ 2 = (- H p q r u / v ^ 2) ^ 3 - 432 * I p q r * (- H p q r u / v ^ 2) - 1728 * J p q r := by
    have hId2 := hId
    rw [← hv] at hId2
    calc (3 * T p q r u / v ^ 3) ^ 2 = (9 * (T p q r u) ^ 2) / v ^ 6 := by ring
      _ = (- (H p q r u) ^ 3 + 432 * I p q r * H p q r u * (v ^ 2) ^ 2 - 1728 * J p q r * (v ^ 2) ^ 3) / v ^ 6 := by rw [← hId2]
      _ = (- H p q r u / v ^ 2) ^ 3 - 432 * I p q r * (- H p q r u / v ^ 2) - 1728 * J p q r := by field_simp; ring
  have hPoint : (W (0, 0, 0, - 432 * I p q r, - 1728 * J p q r)).toAffine.Equation (- H p q r u / v ^ 2) (3 * T p q r u / v ^ 3) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (3 * ((4 * u ^ 3 + 2 * p * u + q) * (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) - (u ^ 4 + p * u ^ 2 + q * u + r) * (96 * p * u ^ 3 + 216 * q * u ^ 2 + (288 * r - 24 * p ^ 2) * u - 12 * p * q)) / v ^ 3) ^ 2 + 0 * (- (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) / v ^ 2) * (3 * ((4 * u ^ 3 + 2 * p * u + q) * (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) - (u ^ 4 + p * u ^ 2 + q * u + r) * (96 * p * u ^ 3 + 216 * q * u ^ 2 + (288 * r - 24 * p ^ 2) * u - 12 * p * q)) / v ^ 3) + 0 * (3 * ((4 * u ^ 3 + 2 * p * u + q) * (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) - (u ^ 4 + p * u ^ 2 + q * u + r) * (96 * p * u ^ 3 + 216 * q * u ^ 2 + (288 * r - 24 * p ^ 2) * u - 12 * p * q)) / v ^ 3) = (- (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) / v ^ 2) ^ 3 + 0 * (- (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) / v ^ 2) ^ 2 + (- 432 * (p ^ 2 + 12 * r)) * (- (24 * p * u ^ 4 + 72 * q * u ^ 3 + (144 * r - 12 * p ^ 2) * u ^ 2 - 12 * p * q * u + (24 * p * r - 9 * q ^ 2)) / v ^ 2) + (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2))
    have hEq2 := hEq
    show (3 * T p q r u / v ^ 3) ^ 2 + 0 * (- H p q r u / v ^ 2) * (3 * T p q r u / v ^ 3) + 0 * (3 * T p q r u / v ^ 3) = (- H p q r u / v ^ 2) ^ 3 + 0 * (- H p q r u / v ^ 2) ^ 2 + (- 432 * I p q r) * (- H p q r u / v ^ 2) + (- 1728 * J p q r)
    linear_combination hEq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hDelta, ?_, hId, hPoint, hEq⟩
  · show (0 : ℚ) ^ 2 + 4 * 0 = 0
    ring
  · show 2 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0 = - 864 * (p ^ 2 + 12 * r)
    ring
  · show (0 : ℚ) ^ 2 + 4 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)) = - 6912 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)
    ring
  · show (0 : ℚ) ^ 2 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)) + 4 * 0 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)) - 0 * 0 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0 ^ 2 - (- 432 * (p ^ 2 + 12 * r)) ^ 2 = - 186624 * (p ^ 2 + 12 * r) ^ 2
    ring
  · show ((0 : ℚ) ^ 2 + 4 * 0) ^ 2 - 24 * (2 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0) = 20736 * (p ^ 2 + 12 * r)
    ring
  · show - ((0 : ℚ) ^ 2 + 4 * 0) ^ 3 + 36 * ((0 : ℚ) ^ 2 + 4 * 0) * (2 * (- 432 * (p ^ 2 + 12 * r)) + 0 * 0) - 216 * (0 ^ 2 + 4 * (- 1728 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2))) = 1492992 * (- 2 * p ^ 3 + 72 * p * r - 27 * q ^ 2)
    ring
  · rw [hDelta]
    simp
