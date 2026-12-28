import Mathlib

theorem Conjectures.CenterManuscripts.KestrelMallowFen : (let poly := fun l : List (ℤ × ℕ × ℕ) => (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum; let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (c : ℤ × ℤ × ℤ × ℤ × ℤ) (x : ℚ), ((∃ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ IsSquare (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2)) ∧ (∀ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y ↔ (2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2)) ∧ (∀ y : ℚ, MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ↔ (2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2)) ∧ (∀ z : ℚ, z ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) → (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x (((-z) - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) ∧ MvPolynomial.aeval ![x, ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0) ∧ (∀ y1 y2 : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y1 → (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y2 → y2 = y1 ∨ y2 = -y1 - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) ∧ ((∃ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ ∃ z : ℚ, z ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2))) := by
  intro poly W c x
  have hpoly : ∀ l : List (ℤ × ℕ × ℕ), poly l = (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2 : ℤ × ℕ × ℕ → MvPolynomial (Fin 2) ℤ)).sum := fun l => rfl
  have heval : ∀ y : ℚ, MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y - x ^ 3 - (c.2.1 : ℚ) * x ^ 2 - (c.2.2.2.1 : ℚ) * x - (c.2.2.2.2 : ℚ) := by
    intro y
    simp [hpoly] <;> push_cast <;> ring
  have heq : ∀ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y ↔ y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y = x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ) := by
    intro y
    rw [WeierstrassCurve.Affine.equation_iff]
  have hkey : ∀ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y ↔ (2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) := by
    intro y
    rw [heq y]
    constructor <;> intro h
    · linear_combination 4 * h
    · have h2 : 4 * (y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y) = 4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) := by
        linear_combination h
      linarith
  have hpolykey : ∀ y : ℚ, MvPolynomial.aeval ![x, y] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 ↔ (2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) := by
    intro y
    rw [heval y]
    constructor <;> intro h
    · linear_combination 4 * h
    · have h2 : 4 * (y ^ 2 + (c.1 : ℚ) * x * y + (c.2.2.1 : ℚ) * y - x ^ 3 - (c.2.1 : ℚ) * x ^ 2 - (c.2.2.2.1 : ℚ) * x - (c.2.2.2.2 : ℚ)) = 0 := by
        linear_combination h
      linarith
  have hex : (∃ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ IsSquare (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) := by
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨(2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)), by linear_combination -((hkey y).mp hy)⟩
    · rintro ⟨z, hz⟩
      refine ⟨((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2), (hkey ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)).mpr ?_⟩
      have hz2 : z ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) := by linear_combination -hz
      linear_combination hz2
  have hroots : ∀ z : ℚ, z ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) → (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x (((-z) - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) ∧ MvPolynomial.aeval ![x, ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)] (poly [(1, 0, 2), (c.1, 1, 1), (c.2.2.1, 0, 1), (-1, 3, 0), (-c.2.1, 2, 0), (-c.2.2.2.1, 1, 0), (-c.2.2.2.2, 0, 0)]) = 0 := by
    intro z hz
    refine ⟨(hkey ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)).mpr ?_, (hkey (((-z) - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)).mpr ?_, (hpolykey ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2)).mpr ?_⟩ <;> linear_combination hz
  have hpair : ∀ y1 y2 : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y1 → (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y2 → y2 = y1 ∨ y2 = -y1 - (c.1 : ℚ) * x - (c.2.2.1 : ℚ) := by
    intro y1 y2 h1 h2
    have hs : (2 * y2 + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 = (2 * y1 + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2 := by rw [(hkey y2).mp h2, (hkey y1).mp h1]
    have hfac : (y2 - y1) * (y2 + y1 + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) = 0 := by
      linear_combination hs / 4
    rcases mul_eq_zero.mp hfac with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hexz : (∃ y : ℚ, (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x y) ↔ ∃ z : ℚ, z ^ 2 = (4 * (x ^ 3 + (c.2.1 : ℚ) * x ^ 2 + (c.2.2.2.1 : ℚ) * x + (c.2.2.2.2 : ℚ)) + ((c.1 : ℚ) * x + (c.2.2.1 : ℚ)) ^ 2) ∧ (W ((c.1 : ℚ), (c.2.1 : ℚ), (c.2.2.1 : ℚ), (c.2.2.2.1 : ℚ), (c.2.2.2.2 : ℚ))).toAffine.Equation x ((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨(2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)), (hkey y).mp hy, ?_⟩
      have hy2 : (((2 * y + (c.1 : ℚ) * x + (c.2.2.1 : ℚ)) - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2) = y := by ring
      rw [hy2]
      exact hy
    · rintro ⟨z, -, hz⟩
      exact ⟨((z - (c.1 : ℚ) * x - (c.2.2.1 : ℚ)) / 2), hz⟩
  exact ⟨hex, hkey, hpolykey, hroots, hpair, hexz⟩
