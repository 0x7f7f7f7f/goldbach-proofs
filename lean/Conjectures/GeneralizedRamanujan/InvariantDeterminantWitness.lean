import Mathlib

theorem Conjectures.GeneralizedRamanujan.InvariantDeterminantWitness : (by
  classical
  exact ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (W : Type) [Group W] (ρ : W →* H) (F : W) (n r : ℕ) (A : H →* Matrix (Fin n) (Fin n) ℂ) (i : Matrix (Fin n) (Fin r) ℂ) (p : Matrix (Fin r) (Fin n) ℂ) (D : Multiplicative ℤ →* Matrix (Fin r) (Fin r) ℂ), (Continuous A ∧ p * i = 1 ∧ A (ρ F) * i = i * D (Multiplicative.ofAdd 1) ∧ (D (Multiplicative.ofAdd 1)).det ≠ 0 ∧ ‖(D (Multiplicative.ofAdd 1)).det‖ < 1) → ∃ f : H → ℂ, f = (fun h => (p * A h * i).det) ∧ Continuous f ∧ (∀ m : ℤ, f (ρ (F^m)) = f (ρ F)^m) ∧ f (ρ F) ≠ 0 ∧ ‖f (ρ F)‖ < 1) := by
  classical
  intro H _ _ _ _ W _ ρ F n r A i p D ⟨hcont, hpi, hinter, hdet_ne, hdet_lt⟩
  let f : H → ℂ := fun h => (p * A h * i).det
  have hf_cont : Continuous f := by
    dsimp [f]
    refine Continuous.matrix_det (continuous_matrix fun a b => ?_)
    have hmul1 : Continuous (fun h : H => p * A h) :=
      continuous_matrix fun r₁ c₁ => by
        simp only [Matrix.mul_apply]
        fun_prop
    have : (fun h : H => (p * A h * i) a b) = fun h : H => ∑ k : Fin n, (p * A h) a k * i k b := by
      ext h; simp [Matrix.mul_apply]
    rw [this]
    fun_prop
  have hfF_eq : p * A (ρ F) * i = D (Multiplicative.ofAdd 1) := by
    rw [Matrix.mul_assoc, hinter, ← Matrix.mul_assoc, hpi, one_mul]
  have hfF : f (ρ F) = (D (Multiplicative.ofAdd 1)).det := by
    dsimp [f]; rw [hfF_eq]
  have hinter_inv : A (ρ F⁻¹) * i = i * D (Multiplicative.ofAdd (-1)) := by
    have hD_mul : D (Multiplicative.ofAdd 1) * D (Multiplicative.ofAdd (-1)) = 1 := by
      rw [← map_mul, ← ofAdd_add]
      simp
    have hA_mul : A (ρ F⁻¹) * A (ρ F) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
    calc A (ρ F⁻¹) * i
        = A (ρ F⁻¹) * (i * (1 : Matrix (Fin r) (Fin r) ℂ)) := by rw [Matrix.mul_one]
      _ = A (ρ F⁻¹) * (i * (D (Multiplicative.ofAdd 1) * D (Multiplicative.ofAdd (-1)))) := by rw [hD_mul]
      _ = A (ρ F⁻¹) * ((i * D (Multiplicative.ofAdd 1)) * D (Multiplicative.ofAdd (-1))) := by simp [Matrix.mul_assoc]
      _ = A (ρ F⁻¹) * ((A (ρ F) * i) * D (Multiplicative.ofAdd (-1))) := by rw [← hinter]
      _ = (A (ρ F⁻¹) * A (ρ F)) * (i * D (Multiplicative.ofAdd (-1))) := by simp [Matrix.mul_assoc]
      _ = i * D (Multiplicative.ofAdd (-1)) := by rw [hA_mul, Matrix.one_mul]
  have hinter_zpow : ∀ m : ℤ, A (ρ (F ^ m)) * i = i * D (Multiplicative.ofAdd m) := by
    intro m
    induction m using Int.induction_on with
    | zero =>
      simp
    | succ k ih =>
      rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by omega, zpow_add, zpow_one, map_mul, map_mul,
          Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hinter, Matrix.mul_assoc, ← map_mul, ← ofAdd_add]
    | pred k ih =>
      rw [show (-(k : ℤ) - 1) = -1 + (-(k : ℤ)) by omega, zpow_add, zpow_neg_one, map_mul, map_mul,
          Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hinter_inv, Matrix.mul_assoc, ← map_mul, ← ofAdd_add]
  have hdet_zpow : ∀ m : ℤ, (D (Multiplicative.ofAdd m)).det = (D (Multiplicative.ofAdd 1)).det ^ m := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (k : ℤ) + 1 = (k : ℤ) + 1 from rfl, ofAdd_add, map_mul, Matrix.det_mul, ih,
          zpow_add₀ hdet_ne, zpow_one]
    | pred k ih =>
      rw [show (-(k : ℤ) - 1) = -(k : ℤ) + (-1) by omega, ofAdd_add, map_mul, Matrix.det_mul, ih,
          zpow_add₀ hdet_ne, zpow_neg_one]
      congr 1
      have hmul : (D (Multiplicative.ofAdd (-1))).det * (D (Multiplicative.ofAdd 1)).det = 1 := by
        rw [← Matrix.det_mul, ← map_mul, ← ofAdd_add]
        simp
      exact eq_inv_of_mul_eq_one_left hmul
  refine ⟨f, rfl, hf_cont, ?_, hfF ▸ hdet_ne, hfF ▸ hdet_lt⟩
  intro m
  dsimp [f]
  rw [Matrix.mul_assoc, hinter_zpow m, ← Matrix.mul_assoc, hpi, Matrix.one_mul, hdet_zpow m, hfF_eq]
