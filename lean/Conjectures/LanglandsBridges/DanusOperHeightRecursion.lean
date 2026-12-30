import Mathlib

theorem Conjectures.LanglandsBridges.DanusOperHeightRecursion : (by
  classical
  exact
    ∀ (R V : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] [AddCommGroup V]
      [Module R V] (z : R) (A : ℕ → Module.End R V) (n : ℕ),
      (∀ a : R, a ≠ 0 → Function.Injective (fun v : V => a • v)) → z ≠ 0 →
      let H := fun x : ℕ → V => ∀ j < n, (((j+2:ℕ) : R)*z) • x (j+1) = A j (x j)
      (∀ x y, H x → H y → x 0 = y 0 → ∀ i ≤ n, x i = y i) ∧
      ∀ v : V, ∃ x, H x ∧ x 0 = z^n • v ∧ ∀ i ≤ n, ∃ u, x i = z^(n-i) • u) := by
  intro R V _ _ _ _ _ z A n inj hz H
  let f := algebraMap ℚ R
  have unit (j : ℕ) : (((j+2:ℕ) : R) * f (((j+2:ℕ) : ℚ)⁻¹)) = 1 := by
    rw [← map_natCast f, ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  constructor
  · intro x y hx hy e i hi
    induction i with
    | zero => exact e
    | succ j ih =>
      have ne : ((j+2:ℕ) : R) ≠ 0 := by
        intro bad
        have hh := unit j
        rw [bad, zero_mul] at hh
        exact zero_ne_one hh
      apply inj _ (mul_ne_zero ne hz)
      dsimp only
      rw [hx j hi, hy j hi, ih (by omega)]
  · intro v
    let u : ℕ → V := Nat.rec v (fun j t => f (((j+2:ℕ) : ℚ)⁻¹) • A j t)
    refine ⟨fun i => z^(n-i) • u i, ?_, by simp [u], fun i _ => ⟨u i,rfl⟩⟩
    intro j hj
    change (((j+2:ℕ) : R)*z) • (z^(n-(j+1)) • (f (((j+2:ℕ) : ℚ)⁻¹) • A j (u j))) =
      A j (z^(n-j) • u j)
    rw [map_smul, smul_smul, smul_smul, show n-j = n-(j+1)+1 by omega, pow_succ]
    congr 1
    calc
      _ = (((j+2:ℕ) : R) * f (((j+2:ℕ) : ℚ)⁻¹)) * (z^(n-(j+1)) * z) := by ring
      _ = _ := by rw [unit, one_mul]
