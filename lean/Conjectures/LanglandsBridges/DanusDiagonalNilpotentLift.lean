import Mathlib

theorem Conjectures.LanglandsBridges.DanusDiagonalNilpotentLift : (by
  classical
  exact
    ∀ (k V W : Type) [Field k] [AddCommGroup V] [Module k V]
      [AddCommGroup W] [Module k W] (e : Module.End k V)
      (β : W →ₗ[k] V) (α : V →ₗ[k] W) (n : ℕ),
      e * e = e → (e * (β.comp α) * e - e)^n = 0 →
      ∃ s : V →ₗ[k] W, s.comp e = s ∧ (e.comp β).comp s = e ∧
        LinearMap.range s ≤ LinearMap.range α ∧
        LinearMap.range (e.comp β) = LinearMap.range e) := by
  intro k V W _ _ _ _ _ e β α n he hn
  obtain ⟨N, hN⟩ : ∃ N, N = e * (β.comp α) * e - e := ⟨_, rfl⟩
  rw [← hN] at hn
  have heN : e * N = N := by
    rw [hN, mul_sub, he, ← mul_assoc, ← mul_assoc, he]
  have hNe : N * e = N := by
    rw [hN, sub_mul, he, mul_assoc, he]
  obtain ⟨U, hU⟩ : IsUnit (1 + N) := IsNilpotent.isUnit_one_add ⟨n, hn⟩
  let M : Module.End k V := (↑(U⁻¹) : Module.End k V)
  have hM1 : (1 + N) * M = 1 := by rw [← hU]; exact U.mul_inv
  have hM2 : M * (1 + N) = 1 := by rw [← hU]; exact U.inv_mul
  have hcomm : e * (1 + N) = (1 + N) * e := by
    rw [mul_add, add_mul, heN, hNe, mul_one, one_mul]
  have hMe : M * e = e * M := by
    calc M * e = M * e * ((1 + N) * M) := by rw [hM1, mul_one]
      _ = M * (e * (1 + N)) * M := by simp only [mul_assoc]
      _ = M * (1 + N) * e * M := by rw [hcomm]; simp only [mul_assoc]
      _ = e * M := by rw [hM2, one_mul]
  have hba : e * (β.comp α) * e = (1 + N) * e := by
    rw [add_mul, one_mul, hNe, hN]
    abel
  have hbs : e * (β.comp α) * (e * M) = e := by
    rw [← mul_assoc, hba, mul_assoc, ← hMe, ← mul_assoc, hM1, one_mul]
  have h2 : (e.comp β).comp (α.comp (e * M)) = e := hbs
  refine ⟨α.comp (e * M), ?_, h2, ?_, ?_⟩
  · have h : e * M * e = e * M := by rw [mul_assoc, hMe, ← mul_assoc, he]
    change α.comp (e * M * e) = _
    rw [h]
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, LinearMap.congr_fun h2 x⟩
