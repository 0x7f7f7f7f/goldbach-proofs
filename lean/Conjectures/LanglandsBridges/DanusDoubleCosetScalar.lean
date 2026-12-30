import Mathlib

theorem Conjectures.LanglandsBridges.DanusDoubleCosetScalar : (by
  classical
  exact
    ∀ (A V : Type) [Group A] [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ A V) (K : Subgroup A) (v : V)
      (p : Module.End ℂ V) (a : A) (n : ℕ) (r : Fin n → A) (c : ℂ),
      (∀ k ∈ K, ρ k v = v ∧ p * ρ k = p ∧ ρ k * p = p) →
      (∀ x : A, (∃ k : ↥K, ∃ l : ↥K, x = k.val * a * l.val) ↔
        ∃ i, (r i)⁻¹ * x ∈ K) →
      (∀ i j, (r i)⁻¹ * r j ∈ K → i = j) →
      (∑ i, ρ (r i) v) = c • v →
      p v = v →
      n ≠ 0 ∧ p (ρ a v) = (c / (n : ℂ)) • v) := by
  intro A V _ _ _ ρ K v p a n r c hK hD _ hsum hp
  obtain ⟨i0, _⟩ := (hD a).1 ⟨1, 1, by simp⟩
  have hn : n ≠ 0 := fun h => (h ▸ i0 : Fin 0).elim0
  have hi : ∀ i, p (ρ (r i) v) = p (ρ a v) := by
    intro i
    obtain ⟨k, l, e⟩ := (hD (r i)).2 ⟨i, by simp⟩
    rw [e, map_mul, map_mul]
    change p (ρ k.val (ρ a (ρ l.val v))) = _
    rw [(hK l.val l.2).1]
    exact LinearMap.congr_fun (hK k.val k.2).2.1 _
  refine ⟨hn, ?_⟩
  have h := congrArg p hsum
  simp only [map_sum, hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, map_smul, hp] at h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [← Nat.cast_smul_eq_nsmul ℂ] at h
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul, inv_mul_cancel₀ hn', one_smul]
