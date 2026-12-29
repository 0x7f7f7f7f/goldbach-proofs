import Mathlib

theorem Conjectures.Liuxiv.IwPivotRigidity : (∀ (R : Type) [CommRing R] [IsDomain R] (π : R), π ≠ 0 → ¬ IsUnit π →
  ∀ (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (a b : Fin n → ℕ)
    (A B : Matrix (Fin n) (Fin n) R),
  (∀ i, IsUnit (A i i) ∧ IsUnit (B i i)) →
  (∀ i j, j < i → π ∣ A i j ∧ π ∣ B i j) →
  (∀ i j, A i (σ.symm j) * π ^ a (σ.symm j) = π ^ b i * B (τ i) j) →
  σ = τ ∧ a = b) := by
  intro R _ _ π hπ hn n σ τ a b A B hU hL he
  have bd (x y : R) (c d : ℕ) (h : IsUnit x) (e : x * π ^ c = π ^ d * y) : d ≤ c := by
    by_contra! hcd
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show c+1 ≤ d from hcd)
    rw [hk, pow_add, pow_succ, mul_assoc, mul_assoc, mul_comm x] at e
    have e' := mul_left_cancel₀ (pow_ne_zero c hπ) e
    exact hn (isUnit_of_dvd_unit ⟨_,e'⟩ h)
  have diag (i) : A i i * π ^ a i = π ^ b i * B (τ i) (σ i) := by
    simpa only [Equiv.symm_apply_apply] using he i (σ i)
  have hba (i) : b i ≤ a i := bd _ _ _ _ (hU i).1 (diag i)
  have hab (i) : a ((τ.trans σ.symm) i) ≤ b i := by
    apply bd (B (τ i) (τ i)) (A i (σ.symm (τ i))) _ _ (hU (τ i)).2
    rw [mul_comm, ← he, Equiv.trans_apply, mul_comm]
  have eq : a = b := by
    have hs : (∑ i, b i) = ∑ i, a i := by
      refine le_antisymm (Finset.sum_le_sum fun i _ => hba i) ?_
      rw [← Equiv.sum_comp (τ.trans σ.symm) a]
      exact Finset.sum_le_sum fun i _ => hab i
    exact (funext fun i => (Finset.sum_eq_sum_iff_of_le (fun i _ => hba i)).mp hs i (Finset.mem_univ _)).symm
  refine ⟨?_,eq⟩
  subst b
  have hle : ∀ i, (τ i).val ≤ (σ i).val := by
    intro i
    by_contra! hh
    have e := diag i
    rw [mul_comm] at e
    have h := mul_left_cancel₀ (pow_ne_zero _ hπ) e
    have dvd := (hL (τ i) (σ i) hh).2
    rw [← h] at dvd
    exact hn (isUnit_of_dvd_unit dvd (hU i).1)
  have hs := (Equiv.sum_comp τ Fin.val).trans (Equiv.sum_comp σ Fin.val).symm
  exact Equiv.ext fun i => Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hs i (Finset.mem_univ _)).symm
