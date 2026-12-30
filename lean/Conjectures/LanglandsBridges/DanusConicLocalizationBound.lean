import Mathlib

theorem Conjectures.LanglandsBridges.DanusConicLocalizationBound : (by
  classical
  exact
    ∀ (k : Type) [Field k] (I : Type) [Fintype I]
      (A B C : I → Type)
      [∀ i, AddCommGroup (A i)] [∀ i, Module k (A i)] [∀ i, FiniteDimensional k (A i)]
      [∀ i, AddCommGroup (B i)] [∀ i, Module k (B i)] [∀ i, FiniteDimensional k (B i)]
      [∀ i, AddCommGroup (C i)] [∀ i, Module k (C i)] [∀ i, FiniteDimensional k (C i)]
      (f : ∀ i, A i →ₗ[k] B i) (g : ∀ i, B i →ₗ[k] C i)
      (m : ℕ) (t : ℕ → ℕ),
      (∀ i, Function.Exact (f i) (g i)) →
      (∀ j < m, 133 * t j ≤ t (j+1)) →
      t (m+1) = 133 * t m →
      (∑ i, Module.finrank k (A i)) ≤ 133^2 * t m →
      (∑ i, Module.finrank k (C i)) ≤ t (m+1) + t m →
      (133^2 + 138) * t m ≤ ∑ i, Module.finrank k (B i) →
      (∀ j ≤ m+1, t j = 0) ∧ ∀ i, Subsingleton (B i)) := by
  classical
  intro k _ I _ A B C _ _ _ _ _ _ _ _ _ f g m t he h h1 ha hc hb
  have hh : (∑ i, Module.finrank k (B i)) ≤ (∑ i, Module.finrank k (C i)) + ∑ i, Module.finrank k (A i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hk : LinearMap.ker (g i) = LinearMap.range (f i) := by
      ext x
      exact he i x
    rw [← (g i).finrank_range_add_finrank_ker, hk]
    exact Nat.add_le_add (Submodule.finrank_le _) (f i).finrank_range_le
  norm_num at ha hb
  have hm : t m = 0 := by omega
  have h0 (i : ℕ) (hi : i ≤ m) : t i = 0 := by
    have H (d : ℕ) (j : ℕ) (hj : j+d=m) : t j = 0 := by
      induction d generalizing j with
      | zero => simpa using (show t j = 0 by rw [show j=m by omega,hm])
      | succ d ih =>
        have := ih (j+1) (by omega)
        have := h j (by omega)
        omega
    exact H (m-i) i (by omega)
  constructor
  · intro j hj
    by_cases hjm : j ≤ m
    · exact h0 j hjm
    · rw [show j = m+1 by omega,h1,hm,mul_zero]
  · intro i
    apply (Module.finrank_zero_iff (R := k)).mp
    have hi := Finset.single_le_sum (f := fun j => Module.finrank k (B j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
