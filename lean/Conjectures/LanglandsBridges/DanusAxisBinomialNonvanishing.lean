import Mathlib

theorem Conjectures.LanglandsBridges.DanusAxisBinomialNonvanishing : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [Nontrivial V] (P : ℕ → Module.End k V),
      P 0 = 1 →
      let Q := fun n : ℕ => ∑ i ∈ Finset.range (n+1), ((n.choose i : k)*(-2:k)^i) • P i
      (∀ N, ∃ n ≥ N, P n ≠ 0) ∨ (∀ N, ∃ n ≥ N, Q n ≠ 0)) := by
  classical
  intro k V _ _ _ _ _ P hp Q
  by_contra! neg
  obtain ⟨⟨N,hN⟩,⟨M,hM⟩⟩ := neg
  let T (F : ℕ → Module.End k V) (n : ℕ) :=
    ∑ i ∈ Finset.range (n+1), (n.choose i : k) • F i
  have step (F : ℕ → Module.End k V) (n : ℕ) :
      T F (n+1) = T (fun i => F (i+1)) n + T F n := by
    unfold T
    rw [Finset.sum_range_succ' _ (n+1),
      Finset.sum_range_succ' (fun i => (n.choose i : k) • F i) n]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_smul, Finset.sum_add_distrib,
      Nat.choose_zero_right, add_assoc]
    rw [Finset.sum_range_succ (fun i => (n.choose (i+1) : k) • F (i+1)) n]
    simp
  have aux (d : ℕ) (F : ℕ → Module.End k V) (hf : ∀ i ≥ d, F i = 0)
      (hz : ∀ n ≥ M, T F n = 0) : ∀ i, F i = 0 := by
    induction d generalizing F with
    | zero => exact fun i => hf i (Nat.zero_le i)
    | succ d ih =>
      have htail : ∀ i, F (i+1) = 0 := by
        apply ih (fun i => F (i+1)) (fun i hi => hf _ (by omega))
        intro n hmn
        have he := step F n
        rw [hz (n+1) (by omega), hz n hmn, add_zero] at he
        exact he.symm
      intro i
      cases i with
      | succ i => exact htail i
      | zero =>
        have he := hz M le_rfl
        unfold T at he
        rw [Finset.sum_range_succ'] at he
        simpa [htail] using he
  let F := fun i : ℕ => ((-2 : k)^i) • P i
  have hf : ∀ i ≥ N, F i = 0 := by
    intro i hi
    simp [F, hN i hi]
  have hz : ∀ n ≥ M, T F n = 0 := by
    intro n hn
    simpa only [Q, T, F, mul_smul] using hM n hn
  have he := aux N F hf hz 0
  simpa [F, hp] using he
