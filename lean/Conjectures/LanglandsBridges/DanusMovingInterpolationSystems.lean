import Mathlib

theorem Conjectures.LanglandsBridges.DanusMovingInterpolationSystems : (by
  classical
  exact
    ∀ (k X I : Type) [Field k] [Fintype I] (U : I → Submodule k (X → k))
      (n : ℕ), (∀ i, FiniteDimensional k (U i)) →
      (∀ i, Module.finrank k (U i) ≤ n) →
      (∀ s : Finset X, ∀ f : I → X → k, (∀ i, f i ∈ U i) →
         ∃ x ∉ s, ∀ i, f i ≠ 0 → f i x ≠ 0) →
      ∃ s : Finset X, s.card ≤ n ∧ ∀ i, ∀ f ∈ U i, (∀ x ∈ s, f x = 0) → f = 0) := by
  classical
  intro k X I _ _ U n
  induction n generalizing U with
  | zero =>
    intro hfin hdim _
    refine ⟨∅, by simp, ?_⟩
    intro i f hf _
    have := hfin i
    by_contra hn
    have hlt : (⊥ : Submodule k (X → k)) < U i :=
      lt_of_le_not_ge bot_le (fun h => hn (h hf))
    exact (Nat.not_lt_zero _) ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hdim i))
  | succ n ih =>
    intro hfin hdim hmove
    have pick (i : I) : ∃ f ∈ U i, U i ≠ ⊥ → f ≠ 0 := by
      by_cases h : U i = ⊥
      · exact ⟨0, (U i).zero_mem, fun hn => (hn h).elim⟩
      obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
      exact ⟨f, hf, fun _ => hn⟩
    choose f hf hn using pick
    obtain ⟨x, _, hx⟩ := hmove ∅ f hf
    let V (i : I) : Submodule k (X → k) :=
      U i ⊓ LinearMap.ker (LinearMap.proj x : (X → k) →ₗ[k] k)
    have hle (i : I) : V i ≤ U i := inf_le_left
    have hV (i : I) : FiniteDimensional k (V i) := by
      have := hfin i
      exact Submodule.finiteDimensional_of_le (hle i)
    have hd (i : I) : Module.finrank k (V i) ≤ n := by
      by_cases h : U i = ⊥
      · have he : V i = ⊥ := bot_unique ((hle i).trans h.le)
        rw [he]
        simp
      have := hfin i
      have hlt : V i < U i :=
        lt_of_le_not_ge (hle i) (fun h' => hx i (hn i h) (h' (hf i)).2)
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_le (hdim i))
    obtain ⟨s, hs, htest⟩ := ih V hV hd
      (fun t g hg => hmove t g (fun i => hle i (hg i)))
    refine ⟨insert x s, ?_, ?_⟩
    · by_cases h : x ∈ s
      · rw [Finset.insert_eq_of_mem h]
        exact hs.trans (Nat.le_succ _)
      rw [Finset.card_insert_of_notMem h]
      exact Nat.succ_le_succ hs
    intro i g hg hzero
    exact htest i g ⟨hg, hzero x (Finset.mem_insert_self _ _)⟩
      (fun y hy => hzero y (Finset.mem_insert_of_mem hy))
