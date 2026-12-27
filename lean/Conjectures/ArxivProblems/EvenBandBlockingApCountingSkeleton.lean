import Mathlib

theorem Conjectures.ArxivProblems.EvenBandBlockingApCountingSkeleton : (∀ B q β : ℕ, ∀ E L : Finset ℕ, ∀ m r : ℕ → ℕ, 0 < q → E ⊆ Finset.Icc 2 B → (∀ b ∈ E, b % q = β) → (∀ ℓ ∈ L, 0 < m ℓ) → E.card ≤ (E.filter (fun b => ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)).card + ∑ ℓ ∈ L, (B / Nat.lcm q (m ℓ) + 1) ∧ ((∑ ℓ ∈ L, (B / Nat.lcm q (m ℓ) + 1)) < E.card → ∃ b ∈ E, ∀ ℓ ∈ L, b % m ℓ ≠ r ℓ)) := by
  classical
  intro B q β E L m r hq he hβ hm
  suffices hh : E.card ≤ (E.filter (fun b => ∀ l ∈ L, b % m l ≠ r l)).card +
        ∑ l ∈ L, (B / Nat.lcm q (m l) + 1) by
    refine ⟨hh, ?_⟩
    intro hs
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < (E.filter (fun b => ∀ l ∈ L, b % m l ≠ r l)).card by omega)
    exact ⟨b,Finset.mem_filter.mp hb⟩
  let f := fun l => E.filter (fun b => b % m l = r l)
  refine le_trans (Finset.card_le_card (show E ⊆ (E.filter (fun b => ∀ l ∈ L, b % m l ≠ r l)) ∪ L.biUnion f from ?_)) ?_
  · intro b hb
    by_cases h : ∀ l ∈ L, b % m l ≠ r l
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb,h⟩)
    push Not at h
    obtain ⟨l,hl,hr⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨hb,hr⟩⟩)
  · refine (Finset.card_union_le _ _).trans (add_le_add le_rfl (Finset.card_biUnion_le.trans ?_))
    refine Finset.sum_le_sum fun l hl => ?_
    rw [← Finset.card_range (B / Nat.lcm q (m l) + 1)]
    apply Finset.card_le_card_of_injOn (fun b => b / Nat.lcm q (m l))
    · intro b hb
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (he (Finset.mem_filter.mp hb).1)).2))
    · intro a ha b hb e
      change a / Nat.lcm q (m l) = b / Nat.lcm q (m l) at e
      have hmod : a % Nat.lcm q (m l) = b % Nat.lcm q (m l) :=
        Nat.mod_lcm (n := q) (m := m l)
          ((hβ a (Finset.mem_filter.mp ha).1).trans (hβ b (Finset.mem_filter.mp hb).1).symm)
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have h := Nat.mod_add_div a (Nat.lcm q (m l))
      rw [hmod, e, Nat.mod_add_div] at h
      exact h.symm
