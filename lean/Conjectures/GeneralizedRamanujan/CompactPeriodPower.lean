import Mathlib

/- EDGE II A1.3, IV C3. Compact representatives in the discrete join. -/
theorem Conjectures.GeneralizedRamanujan.CompactPeriodPower :
  (by
  classical
  exact ∀ (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T1Space A] (Γ Ξ : Subgroup A) [DiscreteTopology ↥(Γ ⊔ Ξ : Subgroup A)], Ξ ⊓ Γ = ⊥ → ∀ (C : Set A), IsCompact C → ∀ x : Ξ, (∀ n : ℕ, ∃ a ∈ Γ, ∃ c ∈ C, x.val ^ n = a * c) → ∃ d : ℕ, 0 < d ∧ x ^ d = 1) := by
  classical
  intro A _ _ _ _ Γ Ξ _ hsep C hc x h
  choose a ha c hc' he using h
  let D := Γ ⊔ Ξ
  have hd (n : ℕ) : c n ∈ D := by
    rw [← inv_mul_cancel_left (a n) (c n),← he n]
    exact D.mul_mem (D.inv_mem ((show Γ ≤ D from le_sup_left) (ha n))) (D.pow_mem ((show Ξ ≤ D from le_sup_right) x.property) _)
  have hi : Topology.IsClosedEmbedding (Subtype.val : D → A) :=
    (Subgroup.isClosed_of_discreteTopology (U := D)).isClosedEmbedding_subtypeVal
  let S := (Subtype.val : D → A) ⁻¹' C
  have : Finite S := (hi.isCompact_preimage hc).finite_of_discrete
  let f : ℕ → S := fun n => ⟨⟨c n,hd n⟩,hc' n⟩
  have aux (m n : ℕ) (lt : m < n) (eq : f m = f n) : ∃ d : ℕ, 0 < d ∧ x ^ d = 1 := by
    have ec : c m = c n := congrArg (fun z : S => z.val.val) eq
    have e : x.val ^ (n-m) = a n * (a m)⁻¹ := by
      rw [pow_sub _ (le_of_lt lt),he,he,ec,mul_inv_rev]
      simp [mul_assoc]
    refine ⟨n-m,Nat.sub_pos_of_lt lt,Subtype.ext ?_⟩
    change x.val ^ (n-m) = 1
    apply Subgroup.mem_bot.mp
    rw [← hsep]
    exact ⟨Ξ.pow_mem x.property _,e.symm ▸ Γ.mul_mem (ha n) (Γ.inv_mem (ha m))⟩
  obtain ⟨m,n,hne,heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact aux m n hl heq
  exact aux n m hl heq.symm
