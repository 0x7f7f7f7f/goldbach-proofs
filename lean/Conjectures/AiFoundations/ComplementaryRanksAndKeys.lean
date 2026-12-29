import Mathlib

theorem Conjectures.AiFoundations.ComplementaryRanksAndKeys : (by
  classical
  exact ∀ (I V K : Type) [Fintype I] [Fintype V] [LinearOrder K]
    (S : I → Finset V) (bridge : I → Prop) (next : I → V → V)
    (rank m : I → V → ℕ) (key : I → V → ℕ → K),
    (∑ i, (S i).card) + 1 = Fintype.card V + Fintype.card I →
    (∀ i, bridge i → (S i).card = 2) →
    (∀ i, ¬ bridge i → (S i).Nonempty ∧ ∀ v ∈ S i, next i v ∈ S i) →
    (∀ i v, Monotone (key i v)) →
    let accept := fun (x y : I → V → ℕ) v =>
      ∃ i, v ∈ S i ∧ if bridge i then x i v < rank i v else
        key i (next i v) (y i v) < key i v (m i v - x i v)
    (∀ x y x' y', x' ≤ x → y' ≤ y → ∀ v, accept x y v → accept x' y' v) ∧
      ∀ x y, (∀ i, bridge i → (∑ v ∈ S i, rank i v) = (∑ v ∈ S i, x i v) + 1) →
      (∀ i, ¬ bridge i → ∀ v ∈ S i, x i (next i v) + y i v = m i (next i v)) →
      ¬ ∀ v, accept x y v) := by
  classical
  intro I V K _ _ _ S bridge next rank m key hc hs hn hm accept
  constructor
  · rintro x y x' y' hx hy v ⟨i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    split_ifs at h ⊢
    · exact lt_of_le_of_lt (hx i v) h
    · exact lt_of_le_of_lt (hm _ _ (hy i v))
        (lt_of_lt_of_le h (hm _ _ (Nat.sub_le_sub_left (hx i v) _)))
  · intro x y hb he hall
    let T := fun i => (S i).filter (fun v => if bridge i then x i v < rank i v else
      key i (next i v) (y i v) < key i v (m i v - x i v))
    have less (i : I) : (T i).card + 1 ≤ (S i).card := by
      apply Finset.card_lt_card
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hsub
      by_cases h : bridge i
      · have hle : (∑ v ∈ S i, (x i v + 1)) ≤ ∑ v ∈ S i, rank i v := by
          apply Finset.sum_le_sum
          intro v hv
          have hv' := (Finset.mem_filter.mp (hsub hv)).2
          rw [ite_eq_left h] at hv'
          exact hv'
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one,
          hs i h, hb i h] at hle
        omega
      · obtain ⟨hne, hnext⟩ := hn i h
        obtain ⟨v, hv, hmin⟩ := (S i).exists_min_image
          (fun w => key i w (m i w - x i w)) hne
        have hv' := (Finset.mem_filter.mp (hsub hv)).2
        rw [ite_eq_right h] at hv'
        specialize hmin (next i v) (hnext v hv)
        rw [← he i h v hv, Nat.add_sub_cancel_left] at hmin
        exact (not_lt.mpr hmin) hv'
    have cover : (Finset.univ : Finset V) ⊆ Finset.univ.biUnion T := by
      intro v _
      obtain ⟨i, hi, h⟩ := hall v
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hi, h⟩⟩
    have hle := (Finset.card_le_card cover).trans Finset.card_biUnion_le
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => less i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, Finset.card_univ] at hsum
    rw [Finset.card_univ] at hle
    omega

