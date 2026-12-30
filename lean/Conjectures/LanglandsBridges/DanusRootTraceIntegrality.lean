import Mathlib

theorem Conjectures.LanglandsBridges.DanusRootTraceIntegrality : (by
  classical
  exact
    ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L]
      (n : ℕ) (x : Fin n → L),
      let p := fun r : Fin n => ∑ i : Fin n, x i ^ (r.val + 1)
      let K := IntermediateField.adjoin k (Set.range p)
      ∀ i, IsIntegral K (x i)) := by
  classical
  intro k L _ _ _ _ n x p K i
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  let s := Finset.univ.val.map x
  have hcard : s.card = n := by simp [s]
  have hsign (m : ℕ) : (-1 : L) ^ m ∈ K := pow_mem (K.neg_mem K.one_mem) m
  -- Evaluate Newton's identities on the indexed family, keeping multiplicities.
  have hs : ∀ m : ℕ, m ≤ n → s.esymm m ∈ K := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      by_cases hz : m = 0
      · rw [hz, Multiset.esymm_zero]
        exact K.one_mem
      have hne : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr hz
      have hn := congrArg (MvPolynomial.aeval x)
        (MvPolynomial.mul_esymm_eq_sum (Fin n) k m)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one,
        MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
        MvPolynomial.aeval_X] at hn
      have hmul : (m : L) * s.esymm m ∈ K := by
        unfold s
        rw [hn]
        refine K.mul_mem (hsign _) (K.sum_mem ?_)
        intro a ha
        obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
        have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        refine K.mul_mem (K.mul_mem (hsign _) (ih a.1 hlt (by omega))) ?_
        apply IntermediateField.subset_adjoin k (Set.range p)
        refine ⟨⟨a.2 - 1, by omega⟩, ?_⟩
        dsimp [p]
        rw [show a.2 - 1 + 1 = a.2 by omega]
      simpa only [mul_div_cancel_left₀ _ hne] using K.div_mem hmul (K.natCast_mem m)
  -- Vieta's formula puts every coefficient of the monic root polynomial in K.
  let f := (s.map fun t => Polynomial.X - Polynomial.C t).prod
  have hf : f ∈ Polynomial.lifts (algebraMap K L) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro j
    refine ⟨⟨f.coeff j, ?_⟩, rfl⟩
    by_cases hj : j ≤ s.card
    · unfold f
      rw [Multiset.prod_X_sub_C_coeff s hj]
      exact K.mul_mem (hsign _) (hs _ (by omega))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
      · exact K.zero_mem
      · unfold f
        rw [Polynomial.natDegree_multiset_prod_X_sub_C_eq_card]
        omega
  obtain ⟨q, hq, _, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic hf
    (Polynomial.monic_multisetProd_X_sub_C s)
  refine ⟨q, hmon, ?_⟩
  rw [← Polynomial.eval_map, hq]
  apply Polynomial.isRoot_of_mem_roots
  unfold f
  rw [Polynomial.roots_multiset_prod_X_sub_C]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
