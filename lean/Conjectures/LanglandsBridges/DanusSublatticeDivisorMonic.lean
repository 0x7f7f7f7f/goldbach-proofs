import Mathlib

set_option maxHeartbeats 400000 in
theorem Conjectures.LanglandsBridges.DanusSublatticeDivisorMonic : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Nontrivial R] [Fintype I] [DecidableEq I]
      (P : Matrix I I (Polynomial R)) (d : I → ℕ),
      (∀ i, (P i i).Monic ∧ (P i i).natDegree = d i) →
      (∀ i j, i ≠ j → (P i j).degree < d i) →
      P.det.Monic ∧ P.det.natDegree = ∑ i, d i) := by
  classical
  intro R I _ _ _ _ P d h ho
  let T (s : Equiv.Perm I) := Equiv.Perm.sign s • ∏ i, P i (s i)
  have det : P.det = (∏ i, P i i) + ∑ s ∈ Finset.univ.erase (1 : Equiv.Perm I), T s := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    change (∑ s, T s) = _
    rw [← Finset.add_sum_erase _ T (Finset.mem_univ 1)]
    simp [T]
  have hm : (∏ i, P i i).Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => (h i).1)
  have hn : (∏ i, P i i).natDegree = ∑ i, d i := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (h i).1)]
    exact Finset.sum_congr rfl (fun i _ => (h i).2)
  have hs : (∑ s ∈ Finset.univ.erase (1 : Equiv.Perm I), T s).degree <
      (∏ i, P i i).degree := by
    rw [Polynomial.degree_eq_natDegree hm.ne_zero, hn]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_
    intro s hs
    have sn := (Finset.mem_erase.mp hs).1
    have moved : ∃ i, i ≠ s i := by
      by_contra! he
      exact sn (Equiv.ext fun i => (he i).symm)
    unfold T
    rw [Units.smul_def]
    refine (Polynomial.degree_smul_le _ _).trans_lt ?_
    by_cases hz : (∏ i, P i (s i)) = 0
    · rw [hz, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    have nz (i : I) : P i (s i) ≠ 0 :=
      fun e => hz (Finset.prod_eq_zero (Finset.mem_univ i) e)
    have lt (i : I) (hi : i ≠ s i) : (P i (s i)).natDegree < d i := by
      have p := ho i (s i) hi
      rw [Polynomial.degree_eq_natDegree (nz i)] at p
      exact WithBot.coe_lt_coe.mp p
    rw [Polynomial.degree_eq_natDegree hz]
    refine WithBot.coe_lt_coe.mpr ?_
    refine (Polynomial.natDegree_prod_le Finset.univ (fun i => P i (s i))).trans_lt (Finset.sum_lt_sum ?_ ?_)
    · intro i _
      by_cases he : i = s i
      · simpa only [← he] using (h i).2.le
      exact (lt i he).le
    · obtain ⟨i, hi⟩ := moved
      exact ⟨i, Finset.mem_univ i, lt i hi⟩
  rw [det]
  exact ⟨hm.add_of_left hs, (Polynomial.natDegree_add_eq_left_of_degree_lt hs).trans hn⟩

