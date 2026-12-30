import Mathlib

theorem Conjectures.LanglandsBridges.DanusSparseStrataAmplification : (by
  classical
  exact
    ∀ (N C b : ℕ) (cost : ∀ s : ℕ, Finset (Fin (4*s)) → ℕ),
      (∀ s D, N ≤ D.card → cost s D = 0) →
      (∀ s D, cost s D ≤ C * (2+4*s)^N) →
      (∀ s : ℕ, 2^s * b ≤ ∑ D : Finset (Fin (4*s)), cost s D) →
      b = 0) := by
  classical
  intro N C b cost cut bound lower
  by_contra ne
  let K := N * C * 6^(N+N)
  have lim := (tendsto_pow_const_div_const_pow_of_one_lt (N+N)
    (show (1:ℝ) < 2 by norm_num)).const_mul (K : ℝ)
  rw [mul_zero] at lim
  obtain ⟨s,hs,sm⟩ := ((Filter.eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  change (K : ℝ) * ((s : ℝ)^(N+N) / 2^s) < 1 at sm
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul] at sm
  have tiny : K * s^(N+N) < 2^s := by exact_mod_cast sm
  let T := (Finset.range N).biUnion
    (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin (4*s))))
  have sz : T.card ≤ N * (6*s)^N := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _j ∈ Finset.range N, (6*s)^N := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (show 4*s ≤ 6*s by omega) j).trans
          (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le))
      _ = _ := by simp
  have eq : (∑ D ∈ T, cost s D) = ∑ D, cost s D := by
    apply Finset.sum_subset (Finset.subset_univ T)
    intro D _ out
    apply cut
    by_contra! small
    exact out (Finset.mem_biUnion.mpr ⟨D.card,Finset.mem_range.mpr small,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩)
  apply tiny.not_ge
  calc
    2^s ≤ 2^s * b := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ ∑ D ∈ T, cost s D := by rw [eq]; exact lower s
    _ ≤ T.card * (C * (2+4*s)^N) := by
      simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul T (cost s) _ (fun D _ => bound s D)
    _ ≤ (N * (6*s)^N) * (C * (6*s)^N) :=
      Nat.mul_le_mul sz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = K * s^(N+N) := by simp only [K,mul_pow,pow_add];ring
