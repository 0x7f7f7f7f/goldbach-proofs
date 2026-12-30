import Mathlib

private theorem perturb_det (k K : Type) [Field k] [Infinite k] [Field K] [Algebra k K]
    (d : ℕ) (A D : Matrix (Fin d) (Fin d) K) (hD : D.det ≠ 0) :
    ∃ c : k, (A + algebraMap k K c • D).det ≠ 0 := by
  classical
  let B := -(A * D⁻¹)
  have h : ∃ c : k, B.charpoly.eval (algebraMap k K c) ≠ 0 := by
    by_contra! hall
    apply B.charpoly_monic.ne_zero
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (algebraMap k K).injective).mono
    rintro _ ⟨c, rfl⟩
    exact hall c
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have heq : (Matrix.scalar (Fin d) (algebraMap k K c) - B) * D =
      A + algebraMap k K c • D := by
    dsimp only [B]
    rw [sub_neg_eq_add, add_mul, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul,
      D.nonsing_inv_mul_cancel_right A (isUnit_iff_ne_zero.mpr hD), add_comm]
  rw [← heq, Matrix.det_mul, ← Matrix.eval_charpoly]
  exact mul_ne_zero hc hD

private theorem perturb_span (R : Type) [CommRing R] [IsLocalRing R] (d N : ℕ)
    (r v : Fin d → R) (c : R) :
    let I := Ideal.span (Set.range r)
    I ≤ IsLocalRing.maximalIdeal R → (∀ i, v i ^ N ∈ I ^ 2) →
      Ideal.span (Set.range fun i => r i + c * v i ^ N) = I := by
  intro I hI hv
  let J := Ideal.span (Set.range fun i => r i + c * v i ^ N)
  have hc (i : Fin d) : c * v i ^ N ∈ I ^ 2 := (I ^ 2).mul_mem_left c (hv i)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact I.add_mem (Ideal.subset_span ⟨i, rfl⟩) (Ideal.pow_le_self (by decide : 2 ≠ 0) (hc i))
  · have hfg : I.FG := Submodule.fg_span (Set.finite_range r)
    have hj := hI.trans (IsLocalRing.ringJacobson_eq_maximalIdeal R).ge
    apply Submodule.le_of_le_smul_of_le_jacobson hfg hj
    change I ≤ J ⊔ I • I
    rw [Ideal.smul_eq_mul, ← pow_two]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hi : r i + c * v i ^ N ∈ J := Ideal.subset_span ⟨i, rfl⟩
    change r i ∈ J ⊔ I ^ 2
    simpa only [add_sub_cancel_right] using
      (J ⊔ I ^ 2).sub_mem (Ideal.mem_sup_left hi) (Ideal.mem_sup_right (hc i))

theorem Conjectures.LanglandsBridges.DanusIsolatedJacobianPerturbation : (by
  classical
  exact
    ∀ (k K R : Type) [Field k] [Infinite k] [Field K] [Algebra k K]
      [CommRing R] [IsLocalRing R] [Algebra k R] (d N : ℕ)
      (r v : Fin d → R) (x : Fin d → K) (A : Matrix (Fin d) (Fin d) K),
      let I := Ideal.span (Set.range r)
      I ≤ IsLocalRing.maximalIdeal R →
      (∀ i, v i ^ N ∈ I ^ 2) →
      (N : K) ≠ 0 → (∀ i, x i ≠ 0) →
      ∃ c : k,
        Ideal.span (Set.range fun i => r i + algebraMap k R c * v i ^ N) = I ∧
        (A + algebraMap k K c • Matrix.diagonal (fun i => (N : K) * x i ^ (N-1))).det ≠ 0) := by
  classical
  intro k K R _ _ _ _ _ _ _ d N r v x A I hI hv hN hx
  let D := Matrix.diagonal (fun i => (N : K) * x i ^ (N-1))
  have hD : D.det ≠ 0 := by
    dsimp only [D]
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hN (pow_ne_zero _ (hx i))
  obtain ⟨c, hc⟩ := perturb_det k K d A D hD
  exact ⟨c, perturb_span R d N r v (algebraMap k R c) hI hv, hc⟩
