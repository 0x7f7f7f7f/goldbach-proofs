import Mathlib

theorem Conjectures.GeneralizedRamanujan.StringCurveSpan : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (m : ℕ) (v : ℕ → V), Submodule.span ℂ (Set.range fun t : ℂ => ∑ i ∈ Finset.range (m+1), t^i • v i) = Submodule.span ℂ (Set.image v (Set.Iic m))) := by
  -- String calculations for volume II V5, line 106.
  -- https://github.com/LUOLINGc325/EDGE-Public/blob/9eae387a1d9a97f76bf88f0f92381f17e39277b2/papers/function-field-ramanujan-and-reciprocity/04-temperedness/paper.md#L336
  intro V _ _ m v
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),rfl⟩)
  · let W := Submodule.span ℂ (Set.range fun t : ℂ => ∑ i ∈ Finset.range (m+1), t^i • v i)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    change i ≤ m at hi
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W (v i)).mp
    intro φ hφ
    have p : (∑ j ∈ Finset.range (m+1), Polynomial.C (φ (v j)) * Polynomial.X^j) = 0 := by
      apply Polynomial.funext
      intro t
      have h : φ (∑ i ∈ Finset.range (m+1), t^i • v i) = 0 := (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span (Set.mem_range_self t))
      simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero, map_sum, map_smul, smul_eq_mul, mul_comm] using h
    have hi' : i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
    have c := congrArg (fun f : Polynomial ℂ => f.coeff i) p
    simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hi'] using c
