import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Dual.Lemmas

theorem Conjectures.LanglandsBridges.DanusWeightMomentDifferentials : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      (μ : Fin 56 → Module.Dual k V) (x : V),
      Function.Injective (fun i => μ i x) →
      Submodule.span k (Set.range μ) = ⊤ →
      let D := fun r : Fin 56 => ∑ i : Fin 56,
        (((r.val + 1 : ℕ) : k) * (2 * μ i x) ^ r.val * 2) • μ i
      Submodule.span k (Set.range D) = ⊤) := by
  classical
  intro k V _ _ _ _ μ x hi hs D
  by_contra hn
  obtain ⟨φ,hφ,hb⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (p:=Submodule.span k (Set.range D)) (lt_top_iff_ne_top.mpr hn) inferInstance
  have he (r : Fin 56) : φ (D r) = 0 := by
    rw [← Submodule.mem_bot k,← hb]
    exact ⟨D r,Submodule.subset_span ⟨r,rfl⟩,rfl⟩
  have hu : Function.Injective (fun i => (2:k)*μ i x) :=
    fun i j h => hi (mul_left_cancel₀ (by norm_num : (2:k) ≠ 0) h)
  have ht : (fun i => φ (μ i)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro r
    have h := he r
    simp only [D,map_sum,map_smul,smul_eq_mul] at h
    apply mul_left_cancel₀ (show ((r.val+1:ℕ):k)*2 ≠ 0 from mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (by norm_num))
    rw [mul_zero,Finset.mul_sum,← h]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  apply hφ
  have hz : (⊤ : Submodule k (Module.Dual k V)) ≤ LinearMap.ker φ := by
    rw [← hs,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact congrFun ht i
  exact LinearMap.ker_eq_top.mp (top_unique hz)
