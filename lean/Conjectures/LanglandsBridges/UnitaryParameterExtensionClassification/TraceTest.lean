import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Replica

noncomputable section
open scoped Classical
namespace UPEC
namespace Tangent

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem trace_on_block (A : Module.End k V) (μ : k) :
    LinearMap.trace k _ (A.restrict (A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ)) =
      μ * Module.finrank k (A.maxGenEigenspace μ) := by
  have ha := A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ
  have hn : IsNilpotent (A.restrict ha - algebraMap k _ μ) :=
    A.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
  simpa only [← Module.End.mul_eq_comp, one_mul, LinearMap.trace_one] using
    LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ (Commute.one_left _) hn

variable [CharZero k] [IsAlgClosed k]

-- Keep rational and natural scalar actions separate so that a rational linear map
-- can be applied to the entire sum.
private theorem trace_blocks (A B : Module.End k V) (f : k →ₗ[ℚ] ℚ)
    (hB : ∀ {μ : k} {v : V}, v ∈ A.maxGenEigenspace μ → B v = (f μ : k) • v)
    (hs : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite) :
    LinearMap.trace k V (A * B) =
      ∑ μ ∈ hs.toFinset, Module.finrank k (A.maxGenEigenspace μ) • (f μ • μ) := by
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top
  have hAB (μ : k) : Set.MapsTo (A * B) ↑(A.maxGenEigenspace μ) ↑(A.maxGenEigenspace μ) := by
    intro v hv
    rw [mul_apply_eq_comp, hB hv]
    exact A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ
      ((A.maxGenEigenspace μ).smul_mem _ hv)
  rw [LinearMap.trace_eq_sum_trace_restrict' hd hs hAB]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hmul : (A * B).restrict (hAB μ) =
      (f μ : k) • A.restrict (A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ) := by
    ext v
    change A (B v) = (f μ : k) • A v
    rw [hB v.property, map_smul]
  rw [hmul, map_smul, trace_on_block, smul_eq_mul, nsmul_eq_mul, Rat.smul_def]
  ac_rfl

private theorem nilpotent_test (A : Module.End k V) (B : (k →ₗ[ℚ] ℚ) → Module.End k V)
    (hB : ∀ f : k →ₗ[ℚ] ℚ, ∀ {μ : k} {v : V}, v ∈ A.maxGenEigenspace μ → B f v = (f μ : k) • v)
    (ht : ∀ f, LinearMap.trace k V (A * B f) = 0) :
    IsNilpotent A := by
  have hs : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  suffices A.maxGenEigenspace 0 = ⊤ by
    rw [A.maxGenEigenspace_eq_genEigenspace_finrank, A.genEigenspace_zero_nat,
      LinearMap.ker_eq_top] at this
    exact ⟨_, this⟩
  rw [← top_le_iff, ← A.iSup_maxGenEigenspace_eq_top]
  refine iSup_le fun μ => ?_
  by_cases hμ : A.maxGenEigenspace μ = ⊥
  · exact hμ.le.trans bot_le
  suffices μ = 0 by rw [this]
  refine (Module.forall_dual_apply_eq_zero_iff ℚ μ).mp fun f => ?_
  have hsum := ht f
  rw [trace_blocks A (B f) f (hB f) hs] at hsum
  -- Applying the same functional twice gives a sum of nonnegative rational terms.
  have hsq : ∑ ν ∈ hs.toFinset, (Module.finrank k (A.maxGenEigenspace ν) : ℚ) * (f ν) ^ 2 = 0 := by
    have h := f.congr_arg hsum
    simp only [map_sum, map_nsmul, map_smul, map_zero] at h
    simpa only [nsmul_eq_mul, smul_eq_mul, sq] using h
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun ν _ =>
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).mp hsq μ (hs.mem_toFinset.mpr hμ)
  have hdim : Module.finrank k (A.maxGenEigenspace μ) ≠ 0 :=
    mt Submodule.finrank_eq_zero.mp hμ
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hdim))

variable {H : Type} [Group H]

theorem nilpotent_of_trace_replica (X : Tangent k H) (ρ : Representation k H V)
    (ht : ∀ f : k →ₗ[ℚ] ℚ, LinearMap.trace k V (X.act ρ * (X.replica f).act ρ) = 0) :
    IsNilpotent (X.act ρ) :=
  nilpotent_test (X.act ρ) (fun f => (X.replica f).act ρ)
    (fun f _ _ h => X.replica_apply f ρ h) ht

theorem replica_zero_of_nilpotent (X : Tangent k H) (ρ : Representation k H V)
    (h : IsNilpotent (X.act ρ)) (f : k →ₗ[ℚ] ℚ) : (X.replica f).act ρ = 0 := by
  obtain ⟨n, hn⟩ := h
  ext v
  have hv : v ∈ (X.act ρ).maxGenEigenspace 0 :=
    ((X.act ρ).mem_maxGenEigenspace 0 v).mpr ⟨n, by simp [hn]⟩
  rw [X.replica_apply f ρ hv]
  simp

end Tangent
end UPEC
