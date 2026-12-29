import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWLinear
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormRad

/-! Positivity of the rational image of a bracket weight.

The generalized-eigenspace trace calculation below adapts the block computation
from blhqqqqq's `Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.TraceTest`
(commit 1d7179715d266045a9d21316ebc51b61e7402995). We use the public
`UPEC.Tangent.nilpotent_of_trace_replica` after perturbing a rational functional. -/

noncomputable section
namespace PW
open Module Module.End

variable {k V H : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group H]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private theorem replica_trace_nonneg (Z : UPEC.Tangent k H)
    (π : Representation k H V) (g : k →ₗ[ℚ] ℚ) :
    0 ≤ g (LinearMap.trace k V (Z.act π * (Z.replica g).act π)) := by
  classical
  let A := Z.act π
  let B := (Z.replica g).act π
  have hs : {μ | A.maxGenEigenspace μ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep A.independent_maxGenEigenspace
  have hd := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    A.independent_maxGenEigenspace A.iSup_maxGenEigenspace_eq_top
  have hB {μ : k} {v : V} (h : v ∈ A.maxGenEigenspace μ) : B v = (g μ : k) • v :=
    Z.replica_apply g π h
  have hAB (μ : k) : Set.MapsTo (A * B) ↑(A.maxGenEigenspace μ) ↑(A.maxGenEigenspace μ) := by
    intro v hv
    rw [mul_apply_eq_comp, hB hv]
    exact A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ
      ((A.maxGenEigenspace μ).smul_mem _ hv)
  change 0 ≤ g (LinearMap.trace k V (A * B))
  rw [LinearMap.trace_eq_sum_trace_restrict' hd hs hAB, map_sum]
  refine Finset.sum_nonneg fun μ _ => ?_
  have ha := A.mapsTo_maxGenEigenspace_of_comm (Commute.refl A) μ
  have hmul : (A * B).restrict (hAB μ) = (g μ : k) • A.restrict ha := by
    ext v
    change A (B v) = (g μ : k) • A v
    rw [hB v.property, map_smul]
  let r := finrank k (A.maxGenEigenspace μ)
  have htr : LinearMap.trace k _ (A.restrict ha) = μ * r := by
    have hn : IsNilpotent (A.restrict ha - algebraMap k _ μ) :=
      A.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap μ
    simpa only [← Module.End.mul_eq_comp, one_mul, LinearMap.trace_one] using
      LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent μ (Commute.one_left _) hn
  have hr : (g μ : k) * (μ * r) = r • (g μ • μ) := by
    rw [nsmul_eq_mul, Rat.smul_def]
    ac_rfl
  rw [hmul, map_smul, htr, smul_eq_mul, hr, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_self_nonneg _)

theorem bracket_positive (π : Representation k H V) (x y T X : End k V) (b : k)
    (ht : T ∈ UPEC.tangSpace π) (hxy : x*y-y*x = T) (htr : LinearMap.trace k V (x*y) = 1)
    (hb : T*x-x*T = b • x) (hc : Commute X T) (hne : LinearMap.trace k V (T*X) ≠ 0)
    (f : k →ₗ[ℚ] ℚ) (hf : f 1 = 1) : 0 < f b := by
  obtain ⟨Z,rfl⟩ := ht
  have hx : x ∈ (Z.act (π.linHom π)).maxGenEigenspace b := by
    rw [← tang_ad]
    exact eigenspace_le_maxGenEigenspace (eig_adOp.mpr hb)
  have he (g : k →ₗ[ℚ] ℚ) :
      LinearMap.trace k V (Z.act π * (Z.replica g).act π) = (g b : k) := by
    have hr := Z.replica_apply g (π.linHom π) hx
    rw [← tang_ad, adOp_apply] at hr
    rw [LinearMap.trace_mul_comm, ← hxy, ← trace_bracket, hr, smul_mul_assoc,
      map_smul, htr, smul_eq_mul, mul_one]
  have hp (g : k →ₗ[ℚ] ℚ) : 0 ≤ g b * g 1 := by
    have h := replica_trace_nonneg Z π g
    rw [he g] at h
    have hr : (g b : k) = g b • (1:k) := by rw [Rat.smul_def, mul_one]
    rwa [hr, map_smul, smul_eq_mul] at h
  have hge : 0 ≤ f b := by simpa only [hf,mul_one] using hp f
  refine lt_of_le_of_ne hge ?_
  intro h0
  have hall (g : k →ₗ[ℚ] ℚ) : g b = 0 := by
    -- This perturbation has values g b and -g b on b and 1, respectively.
    have h := hp (g - (g 1 + g b) • f)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← h0, hf,
      mul_zero, sub_zero, mul_one, sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg] at h
    by_contra hne
    exact (not_le.mpr (neg_neg_of_pos (mul_self_pos.mpr hne))) h
  have hn := Z.nilpotent_of_trace_replica π fun g => by rw [he g, hall g, Rat.cast_zero]
  exact hne (LinearMap.isNilpotent_trace_of_isNilpotent
    (hc.symm.isNilpotent_mul_right hn)).eq_zero

end PW
