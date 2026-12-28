import Mathlib
import Conjectures.GeneralizedRamanujan.FullBundleProjection.ExcursionWords

theorem Conjectures.GeneralizedRamanujan.JointProjectionTrace : (by
  classical
  exact ∀ (U : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (I : Type) (T : I → Module.End ℂ U) (χ : I → ℂ) (P : Module.End ℂ U),
    ResearchSupport.Defs.Ramanujan.C3.JointProjection T χ P → P ≠ 0 →
    ∀ i : I, Commute P (T i) → ∀ a : ℂ,
    ((∀ B : Module.End ℂ U, Commute B (T i) →
      LinearMap.trace ℂ U (T i * P * B) = a * LinearMap.trace ℂ U (P * B)) ↔
    χ i = a)) := by
  classical
  intro U _ _ _ I T χ P hp hne i hi a
  have hid : IsIdempotentElem P := by
    change P * P = P
    exact LinearMap.ext fun x => hp.2.1 (P x) (hp.1 x)
  have htr : LinearMap.trace ℂ U P ≠ 0 := fun h => hne ((LinearMap.IsIdempotentElem.trace_eq_zero_iff (e := P) hid).mp h)
  let D := T i - χ i • (1 : Module.End ℂ U)
  let n := Module.finrank ℂ U
  have hz (x : U) : (D ^ n) (P x) = 0 := by
    have h : P x ∈ (T i).maxGenEigenspace (χ i) :=
      (Module.End.mem_maxGenEigenspace _ _ _).mpr (hp.1 x i)
    rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
      LinearMap.mem_ker] at h
    exact h
  have hmain (B : Module.End ℂ U) (hb : Commute B (T i)) :
      LinearMap.trace ℂ U (T i * P * B) = χ i * LinearMap.trace ℂ U (P * B) := by
    have hc : Commute D (P * B) :=
      (hi.symm.mul_right hb.symm).sub_left ((Commute.one_left (P * B)).smul_left (χ i))
    have hn : IsNilpotent (D * (P * B)) := by
      refine ⟨n + 1, ?_⟩
      rw [hc.mul_pow, pow_succ' (P * B), pow_succ' D]
      apply LinearMap.ext
      intro x
      simp only [Module.End.mul_apply, hz, map_zero, LinearMap.zero_apply]
    have ht := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
    dsimp only [D] at ht
    rw [sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, ← mul_assoc] at ht
    exact sub_eq_zero.mp ht
  constructor
  · intro h
    have he := (hmain 1 (Commute.one_left _)).symm.trans (h 1 (Commute.one_left _))
    simp only [mul_one] at he
    exact mul_right_cancel₀ htr he
  · rintro rfl
    exact hmain
