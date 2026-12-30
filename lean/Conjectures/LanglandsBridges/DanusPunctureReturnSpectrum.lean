import Mathlib

theorem Conjectures.LanglandsBridges.DanusPunctureReturnSpectrum : (by
  classical
  exact
    ∀ (I V : Type) [Fintype I] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (F : (I → V) ≃ₗ[ℂ] (I → V)) (n : I → ℕ)
      (A : I → Module.End ℂ V) (q : ℕ),
      1 < q → (∀ i, 0 < n i) →
      (∀ i x, (F.toLinearMap ^ n i) x i = (q : ℂ) ^ n i • A i (x i)) →
      (∀ i z, Module.End.HasEigenvalue (A i) z → ‖z‖ = 1) →
      (∀ z, Module.End.HasEigenvalue F.toLinearMap z → ‖z‖ = q) ∧
      LinearMap.det ((1 : Module.End ℂ (I → V)) - F.toLinearMap) ≠ 0 ∧
      LinearMap.det ((1 : Module.End ℂ (I → V)) - F.symm.toLinearMap) ≠ 0) := by
  classical
  intro I V _ _ _ _ F n A q hq hn hf ha
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have h (z : ℂ) (hz : Module.End.HasEigenvalue F.toLinearMap z) : ‖z‖ = q := by
    obtain ⟨x,hx⟩ := hz.exists_hasEigenvector
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hh
      exact hx.2 (funext hh)
    have he := hf i x
    rw [hx.pow_apply,Pi.smul_apply] at he
    have ht : Module.End.HasEigenvalue (A i) (z ^ n i / (q : ℂ) ^ n i) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x i)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_,hi⟩
      rw [div_eq_inv_mul,mul_smul,he,inv_smul_smul₀ (pow_ne_zero _ hq0)]
    have hh := ha i _ ht
    rw [norm_div,norm_pow,norm_pow,Complex.norm_natCast,div_eq_iff (by positivity),one_mul] at hh
    exact (pow_left_inj₀ (norm_nonneg _) (Nat.cast_nonneg _) (hn i).ne').mp hh
  refine ⟨h,?_⟩
  have nofix (x : I → V) (hx : x ≠ 0) (hfx : F x = x) : False := by
    have he : Module.End.HasEigenvalue F.toLinearMap (1 : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := x)
        ⟨Module.End.mem_eigenspace_iff.mpr ?_,hx⟩
      rw [one_smul]
      exact hfx
    have heq := h 1 he
    rw [norm_one] at heq
    exact (show (1 : ℝ) < (q : ℝ) by exact_mod_cast hq).ne heq
  constructor
  · intro hz
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hz).ne'
    rw [LinearMap.mem_ker] at hx
    change x - F x = 0 at hx
    exact nofix x hne (sub_eq_zero.mp hx).symm
  · intro hz
    obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.bot_lt_ker_of_det_eq_zero hz).ne'
    rw [LinearMap.mem_ker] at hx
    change x - F.symm x = 0 at hx
    exact nofix x hne ((congrArg F (sub_eq_zero.mp hx)).trans (F.apply_symm_apply x))
