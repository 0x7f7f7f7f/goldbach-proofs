import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.TorusRelations
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def reflectRoot : SL := upper 1 * lower (-1) * upper 1

theorem flipConjugate (t : ℂ) : lower t = reflectRoot * upper (-t) * reflectRoot⁻¹ := by
  have eq := flipRoot 0
  simp only [neg_zero,upperZero,lowerZero,mul_one] at eq
  have inv : upper (-1) * lower 1 * upper (-1) = reflectRoot⁻¹ :=
    inv_eq_of_mul_eq_one_right eq.symm |>.symm
  rw [flipRoot,inv]
  rfl

theorem flippedExponential (ρ : SL →* (Module.End ℂ V)ˣ) (e : Module.End ℂ V)
    (n : ℕ) (hn : e^n = 0)
    (he : ∀ t, (ρ (upper t)).val = truncated n e t) :
    let f := conjMap (ρ reflectRoot) (-e)
    f^n = 0 ∧ ∀ t, (ρ (lower t)).val = truncated n f t := by
  let u := ρ reflectRoot
  let f := conjMap u (-e)
  have hc : SemiconjBy u.val (-e) f := by
    change u.val * (-e) = u.val * (-e) * (u⁻¹).val * u.val
    rw [mul_assoc _ (u⁻¹).val,Units.inv_mul,mul_one]
  have neg : (-e)^n = 0 := by rw [neg_pow,hn,mul_zero]
  have hf : f^n = 0 := by
    apply u.mul_left_inj.mp
    rw [← (hc.pow_right n).eq,neg,mul_zero,zero_mul]
  refine ⟨hf,fun t => ?_⟩
  have eq : truncated n e (-t) = truncated n (-e) t := by
    unfold truncated
    apply Finset.sum_congr rfl
    intro i _
    rw [neg_pow,neg_pow e,show (-1 : Module.End ℂ V)^i = algebraMap ℂ _ ((-1 : ℂ)^i) by simp,
      ← Algebra.smul_def,smul_smul]
    congr 1
    ring
  rw [flipConjugate,map_mul,map_mul,map_inv,Units.val_mul,Units.val_mul,he,eq]
  change u.val * truncated n (-e) t * (u⁻¹).val = truncated n f t
  rw [rootIntertwine u f (-e) n n hf neg rfl t,mul_assoc,Units.mul_inv,mul_one]

end
end ResearchSupport.Defs.Ramanujan.Integration
