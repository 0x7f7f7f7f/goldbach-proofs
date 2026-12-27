import Conjectures.GeneralizedRamanujan.ClosedGroupWeilLift.ParameterInGroup
namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section

theorem extendScaling {W A : Type} [Group W] [Ring A] [Algebra ℂ A]
    (r : W →* Aˣ) (z : W →* ℂˣ) (D : A) (s : Set W)
    (hs : Subgroup.closure s = ⊤)
    (hd : ∀ w ∈ s, (r w).val * D = ((z w : ℂ)^2 • D) * (r w).val) (w : W) :
    (r w).val * D = ((z w : ℂ)^2 • D) * (r w).val := by
  have hw : w ∈ Subgroup.closure s := by rw [hs]; trivial
  induction hw using Subgroup.closure_induction with
  | one => simp
  | mem g hg => exact hd g hg
  | mul g h _ _ hg hh =>
    rw [map_mul,map_mul,Units.val_mul,Units.val_mul,mul_pow,mul_assoc,hh,
      ← mul_assoc,mul_smul_comm,hg]
    simp only [smul_mul_assoc,mul_assoc,smul_smul]
    rw [mul_comm ((z h : ℂ)^2)]
  | inv g _ hg =>
    rw [map_inv,map_inv]
    apply (Units.mul_right_inj (r g)).mp
    rw [← mul_assoc,Units.mul_inv,one_mul,← mul_assoc, mul_smul_comm,hg]
    simp [mul_assoc,smul_smul]

end
end ResearchSupport.Defs.Ramanujan.Integration
