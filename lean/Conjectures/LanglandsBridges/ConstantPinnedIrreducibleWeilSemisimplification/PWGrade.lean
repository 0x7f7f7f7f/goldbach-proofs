import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWSandwich
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormRegular
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWTrace

/-! Trace pairing for the grading by the adjoint action. -/
noncomputable section
namespace PW
open Module Module.End

variable {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H]
variable {X x y z : End k V} {a b : k}

theorem trace_weight (hx : X*x-x*X=a • x) (hy : X*y-y*X=b • y) (h : a+b ≠ 0) :
    LinearMap.trace k V (x*y) = 0 := by
  have he := trace_bracket x X y
  rw [show x*X-X*x = -(a • x) by rw [← hx, neg_sub], hy, neg_mul, smul_mul_assoc,
    mul_smul_comm, map_neg, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at he
  exact (mul_eq_zero.mp (show (a+b)*LinearMap.trace k V (x*y)=0 by
    rw [add_mul, ← he, add_neg_cancel])).resolve_left h

theorem weight_bracket (hx : X*x-x*X = a • x) (hy : X*y-y*X = b • y) :
    X*(x*y-y*x)-(x*y-y*x)*X=(a+b) • (x*y-y*x) := by
  rw [show X*(x*y-y*x)-(x*y-y*x)*X =
    (X*x-x*X)*y + x*(X*y-y*X) - (X*y-y*X)*x - y*(X*x-x*X) by noncomm_ring,
    hx, hy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, add_smul, smul_sub, smul_sub]
  abel

theorem grade_zero_lie {L : Submodule k (End k V)} (hl : LieClosed L) (X : End k V) :
    LieClosed (L ⊓ (adOp X).eigenspace 0) := by
  intro u v hu hv
  exact ⟨hl hu.1 hv.1, adOp_zero.mpr
    (((adOp_zero.mp hu.2).mul_right (adOp_zero.mp hv.2)).sub_right
      ((adOp_zero.mp hv.2).mul_right (adOp_zero.mp hu.2)))⟩

variable [FiniteDimensional k V] [CharZero k] [IsAlgClosed k]
def Uniform (π : Representation k H V) (U : Submodule k (End k V)) (X : End k V) : Prop :=
  ∀ Z : UPEC.Tangent k H, Z.act π ∈ nrm (UPEC.tangSpace π) U → Commute X (Z.act π) →
    ∀ (f : k →ₗ[ℚ] ℚ) (a : k), ∃ b : k, ∀ y : End k V, X*y-y*X = a • y →
      (Z.replica f).act π * y - y * (Z.replica f).act π = b • y

variable {π : Representation k H V} {U : Submodule k (End k V)}

theorem Uniform.central (hr : Uniform π U X) {Z : UPEC.Tangent k H}
    (hz : Z.act π ∈ nrm (UPEC.tangSpace π) U) (hc : Commute X (Z.act π))
    (f : k →ₗ[ℚ] ℚ) (hy : Commute X y) : Commute ((Z.replica f).act π) y := by
  by_cases h : y = 0
  · rw [h]; exact Commute.zero_right _
  obtain ⟨b,hb⟩ := hr Z hz hc f 0
  have hid := hb 1 (by simp)
  rw [mul_one, one_mul, sub_self] at hid
  have h1 : (1 : End k V) ≠ 0 := fun e => h (by rw [← one_mul y, e, zero_mul])
  have h0 := (smul_eq_zero.mp hid.symm).resolve_right h1
  have hp := hb y (eig_adOp.mp (adOp_zero.mpr hy))
  rw [h0, zero_smul, sub_eq_zero] at hp
  exact hp

theorem Uniform.only_zero (hr : Uniform π U X)
    (hx : x ∈ nrm (UPEC.tangSpace π) U) (hc : Commute X x)
    (hy : Commute X y) (hn : y ≠ 0) (hb : x*y-y*x = b • y) : b = 0 := by
  obtain ⟨Z,rfl⟩ := hx.1
  refine (Module.forall_dual_apply_eq_zero_iff ℚ b).mp fun f => ?_
  have he : y ∈ (Z.act (π.linHom π)).eigenspace b := by
    rw [← tang_ad]
    exact eig_adOp.mpr hb
  have he' := Z.replica_apply f (π.linHom π) (eigenspace_le_maxGenEigenspace he)
  rw [← tang_ad, adOp_apply, sub_eq_zero.mpr (hr.central hx hc f hy).eq] at he'
  exact_mod_cast (smul_eq_zero.mp he'.symm).resolve_right hn

omit [CharZero k] in
theorem trace_zero_grade {B : Submodule k (End k V)}
    (hs : (adOp X).IsSemisimple) (hst : ∀ y ∈ B, X*y-y*X ∈ B)
    (hx : Commute X x)
    (hz : ∀ y ∈ B, Commute X y → LinearMap.trace k V (x*y) = 0) :
    ∀ y ∈ B, LinearMap.trace k V (x*y) = 0 := by
  refine eigen_induction hs B hst (fun y => LinearMap.trace k V (x*y) = 0) ?_ (by simp) ?_
  · intro a y hy ha
    by_cases h : a = 0
    · subst a
      exact hz y hy (adOp_zero.mp (mem_eigenspace_iff.mpr ha))
    · exact trace_weight (eig_adOp.mp (adOp_zero.mpr hx)) ha (by simpa)
  · intro u v hu hv
    rw [mul_add, map_add, hu, hv, add_zero]

end PW
