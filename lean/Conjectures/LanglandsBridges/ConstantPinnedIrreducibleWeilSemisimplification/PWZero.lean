import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWGrade
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormFixed

noncomputable section
namespace PW
open Module Module.End
variable {k V H : Type} [Field k] [AddCommGroup V] [Module k V] [Group H] [CharZero k] [IsAlgClosed k] [FiniteDimensional k V]

/-- The nilpotent subspace has no zero weight. Consequently the entire zero
weight in the ambient tangent algebra normalizes it. -/
theorem zero_intersection (π : Representation k H V) (U : Submodule k (End k V))
    (hl : LieClosed (UPEC.tangSpace π)) (hle : U ≤ UPEC.tangSpace π)
    (hu : LieClosed U) (hnil : NilSpace U)
    (ho : nrm (UPEC.tangSpace π) U = orth (UPEC.tangSpace π) U)
    (hnd : orth (UPEC.tangSpace π) (UPEC.tangSpace π) ≤ ⊥)
    (X : End k V) (hX : X ∈ nrm (UPEC.tangSpace π) U)
    (hs : (adOp X).IsSemisimple) (hr : Uniform π U X) :
    (∀ x ∈ U, Commute X x → x = 0) ∧
      (∀ z ∈ UPEC.tangSpace π, Commute X z → z ∈ nrm (UPEC.tangSpace π) U) := by
  let L := UPEC.tangSpace π
  let P := nrm L U
  have hp : LieClosed P := nrm_lie hl _
  let Z := (adOp X).eigenspace 0
  have hcut : U ⊓ Z = ⊥ := by
    by_contra he
    have hst (p : End k V) (hp' : p ∈ P ⊓ Z) (u : End k V) (hu' : u ∈ U ⊓ Z) :
        p*u-u*p ∈ U ⊓ Z :=
      ⟨(mem_nrm.mp hp'.1).2 u hu'.1, (grade_zero_lie hp X hp'
        (show u ∈ P ⊓ Z from ⟨le_nrm hle hu hu'.1,hu'.2⟩)).2⟩
    obtain ⟨z,hz,hz',hcomm⟩ := engel_fixed (P ⊓ Z) (U ⊓ Z) (grade_zero_lie hp X) hst
      (fun _ p _ u hn _ hb => hr.only_zero p.1 (adOp_zero.mp p.2) (adOp_zero.mp u.2) hn hb) he
    have hzx : Commute X z := adOp_zero.mp hz.2
    have hzl : z ∈ L := hle hz.1
    apply hz'
    apply (Submodule.mem_bot k).mp
    apply hnd
    refine mem_orth.mpr ⟨hzl, trace_zero_grade hs (fun _ hv => hl hX.1 hv) hzx ?_⟩
    intro y hy hcy
    let c := z*y-y*z
    have hc : Commute X c := (hzx.mul_right hcy).sub_right (hcy.mul_right hzx)
    have hcu : c ∈ U := by
      apply orth_orth_le hle hnd
      rw [← ho]
      refine mem_orth.mpr ⟨hl hzl hy, trace_zero_grade hs (fun _ hv => hp hX hv) hc ?_⟩
      intro p hpn hcp
      have hm : p*z-z*p = 0 := sub_eq_zero.mpr (hcomm p ⟨hpn,adOp_zero.mpr hcp⟩).eq
      rw [LinearMap.trace_mul_comm, ← trace_bracket, hm, zero_mul, map_zero]
    have hcz : Commute z c :=
      (hcomm c ⟨le_nrm hle hu hcu, adOp_zero.mpr hc⟩).symm
    exact (LinearMap.isNilpotent_trace_of_isNilpotent
      (nil_product z y (hnil z hz.1) (hnil c hcu) hcz)).eq_zero
  have hzero (x : End k V) (hx : x ∈ U) (hc : Commute X x) : x = 0 := by
    have h : x ∈ U ⊓ Z := ⟨hx,adOp_zero.mpr hc⟩
    rwa [hcut, Submodule.mem_bot] at h
  refine ⟨hzero, ?_⟩
  intro z hz hc
  rw [ho]
  refine mem_orth.mpr ⟨hz, trace_zero_grade hs (mem_nrm.mp hX).2 hc ?_⟩
  intro u huv hcu
  rw [hzero u huv hcu, mul_zero, map_zero]

end PW
