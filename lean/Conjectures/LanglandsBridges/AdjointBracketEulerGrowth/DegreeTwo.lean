import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegUpper
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegCentral

/-! The two degree-two criteria in Theorem 37.1, Jihao Liu,
liuxiv:2612.0205v1. For the quadratic case, restrict the adjoint map
of a generic toral element to the scalar eigenspace. Its image consists
of untwisted fixed vectors and its kernel lies in the toral space. -/

noncomputable section
open scoped Classical
open ACG Module LieAlgebra
namespace ABEG

theorem Degree.quadratic_rank {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
    {H : GroupSet K} (hr : Red H) (hq : Quad H) (hd : d H 0 ≤ 8) : d H 1 ≤ 16 := by
  obtain ⟨_,hf⟩ := exists_model K
  let _ := Module.Finite.of_basis (rootBasis hf)
  obtain ⟨A,ha,hm⟩ := exists_torus H
  obtain ⟨t,ht,hfull⟩ := ha.generic
  let T := (ad K (V8 K) t).comp (sign H).subtype
  have hi : LinearMap.range T ≤ plus H := by
    rintro _ ⟨x,rfl⟩
    exact bracket_sign hq (ha.le ht) x.property
  have hk : (LinearMap.ker T).map (sign H).subtype ≤ A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ha.joint_le hm hr hq ⟨x.property,ha.kernel ht hfull hx⟩
  have hrange : finrank K (LinearMap.range T) ≤ 8 :=
    (Submodule.finrank_mono hi).trans (by rwa [← d_zero])
  have hker : finrank K (LinearMap.ker T) ≤ 8 := by
    rw [← Submodule.finrank_map_subtype_eq (sign H)]
    exact (Submodule.finrank_mono hk).trans ha.rank
  rw [d_quad hq,← LinearMap.finrank_range_add_finrank_ker T]
  exact Nat.add_le_add hrange hker

theorem degree_two (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (H : GroupSet K)
    (hr : ∀ P : Submodule K (V8 K), Stable H P → ∃ U, Stable H U ∧ IsCompl P U)
    (_ht : ∃ m : ℕ, 0 < m ∧ ∀ a ∈ H, a.2 ^ m = 1) :
    (d H 1 ≤ 16 → 0 < residue (fixed H) 2) ∧
    ((∀ a ∈ H, a.2 ^ 2 = 1) → d H 0 ≤ 8 → d H 1 ≤ 16 ∧ 0 < residue (fixed H) 2) := by
  refine ⟨Degree.positive_two hr,fun hq hd => ?_⟩
  have h := Degree.quadratic_rank hr hq hd
  exact ⟨h,Degree.positive_two hr h⟩

end ABEG
