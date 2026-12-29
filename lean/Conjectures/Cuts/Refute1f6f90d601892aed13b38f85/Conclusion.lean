import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Boundary
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Palette
import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Refine

/-
SPDX-License-Identifier: Apache-2.0
No closure-preserving clopen layers form a basis on the selected subspace.
-/

namespace M0356
open Set Filter Topology

theorem Palette.not_mzero (A : Palette) : ¬ CPBasis A.space IsClopen := by
  intro h
  obtain ⟨B,base⟩ := layers_of_basis h
  let bad := ⋃ n, (B n).excluded ∪ (B n).infiniteLoss
  have small : Thin bad := thin_iUnion fun n =>
    (B n).thin_excluded.union (B n).thin_infiniteLoss
  obtain ⟨K,hK,cov⟩ := small
  let S := (⋃ n, K n)ᶜ
  have gs : IsGδ S := by
    unfold S
    rw [compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun n => (hK n).isClosed.isOpen_compl
  have : PolishSpace S := gs.polishSpace
  let c (z : S) := z.val
  have large : ¬ Thin (range c) := by
    rw [show range c = S from Subtype.range_coe]
    exact (thin_all_compacts K hK).large_compl
  let I := ℕ × Step × ℕ
  have : Nonempty I := ⟨(0,Step.start,0)⟩
  let f (i : I) (n : ℕ) (z : S) := ((B i.1).walk i.2.1 i.2.2 z.val n).val z.val
  let g (i : I) (z : S) := peak ((B i.1).walk i.2.1 i.2.2 z.val) z.val
  have cf (i : I) (n : ℕ) : Continuous (f i n) :=
    ((B i.1).walk_value_continuous _ _ _).comp continuous_subtype_val
  obtain ⟨z,hz⟩ := A.select_limits c continuous_subtype_val large f cf g
    (fun i z => (B i.1).walk_limit _ _ z.val)
  obtain ⟨n,V,member,zero,low⟩ := base z.val
  have miss : z.val ∉ (B n).excluded ∪ (B n).infiniteLoss :=
    fun a => z.property (cov (mem_iUnion.mpr ⟨n,a⟩))
  obtain ⟨u,m,term⟩ := (B n).terminal_of_member
    (fun e => miss (Or.inr e)) (fun e => miss (Or.inl e)) V member zero low
  exact (B n).terminal_forbidden term member (hz (n,u,m))

theorem counterexample :
    ∃ (X : Type) (_ : TopologicalSpace X), DimBound X 0 ∧
      (T3Space X ∧ CPBasis X (fun _ => True)) ∧ ¬ CPBasis X IsClopen := by
  obtain ⟨A⟩ := Diagonal.palette_exists
  exact ⟨A.space,inferInstance,A.dim,hasMOne A,A.not_mzero⟩

end M0356