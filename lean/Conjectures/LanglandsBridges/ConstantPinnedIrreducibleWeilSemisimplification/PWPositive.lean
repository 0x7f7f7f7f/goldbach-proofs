import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWZero
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWOpposite
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDiagonal
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormCentral
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWCharacteristic
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWRootSign

/-! A diagonal grading, invariant modulo the nilpotent subspace. -/
noncomputable section
namespace PW
open Module Module.End
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [IsAlgClosed k] [FiniteDimensional k V]

variable [CharZero k]

set_option maxHeartbeats 720000 in
theorem positive_witness {G : Type} [Group G] (ρ : Representation k G V)
    (K Y : Subgroup G) [K.Normal] (U : Submodule k (End k V))
    (hle : U ≤ tangent ρ K) (hne : U ≠ ⊥) (hu : LieClosed U)
    (hnil : NilSpace U) (hst : Stable ρ Y U)
    (ho : nrm (tangent ρ K) U = orth (tangent ρ K) U)
    (hnd : orth (tangent ρ K) (tangent ρ K) ≤ ⊥) :
    ∃ (D : End k V) (f : k →ₗ[ℚ] ℚ), D ∈ tangent ρ K ∧
      (⨆ μ : k, D.eigenspace μ) = ⊤ ∧
      (∀ g ∈ Y, ρ g * D * ρ g⁻¹ - D ∈ U) ∧
      U ≤ Submodule.span k {x | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*x-x*D=a • x} ∧
      ∃ x ∈ U, x ≠ 0 ∧ ∃ a : k, 0 < f a ∧ D*x-x*D=a • x := by
  let π := ρ.comp K.subtype
  have hl : LieClosed (UPEC.tangSpace π) := tangent_lie ρ K
  obtain ⟨X,hX,_,hs,hr⟩ := exists_regular π U
  obtain ⟨hz,h0⟩ := zero_intersection π U hl hle hu hnil ho hnd X hX hs hr
  have hdiag := diagonal_centralizer π U hl hnd X hX hs hr h0
  obtain ⟨D,hD,hDX,htr,hY⟩ := characteristic ρ Y hl hle hu ho hnd
    (tangent_normal ρ K Y) hst X hX (adOp X) (adOp_apply X) hs
  obtain ⟨hd,hwt⟩ := hdiag D hD.1 hDX
  obtain ⟨f,hf⟩ := normalized_form k
  have sign (x : End k V) (hx : x ∈ U) (hx0 : x ≠ 0) (a : k) (ha : X*x-x*X=a • x) :
      ∃ d : k, D*x-x*D=d • x ∧ (0 < f d ∨ d = 0) ∧ ((∀ z ∈ U, Commute x z) → 0 < f d) := by
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hx0 (hz x hx (adOp_zero.mp (eig_adOp.mpr ha)))
    obtain ⟨y,hy,hb,ht⟩ := opposite hl hnd hX.1 hs (hle hx) hx0 ha
    obtain ⟨hc,he⟩ := opposite_grade ha hb ht
    have hT := hl (hle hx) hy
    have hscalar := (hdiag _ hT hc).2
    obtain ⟨b,hb'⟩ := hscalar a
    obtain ⟨c,hc'⟩ := hscalar (-a)
    obtain ⟨d,hd'⟩ := hwt a
    exact root_sign π X D x y f hf hu hnil hx hx0 (h0 _ hT hc) ht hc (he ▸ ha0)
      ⟨b,hb' _ ha⟩ ⟨c,hc' _ hb⟩ ⟨d,hd' _ ha⟩ htr
  refine ⟨D,f,hD.1,hd,hY,?_,?_⟩
  · let W := Submodule.span k {x | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*x-x*D=a • x}
    intro x hx
    refine eigen_induction hs U (mem_nrm.mp hX).2 (fun v => v ∈ W) ?_ W.zero_mem
      (fun _ _ => W.add_mem) x hx
    intro a u hu' ha
    by_cases h : u = 0
    · exact h.symm ▸ W.zero_mem
    obtain ⟨d,hd',hp,_⟩ := sign u hu' h a ha
    exact Submodule.subset_span (show u ∈ {x | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*x-x*D=a • x}
      from ⟨d,hp,hd'⟩)
  · obtain ⟨x,hx,hx0,hc,a,ha⟩ := central_eigen hle hu hnil hne X hX hs
    obtain ⟨d,hd',_,hp⟩ := sign x hx hx0 a ha
    exact ⟨x,hx,hx0,d,hp hc,hd'⟩

end PW
