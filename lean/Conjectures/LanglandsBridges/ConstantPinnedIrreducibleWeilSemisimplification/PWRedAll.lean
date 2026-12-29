import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWParabolic
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormMax

/-! Reductivity by contradiction from a positive-weight witness.
The trace pairing is nondegenerate by `UPEC.transfer_trace` from
`UnitaryParameterExtensionClassification.TransferTrace`. -/

noncomputable section
namespace PW
open UPEC (Mat Vec matRep)

theorem red_all {k G C : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [Group C] [Finite C] {n : ℕ}
    (A : G →* Mat k n) (pr : G →* C) (hi : Function.Injective A)
    (hK : ∀ x : Mat k n, (∀ p, van A (pr.ker : Set G) p → ev p x = 0) →
      ∃ g ∈ pr.ker, A g = x)
    (hr : red A (pr.ker : Set G))
    (hpositive :
      let ρ := matRep A
      let L := tangent ρ pr.ker
      ∀ (Y : Subgroup G) (U : Submodule k (Module.End k (Vec k n))),
        U ≤ L → U ≠ ⊥ → LieClosed U → NilSpace U → Stable ρ Y U →
        nrm L U = orth L U → orth L L ≤ ⊥ →
        ∃ (D : Module.End k (Vec k n)) (f : k →ₗ[ℚ] ℚ), D ∈ L ∧
          (⨆ μ : k, D.eigenspace μ) = ⊤ ∧
          (∀ g ∈ Y, ρ g * D * ρ g⁻¹ - D ∈ U) ∧
          U ≤ Submodule.span k {x | ∃ a : k, (0 < f a ∨ a = 0) ∧ D*x-x*D=a • x} ∧
          ∃ x ∈ U, x ≠ 0 ∧ ∃ a : k, 0 < f a ∧ D*x-x*D=a • x) :
    ∀ Y : Subgroup G, (∀ P w, co A pr.ker P w →
      (∀ g ∈ Y, par A P w g) → ∀ g : G, par A P w g) → red A (Y : Set G) := by
  let ρ := matRep A
  let L := tangent ρ pr.ker
  let r := A.comp pr.ker.subtype
  have htr : ∀ x ∈ L, (∀ y ∈ L, LinearMap.trace k (Vec k n) (x*y) = 0) → x = 0 :=
    UPEC.transfer_trace r (red_matrix A pr.ker hK hr) (matRep r) (fun _ h => h)
  have hnd : orth L L ≤ ⊥ := by
    intro x hx
    rw [Submodule.mem_bot]
    exact htr x hx.1 hx.2
  intro Y hpar H hH x hx
  by_contra hne
  have hHne : H ≠ ⊥ := fun he => hne (Subgroup.mem_bot.mp (he ▸ hx))
  have hn := meet_nontrivial A pr hi hHne (fun g hg => (hH g hg).2.1)
  have hst : ∀ g ∈ Y, ∀ h ∈ H ⊓ pr.ker, g * h * g⁻¹ ∈ H ⊓ pr.ker := by
    intro g hg h hh
    exact ⟨(hH h hh.1).2.2 g hg, (inferInstance : pr.ker.Normal).conj_mem _ hh.2 g⟩
  obtain ⟨U, hle, hu, hl, hnil, hs, ho⟩ :=
    exists_nil_normalizer A pr.ker Y (H ⊓ pr.ker) hi hn inf_le_right
      (fun g hg => (hH g hg.1).2.1) hst
  obtain ⟨D, f, hD, hd, hY, hU, hp⟩ := hpositive Y U hle hu hl hnil hs ho hnd
  exact parabolic_false A pr.ker Y hK hpar U D f hD hd hle hnil hY hU hp htr

end PW
