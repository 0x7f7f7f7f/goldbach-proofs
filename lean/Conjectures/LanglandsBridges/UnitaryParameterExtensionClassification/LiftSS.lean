import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent

noncomputable section
open scoped Classical
namespace UPEC

private def projectionDiff {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (U : Submodule k V) : Submodule k (Module.End k V) := by
  refine closedSubspace k {f | (∀ x, f x ∈ U) ∧ ∀ x ∈ U, f x = 0} ?_ ?_ ?_
  · exact ⟨fun _ => U.zero_mem, fun _ _ => rfl⟩
  · rintro f g ⟨hf, hf₀⟩ ⟨hg, hg₀⟩
    refine ⟨fun x => U.add_mem (hf x) (hg x), ?_⟩
    intro x hx
    rw [LinearMap.add_apply, hf₀ x hx, hg₀ x hx, zero_add]
  · rintro c f ⟨hf, hf₀⟩
    refine ⟨fun x => U.smul_mem c (hf x), ?_⟩
    intro x hx
    rw [LinearMap.smul_apply, hf₀ x hx, smul_zero]

theorem ss_of_fixed_lift {k H : Type} [Field k] [Group H] {n : ℕ} (r : H →* Mat k n)
    (h : let ρ := Representation.linHom (matRep r) (matRep r)
         ∀ (W : Submodule k (Module.End k (Vec k n))), (∀ g x, x ∈ W → ρ g x ∈ W) →
           ∀ v : Module.End k (Vec k n), (∀ g, ρ g v - v ∈ W) →
             ∃ y, y - v ∈ W ∧ ∀ g, ρ g y = y) : SS r := by
  intro U hU
  obtain ⟨V, hUV⟩ := U.exists_isCompl
  let v := U.projection V hUV
  have hv : LinearMap.IsProj U v :=
    ⟨Submodule.projection_apply_mem hUV,
      fun _ hx => Submodule.projection_apply_of_mem_left hUV hx⟩
  let ρ := Representation.linHom (matRep r) (matRep r)
  have hact (g : H) (x : Vec k n) (hx : x ∈ U) : matRep r g x ∈ U := hU g x hx
  have hW : ∀ g f, f ∈ projectionDiff U → ρ g f ∈ projectionDiff U := by
    rintro g f ⟨hf, hf₀⟩
    refine ⟨fun x => hact g _ (hf (matRep r g⁻¹ x)), ?_⟩
    intro x hx
    change matRep r g (f (matRep r g⁻¹ x)) = 0
    rw [hf₀ _ (hact g⁻¹ x hx), map_zero]
  have hd : ∀ g, ρ g v - v ∈ projectionDiff U := by
    intro g
    refine ⟨fun x => U.sub_mem (hact g _ (hv.map_mem (matRep r g⁻¹ x))) (hv.map_mem x), ?_⟩
    intro x hx
    change matRep r g (v (matRep r g⁻¹ x)) - v x = 0
    rw [hv.map_id _ (hact g⁻¹ x hx), hv.map_id x hx, Representation.self_inv_apply, sub_self]
  obtain ⟨y, ⟨hy, hy₀⟩, hfix⟩ := h (projectionDiff U) hW v hd
  have hyproj : LinearMap.IsProj U y := by
    constructor
    · intro x
      simpa only [LinearMap.sub_apply, sub_add_cancel] using U.add_mem (hy x) (hv.map_mem x)
    · intro x hx
      exact (sub_eq_zero.mp (hy₀ x hx)).trans (hv.map_id x hx)
  refine ⟨LinearMap.ker y, ?_, hyproj.isCompl⟩
  intro g x hx
  have hc := LinearMap.congr_fun (hfix g) (matRep r g x)
  change matRep r g (y (matRep r g⁻¹ (matRep r g x))) = y (matRep r g x) at hc
  rw [Representation.inv_self_apply, LinearMap.mem_ker.mp hx, map_zero] at hc
  exact hc.symm

end UPEC
