import Mathlib

theorem Conjectures.LanglandsBridges.DanusAbelEvaluationChart : (by
  classical
  exact
    ∀ (k X : Type) [Field k] (U : Set X)
      (V : Submodule k (X → k)) [FiniteDimensional k V],
      (∀ f ∈ V, f ≠ 0 → ∃ x ∈ U, f x ≠ 0) →
      ∃ p : Fin (Module.finrank k V) ↪ X,
        (∀ i, p i ∈ U) ∧
        ∃ e : ↥V ≃ₗ[k] (Fin (Module.finrank k V) → k),
          ∀ f i, e f i = f.val (p i)) := by
  classical
  intro k X _ U V _ h
  let ev : U → Module.Dual k V := fun x => (LinearMap.proj x.val).comp V.subtype
  have hs : Submodule.span k (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro f hf
    obtain ⟨x, hx, hfx⟩ := h f.val f.property (fun hz => hf (Subtype.ext hz))
    exact ⟨ev ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, hfx⟩
  obtain ⟨ι, a, ha, hspan, hi⟩ := exists_linearIndependent' k ev
  let b : Module.Basis ι k (Module.Dual k V) :=
    Module.Basis.mk hi (hspan.trans hs).ge
  let := FiniteDimensional.fintypeBasisIndex b
  have hc : Fintype.card ι = Module.finrank k V :=
    (Module.finrank_eq_card_basis b).symm.trans Subspace.dual_finrank_eq
  let r := Fintype.equivFinOfCardEq hc
  let p : Fin (Module.finrank k V) ↪ X :=
    ⟨fun i => (a (r.symm i)).val, Subtype.val_injective.comp (ha.comp r.symm.injective)⟩
  refine ⟨p, fun i => (a (r.symm i)).property,
    (Module.evalEquiv k V).trans (b.reindex r).dualBasis.equivFun, ?_⟩
  intro f i
  rw [LinearEquiv.trans_apply, Module.Basis.dualBasis_equivFun, Module.Basis.reindex_apply]
  unfold b
  rw [Module.Basis.mk_apply]
  rfl
