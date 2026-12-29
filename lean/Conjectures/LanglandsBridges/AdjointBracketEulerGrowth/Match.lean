import Mathlib

/- A spanning family can be matched to a basis using nonzero
   coordinates. We apply the Leibniz formula to a basis minor. -/
noncomputable section
open scoped Classical
open Module
namespace ABEG

variable {K V ι α : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

theorem match_coordinates (B : Basis ι K V) (v : α → V)
    (h : ⊤ ≤ Submodule.span K (Set.range v)) :
    ∃ u : ι → α, Function.Injective u ∧ ∀ i, B.repr (v (u i)) i ≠ 0 := by
  let b := Basis.ofSpan h
  let _ := Module.Finite.of_basis B
  let _ := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivOfCardEq ((finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis B))
  let c := b.reindex e
  have hc (i : ι) : ∃ a, v a = c i :=
    Basis.ofSpan_subset h ⟨e.symm i,(Basis.reindex_apply b e i).symm⟩
  choose f hf using hc
  have hi : Function.Injective f := by
    intro i j he
    exact c.injective ((hf i).symm.trans ((congrArg v he).trans (hf j)))
  have hd := (B.isUnit_det c).ne_zero
  rw [Basis.det_apply,Matrix.det_apply'] at hd
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hn := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ)
  refine ⟨f ∘ σ.symm, hi.comp σ.symm.injective,fun i => ?_⟩
  have he := hn (σ.symm i) (Finset.mem_univ _)
  rw [σ.apply_symm_apply,Basis.toMatrix_apply] at he
  rw [Function.comp_apply,hf]
  exact he

theorem match_bound [Fintype α] (B : Basis ι K V) (v : α → V)
    (h : ⊤ ≤ Submodule.span K (Set.range v))
    (w : ι → ℝ) (b : α → ℝ) (hb : ∀ a, 0 ≤ b a)
    (hw : ∀ i a, B.repr (v a) i ≠ 0 → w i ≤ b a) :
    ∑ i, w i ≤ ∑ a, b a := by
  obtain ⟨f,hf,hn⟩ := match_coordinates B v h
  calc
    _ ≤ ∑ i, b (f i) := Finset.sum_le_sum fun i _ => hw i _ (hn i)
    _ = ∑ a ∈ Finset.univ.image f, b a := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hb a)

/- Choose the residues from the given basis. In particular the lifts keep
    their original weights, even if the denominator has no preferred basis. -/
omit [Fintype ι] in
theorem supplement (L D : Submodule K V) [FiniteDimensional K L] (h : D ≤ L)
    (B : Basis ι K L) :
    ∃ f : Fin (finrank K L - finrank K D) → ι, Function.Injective f ∧
      L ≤ D ⊔ Submodule.span K (Set.range fun i => (B (f i)).val) := by
  let N := D.comap L.subtype
  have he : N.map L.subtype = D :=
    Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
  have hd : finrank K (L ⧸ N) = finrank K L - finrank K D := by
    have hh := N.finrank_quotient_add_finrank
    rw [← Submodule.finrank_map_subtype_eq L N,he] at hh
    omega
  let v := N.mkQ ∘ B
  have hs : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [show v = N.mkQ ∘ B from rfl,Set.range_comp,← Submodule.map_span,
      B.span_eq,Submodule.map_top,Submodule.range_mkQ]
  let b := Basis.ofSpan hs
  let _ := FiniteDimensional.fintypeBasisIndex b
  let e := Fintype.equivOfCardEq
    ((finrank_eq_card_basis b).symm.trans (hd.trans (Fintype.card_fin _).symm))
  let c := b.reindex e
  have hc (i : Fin (finrank K L - finrank K D)) : ∃ a, v a = c i :=
    Basis.ofSpan_subset hs ⟨e.symm i,(Basis.reindex_apply b e i).symm⟩
  choose f hf using hc
  have hi : Function.Injective f := fun i j h =>
    c.injective ((hf i).symm.trans ((congrArg v h).trans (hf j)))
  have hp : N ⊔ Submodule.span K (Set.range (B ∘ f)) = ⊤ := by
    rw [← Submodule.map_mkQ_eq_top,Submodule.map_span,← Set.range_comp]
    rw [show N.mkQ ∘ (B ∘ f) = c from funext hf,c.span_eq]
  have hh := congrArg (Submodule.map L.subtype) hp
  rw [Submodule.map_sup,he,Submodule.map_span,← Set.range_comp,Submodule.map_subtype_top] at hh
  exact ⟨f,hi,hh.ge⟩

end ABEG
