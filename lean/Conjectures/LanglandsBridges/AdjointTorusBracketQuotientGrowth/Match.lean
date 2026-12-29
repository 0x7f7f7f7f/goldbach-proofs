import Mathlib

/- A spanning family can be matched to a basis using nonzero
   coordinates. We apply the Leibniz formula to a basis minor. -/
noncomputable section
open scoped Classical
open Module
namespace ATQ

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

omit [Fintype ι] in
theorem supplement (L D : Submodule K V) [FiniteDimensional K L] (h : D ≤ L) :
    ∃ y : Fin (finrank K L - finrank K D) → V, (∀ i, y i ∈ L) ∧
      L ≤ D ⊔ Submodule.span K (Set.range y) := by
  obtain ⟨N,hN⟩ := D.exists_isCompl
  let Y := N ⊓ L
  have hY : Y ≤ L := inf_le_right
  have he : D ⊔ Y = L := by
    apply le_antisymm (sup_le h hY)
    intro x hx
    have he : x ∈ D ⊔ N := by rw [hN.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp he
    exact Submodule.mem_sup.mpr ⟨u,hu,v,⟨hv,L.add_mem_iff_right (h hu) |>.mp hx⟩,rfl⟩
  have hi : D ⊓ Y = ⊥ := (hN.disjoint.mono_right (show Y ≤ N from inf_le_left)).eq_bot
  let _ := Submodule.finiteDimensional_of_le h
  let _ := Submodule.finiteDimensional_of_le hY
  have hdim := D.finrank_sup_add_finrank_inf_eq Y
  rw [he,hi,finrank_bot] at hdim
  have hcard : finrank K L - finrank K D = finrank K Y := by omega
  rw [hcard]
  let B := Module.finBasis K Y
  refine ⟨fun i => (B i).val,fun i => hY (B i).property,?_⟩
  have hs : Submodule.span K (Set.range fun i => (B i).val) = Y := by
    rw [show (fun i => (B i).val) = Y.subtype ∘ B from rfl,Set.range_comp,
      ← Submodule.map_span,B.span_eq,Submodule.map_subtype_top]
  rw [hs,he]

end ATQ
