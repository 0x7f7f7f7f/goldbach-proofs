import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Thin

/-
SPDX-License-Identifier: Apache-2.0
A Bernstein selection for the vertical coordinate. The initial-ordinal
enumeration is adapted from the method of LL478.labeled_choice in the
Goldbach community module BookProblem478 (8a77a6512d).
-/

namespace SepDims359
open Set TopologicalSpace
open scoped Cardinal

theorem pt_card : #Pt = 𝔠 := by
  unfold Pt
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.mk_nat,Cardinal.aleph0_power_aleph0]

namespace Bernstein

def box (g : Pt) : Set Pt := univ.pi (fun n => Iic (g n))

theorem compact_box (g : Pt) : IsCompact (box g) :=
  isCompact_univ_pi fun n => (finite_Iic (g n)).isCompact

theorem contained_box (K : Set Pt) (k : IsCompact K) : ∃ g, K ⊆ box g := by
  choose g hg using fun n => ((k.image (continuous_apply n)).finite_of_discrete.bddAbove)
  exact ⟨g,fun x hx n _ => hg n ⟨x,hx,rfl⟩⟩

private theorem choose_tags {I : Type} (hi : #I ≤ 𝔠) (P : I → Set ℝ)
    (big : ∀ i, #(P i) = 𝔠) :
    ∃ d : I → ℝ, Function.Injective d ∧ (∀ i, d i ∈ P i) ∧ ∀ i (q : ℚ), (q : ℝ) ≠ d i := by
  classical
  let o := (Cardinal.mk I).ord
  let J := o.ToType
  have hJ : #J = #I := Cardinal.mk_ord_toType _
  let e : J ≃ I := (Cardinal.eq.mp hJ).some
  have small (j : J) : #(Iio j) < 𝔠 := by
    have hh : (#J).ord = Ordinal.type (fun x y : J => x < y) := by
      rw [hJ]
      exact (Ordinal.type_toType o).symm
    exact (Cardinal.mk_Iio_lt j hh).trans_le (hJ ▸ hi)
  have fresh (j : J) (p : ∀ i : J, i < j → ℝ) :
      ∃ x ∈ P (e j), (∀ q : ℚ, (q : ℝ) ≠ x) ∧ ∀ i h, x ≠ p i h := by
    let A := range (fun q : ℚ => (q : ℝ))
    let B := range (fun i : Iio j => p i.val i.property)
    have a : #A < 𝔠 := Cardinal.mk_range_le.trans_lt
      (Cardinal.mk_le_aleph0.trans_lt Cardinal.aleph0_lt_continuum)
    have b : #B < 𝔠 := Cardinal.mk_range_le.trans_lt (small j)
    have ab : #(A ∪ B : Set ℝ) < 𝔠 := (Cardinal.mk_union_le _ _).trans_lt
      (Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum a b)
    have miss : ¬ P (e j) ⊆ A ∪ B := fun sub =>
      (big _).not_lt ((Cardinal.mk_le_mk_of_subset sub).trans_lt ab)
    obtain ⟨x,hx,notin⟩ := not_subset.mp miss
    exact ⟨x,hx,fun q eq => notin (Or.inl ⟨q,eq⟩),
      fun i h eq => notin (Or.inr ⟨⟨i,h⟩,eq.symm⟩)⟩
  let step (j : J) (p : ∀ i : J, i < j → ℝ) := (fresh j p).choose
  let g : J → ℝ := wellFounded_lt.fix step
  have eqn (j : J) : g j = step j (fun i _ => g i) := wellFounded_lt.fix_eq step j
  have hg (j : J) : g j ∈ P (e j) ∧ (∀ q : ℚ, (q : ℝ) ≠ g j) ∧
      ∀ i, i < j → g j ≠ g i := by
    rw [eqn j]
    exact (fresh j (fun i _ => g i)).choose_spec
  have inj : Function.Injective g := by
    intro i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((hg j).2.2 _ lt h.symm).elim
    · exact eq
    · exact ((hg i).2.2 _ gt h).elim
  refine ⟨g ∘ e.symm,inj.comp e.symm.injective,?_,fun i => (hg (e.symm i)).2.1⟩
  intro i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using (hg (e.symm i)).1

private theorem prod_small {A B : Type} (a : #A ≤ 𝔠) (b : #B ≤ 𝔠) :
    #(A × B) ≤ 𝔠 := by
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  exact (mul_le_mul' a b).trans_eq Cardinal.continuum_mul_self

private theorem seq_small {A : Type} (a : #A ≤ 𝔠) : #(ℕ → A) ≤ 𝔠 := by
  rw [Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_nat]
  exact (Cardinal.power_le_power_right a).trans_eq Cardinal.continuum_power_aleph0

private abbrev Span := {ab : ℝ × ℝ // ab.1 < ab.2}
private abbrev Pos := (ℕ → Pt) × ℕ × Span
private abbrev Neg := {f : C(Pt,ℝ) // #(range f) = 𝔠}

private theorem small_request : #(Pos ⊕ Neg) ≤ 𝔠 := by
  have rr := Cardinal.mk_real.le
  have hS : #Span ≤ 𝔠 := (Cardinal.mk_subtype_le _).trans (prod_small rr rr)
  have hP : #Pos ≤ 𝔠 := prod_small (seq_small pt_card.le)
    (prod_small (Cardinal.mk_nat.le.trans Cardinal.aleph0_le_continuum) hS)
  obtain ⟨d,hd⟩ := exists_dense_seq Pt
  have e : Function.Injective (fun f : C(Pt,ℝ) => (fun n => f (d n))) := by
    intro f g h
    exact DFunLike.coe_injective (hd.equalizer f.continuous g.continuous h)
  have hN : #Neg ≤ 𝔠 := (Cardinal.mk_subtype_le _).trans
    ((Cardinal.mk_le_of_injective e).trans (seq_small rr))
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hP hN).trans_eq Cardinal.continuum_add_self

theorem coloring_exists : Nonempty Coloring := by
  classical
  let P : Pos ⊕ Neg → Set ℝ :=
    Sum.elim (fun i : Pos => Ioo i.2.2.val.1 i.2.2.val.2) (fun f : Neg => range f.val)
  have sizes (i) : #(P i) = 𝔠 := by
    cases i with
    | inl k => exact Cardinal.mk_Ioo_real k.2.2.property
    | inr f => exact f.property
  obtain ⟨d,inj,good,irr⟩ := choose_tags small_request P sizes
  let K (t : ℝ) := if h : ∃ i, d (.inl i) = t then ⋃ n, box (h.choose.1 n) else ∅
  have eq (i : Pos) : K (d (.inl i)) = ⋃ n, box (i.1 n) := by
    have h : ∃ j, d (.inl j) = d (.inl i) := ⟨i,rfl⟩
    have ej : h.choose = i := Sum.inl.inj (inj h.choose_spec)
    unfold K; rw [dite_eq_left h,ej]
  refine ⟨⟨K,?_,?_,?_⟩⟩
  · intro t
    unfold K
    split
    · exact thin_all_compacts _ (fun _ => compact_box _)
    · exact thin_empty
  · rintro S ⟨L,compact,sub⟩
    choose g hg using fun n => contained_box (L n) (compact n)
    let T (i : ℕ) := range fun a => d (.inl (g,i,a))
    refine ⟨T,?_,?_,?_⟩
    · intro i a b ab
      let k : Span := ⟨(a,b),ab⟩
      exact ⟨_,mem_range_self k,good (.inl (g,i,k))⟩
    · rintro i _ ⟨s,rfl⟩
      exact ⟨by rw [eq]; exact sub.trans (iUnion_mono hg),irr _⟩
    · rintro i j _ ⟨s,rfl⟩ ⟨t,e⟩
      exact congrArg (fun a : Pos => a.2.1) (Sum.inl.inj (inj e)).symm
  · intro f hf
    let r : Neg := ⟨f,hf⟩
    obtain ⟨x,hx⟩ := show d (.inr r) ∈ range f from good (.inr r)
    have miss : ¬ ∃ i, d (.inl i) = d (.inr r) := by
      rintro ⟨i,h⟩
      cases inj h
    exact ⟨x,by rw [hx]; unfold K; rw [dite_eq_right miss]⟩

end Bernstein
end SepDims359
