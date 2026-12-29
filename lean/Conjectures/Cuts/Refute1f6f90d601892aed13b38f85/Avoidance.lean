import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Splitting
import Mathlib.Analysis.Real.Cardinality

/-
SPDX-License-Identifier: Apache-2.0
Avoid fewer than continuum many previously assigned values. This does not
require any equality between cardinal characteristics of the continuum.
-/

namespace M0356
open Set Topology TopologicalSpace
open scoped Cardinal

private def distinguish {Z : Type} (c : Z → Pt) (h : Z → ℝ) (K : ℝ → Set Pt) :
    Set (Z × Z) := {xy | c xy.1 ∈ K (h xy.1) → h xy.1 ≠ h xy.2}

private theorem dense_distinguish {Z : Type} [TopologicalSpace Z] (c : Z → Pt)
    (cc : Continuous c) (large : ∀ u : Set Z, IsOpen u → u.Nonempty → ¬ Thin (c '' u))
    (h : Z → ℝ) (ch : Continuous h) (K : ℝ → Set Pt) (ck : ∀ t, IsCompact (K t)) :
    Dense (interior (distinguish c h K)) := by
  rw [dense_iff_inter_open]
  rintro U ou ⟨⟨a,b⟩,ab⟩
  obtain ⟨A,B,oa,ob,aa,bb,sub⟩ := isOpen_prod_iff.mp ou a b ab
  by_cases neq : ∃ x ∈ A, ∃ y ∈ B, h x ≠ h y
  · obtain ⟨x,hx,y,hy,d⟩ := neq
    refine ⟨(x,y),sub ⟨hx,hy⟩,?_⟩
    have o : IsOpen {p : Z × Z | h p.1 ≠ h p.2} :=
      isOpen_ne_fun (ch.comp continuous_fst) (ch.comp continuous_snd)
    have su : {p : Z × Z | h p.1 ≠ h p.2} ⊆ distinguish c h K := fun _ ne _ => ne
    exact interior_maximal su o d
  push Not at neq
  obtain ⟨_,⟨x,hx,rfl⟩,nx⟩ := not_subset.mp
    (show ¬ c '' A ⊆ K (h b) from fun s => large A oa ⟨a,aa⟩ ((thin_compact (ck _)).mono s))
  let W := A ∩ c ⁻¹' (K (h b))ᶜ
  have ow : IsOpen W := oa.inter (((ck _).isClosed.isOpen_compl).preimage cc)
  refine ⟨(x,b),sub ⟨hx,bb⟩,interior_maximal ?_ (ow.prod ob) ⟨⟨hx,nx⟩,bb⟩⟩
  intro p hp inp
  have eq : h p.1 = h b := neq p.1 hp.1.1 b bb
  exact False.elim (hp.1.2 (eq ▸ inp))

/-- At most one branch per index and coordinate can hit that forbidden pair.
If a coordinate is constant on an open set the corresponding compact can be
avoided on a smaller open set, as used in the preceding lemma. -/
theorem avoid_previous {Z : Type} [TopologicalSpace Z] [PolishSpace Z]
    (c : Z → Pt) (cc : Continuous c) (large : ¬ Thin (range c))
    (h : ℕ → Z → ℝ) (ch : ∀ i, Continuous (h i))
    {J : Type} (small : #J < 𝔠) (t : J → ℝ) (it : Function.Injective t)
    (L : J → Set Pt) (cl : ∀ j, IsCompact (L j)) :
    ∃ z : Z, ∀ j, c z ∈ L j → ∀ n, h n z ≠ t j := by
  classical
  obtain ⟨s,cs,ns,ls⟩ := large_core c large
  have : PolishSpace s := cs.polishSpace
  have : Nonempty s := ns.to_subtype
  let K (r : ℝ) : Set Pt := if e : ∃ j, t j = r then L e.choose else ∅
  have ck (r : ℝ) : IsCompact (K r) := by
    unfold K
    split
    · exact cl _
    · exact isCompact_empty
  have eq (j : J) : K (t j) = L j := by
    have w : ∃ i, t i = t j := ⟨j,rfl⟩
    unfold K
    rw [dite_eq_left w,it w.choose_spec]
  let g : s → Pt := fun x => c x.val
  let f (i : ℕ) : s → ℝ := fun x => h i x.val
  let R (i : ℕ) := interior (distinguish g (f i) K)
  obtain ⟨F,hF⟩ := Splitting.pairs R (fun _ => isOpen_interior)
    (fun i => dense_distinguish g (cc.comp continuous_subtype_val) ls (f i)
      ((ch i).comp continuous_subtype_val) K ck)
  by_contra! bad
  choose j mem n hit using fun x => bad (F x).val
  have inj : Function.Injective (fun x => (j x,n x)) := by
    intro x y e
    have ej : j x = j y := congrArg Prod.fst e
    have en : n x = n y := congrArg Prod.snd e
    by_contra ne
    have rel : g (F x) ∈ K (f (n x) (F x)) → f (n x) (F x) ≠ f (n x) (F y) :=
      interior_subset (hF x y ne (n x))
    have fx : f (n x) (F x) = t (j x) := hit x
    apply rel
    · rw [fx,eq]
      exact mem x
    · rw [fx,ej,en]
      exact (hit y).symm
  have le := Cardinal.mk_le_of_injective inj
  rw [Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_prod,Cardinal.mk_nat,
    Cardinal.lift_id,Cardinal.lift_id,Cardinal.lift_id,Cardinal.two_power_aleph0] at le
  exact not_lt_of_ge le (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum small
    Cardinal.aleph0_lt_continuum)

end M0356