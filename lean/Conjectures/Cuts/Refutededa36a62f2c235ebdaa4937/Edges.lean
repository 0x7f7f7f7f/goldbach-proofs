import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Sensors
import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Thin

/-
SPDX-License-Identifier: Apache-2.0
Assign a dense set of irrational endpoints to each member of a countable
family. The coordinate restrictions make different endpoint sets incompatible.
-/

namespace SepDims359
open Set

variable {D : Coloring}

def Edge (S : Set Pt) (A : Set ℝ) (x : D.space) : Prop :=
  ∃ t ∈ A, t = x.val.1 ∨ ∃ p ∈ S, t = x.val.2 p

private theorem unique_edge {S : Set Pt} {A B : Set ℝ}
    (ha : ∀ t ∈ A, S ⊆ D.K t ∧ ∀ q : ℚ, (q : ℝ) ≠ t)
    (hb : ∀ t ∈ B, S ⊆ D.K t ∧ ∀ q : ℚ, (q : ℝ) ≠ t)
    {x : D.space} (ea : Edge S A x) (eb : Edge S B x) : ∃ t ∈ A, t ∈ B := by
  obtain ⟨a,aa,ax⟩ := ea
  obtain ⟨b,bb,bx⟩ := eb
  have irr {t : ℝ} (ht : ∀ q : ℚ, (q : ℝ) ≠ t) {p : Pt} (hp : t = x.val.2 p) :
      ¬ RationalAt x.val.2 p := by
    rintro ⟨q,hq⟩
    exact ht q (hq.trans hp.symm)
  have eq : a = b := by
    rcases ax with e|⟨p,ps,ep⟩ <;> rcases bx with f|⟨q,qs,eq⟩
    · exact e.trans f.symm
    · subst a
      exact (irr (hb _ bb).2 eq (x.property.2 q ((ha _ aa).1 qs))).elim
    · subst b
      exact (irr (ha _ aa).2 ep (x.property.2 p ((hb _ bb).1 ps))).elim
    · have pq : p = q := x.property.1 (irr (ha _ aa).2 ep) (irr (hb _ bb).2 eq)
      rw [ep,eq,pq]
  exact ⟨a,aa,eq.symm ▸ bb⟩

def footprint (J : Finset (Band D)) := ⋃ j : J, j.val.support

theorem thin_footprint (J : Finset (Band D)) : Thin (footprint J) :=
  thin_all_compacts _ (fun j : J => j.val.compact)

private theorem cut (J : Finset (Band D)) {S : Set Pt} (supp : footprint J ⊆ S)
    (A : Set ℝ) (dense : ∀ a b : ℝ, a < b → ∃ t ∈ A, t ∈ Ioo a b) :
    ∃ R C : Set D.space, IsOpen R ∧ IsClosed C ∧ Band.core J ⊆ R ∧ R ⊆ C ∧
      C ⊆ Band.hull J ∧ ∀ x ∈ C, x ∉ R → Edge S A x := by
  choose l la ll using fun j : Band D => dense _ _ j.ab
  choose u ua uu using fun j : Band D => dense _ _ j.cd
  let R := ⋂ j ∈ J, {x | j.read x ⊆ Ioo (l j) (u j)}
  let C := ⋂ j ∈ J, {x | j.read x ⊆ Icc (l j) (u j)}
  refine ⟨R,C,isOpen_biInter_finset (fun j _ => j.opened _ isOpen_Ioo),
    isClosed_iInter (fun j => isClosed_iInter (fun _ => j.closed _ isClosed_Icc)),?_,?_,?_,?_⟩
  · intro x hx
    refine mem_iInter₂.mpr fun j hj => ?_
    have h : j.read x ⊆ Ioo j.b j.c := mem_iInter₂.mp hx j hj
    exact h.trans (Ioo_subset_Ioo (ll j).2.le (uu j).1.le)
  · intro x hx
    exact mem_iInter₂.mpr fun j hj =>
      (show j.read x ⊆ _ from mem_iInter₂.mp hx j hj).trans Ioo_subset_Icc_self
  · intro x hx
    refine mem_iInter₂.mpr fun j hj => ?_
    have h : j.read x ⊆ Icc (l j) (u j) := mem_iInter₂.mp hx j hj
    exact h.trans (Icc_subset_Ioo (ll j).1 (uu j).2)
  · intro x hx hr
    by_contra ne
    apply hr
    refine mem_iInter₂.mpr fun j hj => ?_
    intro t ht
    have na : t ∉ A := by
      intro ta
      refine ne ⟨t,ta,?_⟩
      rcases j.source x t ht with e | ⟨p,hp,e⟩
      · exact Or.inl e
      · exact Or.inr ⟨p,supp (mem_iUnion.mpr ⟨⟨j,hj⟩,hp⟩),e⟩
    have h : j.read x ⊆ Icc (l j) (u j) := mem_iInter₂.mp hx j hj
    exact ⟨(h ht).1.lt_of_ne (fun e => na (e ▸ la j)),
      (h ht).2.lt_of_ne (fun e => na (e.symm ▸ ua j))⟩

theorem cuts {I : Type} [Countable I] (J : I → Finset (Band D)) :
    ∃ R C : I → Set D.space, (∀ i, IsOpen (R i)) ∧ (∀ i, IsClosed (C i)) ∧
    (∀ i, Band.core (J i) ⊆ R i) ∧ (∀ i, R i ⊆ C i) ∧ (∀ i, C i ⊆ Band.hull (J i)) ∧
      ∀ i j x, x ∈ C i → x ∉ R i → x ∈ C j → x ∉ R j → i = j := by
  let S := ⋃ i, footprint (J i)
  obtain ⟨T,dense,special,inj⟩ := D.rich S (thin_iUnion fun i => thin_footprint (J i))
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  choose R C op cl core sub hull edge using fun i =>
    cut (J i) (show footprint (J i) ⊆ S from subset_iUnion (fun k => footprint (J k)) i) _ (dense (f i))
  refine ⟨R,C,op,cl,core,sub,hull,?_⟩
  intro i j x hi ni hj nj
  obtain ⟨t,ti,tj⟩ := unique_edge (special (f i)) (special (f j))
    (edge i x hi ni) (edge j x hj nj)
  exact hf (inj _ _ t ti tj)

end SepDims359
