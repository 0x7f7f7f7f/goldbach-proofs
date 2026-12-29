import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Requests

/-
SPDX-License-Identifier: Apache-2.0
Diagonal construction of restrictions on function values.

The indexing by the initial ordinal uses the same method as the proof of
LL478.labeled_choice in the Goldbach community's BookProblem478 (8a77a6512d).
Here each step must also protect every reading of earlier test functions.
-/

namespace M0356.Diagonal
open Set TopologicalSpace
open scoped Cardinal

theorem answers :
    ∃ d : Req → Answer, (∀ r, Fits r (d r)) ∧ ∀ r s, Compatible r (d r) s (d s) := by
  classical
  let o := (Cardinal.mk Req).ord
  let J := o.ToType
  have hJ : #J = #Req := Cardinal.mk_ord_toType _
  let e : J ≃ Req := (Cardinal.eq.mp hJ).some
  have small (j : J) : #(Iio j) < 𝔠 := by
    have hh : (#J).ord = Ordinal.type (fun x y : J => x < y) := by
      rw [hJ]
      exact (Ordinal.type_toType o).symm
    exact (Cardinal.mk_Iio_lt j hh).trans_le (hJ ▸ req_card)
  let nextA (j : J) (p : ∀ i : J, i < j → Answer) :=
    (choose_answer (small j) (fun i => e i.val) (fun i => p i.val i.property) (e j)).choose
  let g : J → Answer := wellFounded_lt.fix nextA
  have eqn (j : J) : g j = nextA j (fun i _ => g i) :=
    wellFounded_lt.fix_eq nextA j
  have hg (j : J) : Fits (e j) (g j) ∧
      (∀ i : Iio j, (g j).mark ≠ (g i.val).mark) ∧
      (∀ i : Iio j, Compatible (e i.val) (g i.val) (e j) (g j)) ∧
      (Function.Injective (fun i : Iio j => (g i.val).mark) →
        ∀ i : Iio j, Compatible (e j) (g j) (e i.val) (g i.val)) := by
    rw [eqn j]
    exact (choose_answer (small j) (fun i => e i.val) (fun i => g i.val) (e j)).choose_spec
  have inj : Function.Injective (fun i => (g i).mark) := by
    intro i j h
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((hg j).2.1 ⟨i,lt⟩ h.symm).elim
    · exact eq
    · exact ((hg i).2.1 ⟨j,gt⟩ h).elim
  have pairs (i j : J) : Compatible (e i) (g i) (e j) (g j) := by
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (hg j).2.2.1 ⟨i,lt⟩
    · subst j
      exact fun _ => (hg i).1.2.2
    · exact (hg i).2.2.2 (inj.comp Subtype.val_injective) ⟨j,gt⟩
  refine ⟨fun r => g (e.symm r), ?_, ?_⟩
  · intro r
    simpa only [Equiv.apply_symm_apply] using (hg (e.symm r)).1
  · intro r s
    simpa only [Equiv.apply_symm_apply] using pairs (e.symm r) (e.symm s)

private def trivialTest : Probe := ⟨fun x => (x,fun _ => 0),continuous_id.prodMk continuous_const⟩

private theorem trivial_large : ¬ Thin (range fun x => (trivialTest x).1) := by
  change ¬ Thin (range (@id Pt))
  rw [range_id]
  exact not_thin_univ

theorem palette_exists : Nonempty Palette := by
  classical
  obtain ⟨d,fit,pairs⟩ := answers
  let P (x : Pt) (t : ℝ) := ∀ r : Req, x ∈ box r.bound → t ≠ (d r).mark
  refine ⟨⟨P,?_,?_,?_⟩⟩
  · intro x q r _
    exact (fit r).2.1 q
  · intro K k a b ab
    obtain ⟨g,sg⟩ := contained_box K k
    let r : Req := ⟨trivialTest,trivial_large,g,a,b,ab⟩
    exact ⟨(d r).mark,(fit r).1,fun x hx hp => hp r (sg hx) rfl⟩
  · intro Z _ _ c cc big h ch
    have : Nonempty Z := by
      by_contra! hn
      exact big (thin_empty.mono (by rintro _ ⟨x,rfl⟩; exact (hn.false x).elim))
    obtain ⟨q,cq,sq⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
    let probe : Probe := ⟨fun x => (c (q x),fun n => h n (q x)),
      (cc.comp cq).prodMk (continuous_pi fun n => (ch n).comp cq)⟩
    have large : ¬ Thin (range fun x => (probe x).1) := by
      intro t
      apply big
      apply t.mono
      rintro _ ⟨z,rfl⟩
      obtain ⟨x,rfl⟩ := sq z
      exact ⟨x,rfl⟩
    let r : Req := ⟨probe,large,(fun _ => 0),0,1,zero_lt_one⟩
    exact ⟨q (d r).point,fun n s hs => pairs r s hs n⟩

end M0356.Diagonal