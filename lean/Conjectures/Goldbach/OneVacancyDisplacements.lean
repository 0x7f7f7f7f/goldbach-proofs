import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

section
open Finset

namespace RookPath

variable {α : Type*}

def Place (S : Finset α) (d f : α → ℕ) : Prop :=
  Set.InjOn f ↑S ∧ Set.InjOn (fun i => f i + d i) ↑S ∧
    ∀ i ∈ S, f i + d i ≤ S.card

theorem one_hole (S : Finset α) (f : α → ℕ) (hi : Set.InjOn f ↑S)
    (hb : ∀ i ∈ S, f i ≤ S.card) :
    ∃ a ≤ S.card, a + ∑ i ∈ S, f i = ∑ x ∈ range (S.card+1), x := by
  have hs : S.image f ⊆ range (S.card+1) :=
    image_subset_iff.mpr (fun x hx => mem_range.mpr (Nat.lt_succ_of_le (hb x hx)))
  have hc := card_sdiff_add_card_eq_card hs
  rw [card_range,card_image_of_injOn hi] at hc
  obtain ⟨a,he⟩ := card_eq_one.mp (show (range (S.card+1) \ S.image f).card = 1 by omega)
  have ha := sdiff_subset (t := S.image f) (s := range (S.card+1))
  rw [he] at ha
  refine ⟨a,Nat.le_of_lt_succ (mem_range.mp (ha (mem_singleton_self a))),?_⟩
  have h := sum_sdiff (f := fun x => x) hs
  rwa [he,sum_singleton,sum_image hi] at h

theorem necessary {S : Finset α} {d f : α → ℕ} (h : Place S d f) :
    ∑ i ∈ S, d i ≤ S.card := by
  obtain ⟨a,ha,he⟩ := one_hole S f h.1 (fun i hi => by have := h.2.2 i hi; omega)
  obtain ⟨b,_,he'⟩ := one_hole S _ h.2.1 h.2.2
  rw [sum_add_distrib] at he'
  omega

theorem build (S : Finset α) (d : α → ℕ) (hd : ∀ i ∈ S, d i ≠ 0) :
    ∃ f : α → ℕ, Set.InjOn f ↑S ∧ Set.InjOn (fun i => f i + d i) ↑S ∧
      ∀ i ∈ S, f i < ∑ x ∈ S, d x ∧ f i + d i ≤ ∑ x ∈ S, d x ∧
        (f i + d i = ∑ x ∈ S, d x ∨ f i + d i ∈ S.image f) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    have hp := hd a (mem_insert_self _ _)
    obtain ⟨f,hf,hg,hb⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi))
    let D := ∑ i ∈ S, d i
    let g := Function.update f a D
    have eq (i) (hi : i ∈ S) : g i = f i :=
      Function.update_of_ne (show i ≠ a from fun h => ha (h ▸ hi)) _ _
    have e : g a = D := Function.update_self _ _ _
    refine ⟨g,?_,?_,?_⟩
    · rw [coe_insert,Set.injOn_insert (show a ∉ (S : Set α) from ha)]
      constructor
      · intro i hi j hj h
        rw [eq i hi,eq j hj] at h
        exact hf hi hj h
      · rintro ⟨i,hi,he⟩
        rw [eq i hi,e] at he
        exact (hb i hi).1.ne he
    · rw [coe_insert,Set.injOn_insert (show a ∉ (S : Set α) from ha)]
      constructor
      · intro i hi j hj h
        simp only [eq i hi,eq j hj] at h
        exact hg hi hj h
      · rintro ⟨i,hi,he⟩
        simp only [eq i hi,e] at he
        have h : f i + d i ≤ D := (hb i hi).2.1
        omega
    · intro i hi
      rw [sum_insert ha]
      rcases mem_insert.mp hi with rfl|hi
      · rw [e]
        unfold D
        exact ⟨by omega,by omega,Or.inl (by omega)⟩
      · rw [eq i hi]
        obtain ⟨h₁,h₂,h₃⟩ := hb i hi
        refine ⟨by omega, by omega,Or.inr ?_⟩
        rcases h₃ with he|hin
        · exact mem_image.mpr ⟨a,mem_insert_self _ _,e.trans he.symm⟩
        obtain ⟨j,hj,hj'⟩ := mem_image.mp hin
        exact mem_image.mpr ⟨j,mem_insert_of_mem hj,(eq j hj).trans hj'⟩

theorem reserve (P Z : Finset α) (f : α → ℕ) (D k : ℕ)
    (hc : P.card + Z.card = k) :
    ∃ r : α → ℕ, Set.InjOn r ↑Z ∧
      ∀ i ∈ Z, r i ≤ k ∧ r i ∉ insert D (P.image f) := by
  classical
  let T := insert D (P.image f)
  let U := range (k+1) \ T
  have ht : T.card ≤ P.card+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have hu : Z.card ≤ U.card := by
    have hi : (#(T ∩ range (k+1))) ≤ T.card := card_le_card inter_subset_left
    unfold U
    rw [card_sdiff,card_range]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (↥Z) ≤ Fintype.card (↥U) by simpa using hu)
  let r : α → ℕ := fun i => if h : i ∈ Z then e ⟨i,h⟩ else 0
  have eq (i) (hi : i ∈ Z) : r i = (e ⟨i,hi⟩).val := by simp [r,hi]
  refine ⟨r,?_,?_⟩
  · intro i hi j hj he
    rw [eq i hi,eq j hj] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  intro i hi
  rw [eq i hi]
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp (e ⟨i,hi⟩).property
  exact ⟨Nat.le_of_lt_succ (mem_range.mp h₁),h₂⟩

theorem combine {S P Z : Finset α} {g f r : α → ℕ} (T : Finset ℕ)
    (hs : ∀ i ∈ S, i ∈ P ∨ i ∈ Z)
    (pf : Set.InjOn f ↑P) (zr : Set.InjOn r ↑Z)
    (hp : ∀ i ∈ P, g i = f i ∧ f i ∈ T)
    (hz : ∀ i ∈ Z, g i = r i ∧ r i ∉ T) :
    Set.InjOn g ↑S := by
  intro i hi j hj he
  rcases hs i hi with hi|hi <;> rcases hs j hj with hj|hj
  · exact pf hi hj ((hp i hi).1.symm.trans (he.trans (hp j hj).1))
  · exact False.elim ((hz j hj).2 (((hp i hi).1.symm.trans (he.trans (hz j hj).1)) ▸ (hp i hi).2))
  · exact False.elim ((hz i hi).2 (((hp j hj).1.symm.trans (he.symm.trans (hz i hi).1)) ▸
      (hp j hj).2))
  · exact zr hi hj ((hz i hi).1.symm.trans (he.trans (hz j hj).1))

theorem place_iff (S : Finset α) (d : α → ℕ) :
    (∃ f, Place S d f) ↔ ∑ i ∈ S, d i ≤ S.card := by
  classical
  refine ⟨fun ⟨_,h⟩ => necessary h, ?_⟩
  intro hsum
  let P := S.filter (fun i => d i ≠ 0)
  let Z := S.filter (fun i => ¬ d i ≠ 0)
  have hs (i) (hi : i ∈ S) : i ∈ P ∨ i ∈ Z := by
    by_cases h : d i ≠ 0
    · exact Or.inl (mem_filter.mpr ⟨hi,h⟩)
    · exact Or.inr (mem_filter.mpr ⟨hi,h⟩)
  let D := ∑ i ∈ P, d i
  have hd : D ≤ S.card := by
    unfold D P
    rwa [sum_filter_ne_zero]
  obtain ⟨f,hf,hg,hb⟩ := build P d (fun _ hi => (mem_filter.mp hi).2)
  obtain ⟨r,hr,hh⟩ := reserve P Z f D S.card (card_filter_add_card_filter_not _)
  let T := insert D (P.image f)
  let g := fun i => if d i = 0 then r i else f i
  have pn (i) (hi : i ∈ P) : d i ≠ 0 := (mem_filter.mp hi).2
  have zn (i) (hi : i ∈ Z) : d i = 0 := not_not.mp (mem_filter.mp hi).2
  refine ⟨g,combine T hs hf hr ?_ ?_,combine T hs hg hr ?_ ?_,?_⟩
  · intro i hi
    exact ⟨by simp [g,pn _ hi],mem_insert_of_mem (mem_image_of_mem _ hi)⟩
  · intro i hi
    exact ⟨by simp [g,zn _ hi],(hh _ hi).2⟩
  · intro i hi
    exact ⟨by simp [g,pn _ hi],mem_insert.mpr (hb i hi).2.2⟩
  · intro i hi
    exact ⟨by simp [g,zn _ hi],(hh _ hi).2⟩
  · intro i hi
    rcases hs i hi with hi|hi
    · simpa [g,pn _ hi] using (hb i hi).2.1.trans hd
    · simpa [g,zn _ hi] using (hh i hi).1

end RookPath
end

theorem Conjectures.Goldbach.OneVacancyDisplacements :
  (by
  classical
  exact ∀ (ι : Type) (S : Finset ι) (d : ι → ℕ),
    (∃ f : ι → ℕ, Set.InjOn f ↑S ∧ Set.InjOn (fun i => f i + d i) ↑S ∧
      ∀ i ∈ S, f i + d i ≤ S.card) ↔ ∑ i ∈ S, d i ≤ S.card) := by
  intro ι S d
  exact RookPath.place_iff S d
