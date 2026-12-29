import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Zones

namespace CyclePartitionProof

/-!
# Routing across disjoint pieces

Restrict the demands to each piece separately. The lifting step may use
a group with requests in several pieces, which still has disjoint interiors.
-/

open Finset SimpleGraph

namespace EGScale.Routing.Zone
open PrefixSelection.Routing

variable {V I T A : Type*} [DecidableEq V] [Fintype I] [DecidableEq I]
  [DecidableEq T] [DecidableEq A] {G : SimpleGraph V} {k z b : ℕ}

private lemma on_subtype {P : I → Prop} [DecidablePred P]
    (g : I → Prop) [DecidablePred g] :
    (univ.filter fun i : Subtype P => g i.val).card ≤ (univ.filter g).card := by
  let S := univ.filter fun i : Subtype P => g i.val
  have sub : S.image Subtype.val ⊆ univ.filter g := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  simpa only [card_image_of_injective _ Subtype.val_injective] using card_le_card sub

theorem joint (Z : A → Zone G k z b)
    (sep : Pairwise fun i j => Disjoint (Z i).pts (Z j).pts)
    (q : I → Demand V T) (own : ∀ i, ∃ t, (Z t).owns (q i))
    (load : ∀ v, hits q univ v ≤ k)
    (avoid : ∀ i, (q i).avoid.card ≤ z)
    (teams : ∀ i, (univ.filter fun j => (q i).team = (q j).team).card ≤ b) :
    ∃ (Q : Paths G q) (S : A → Finset (Sym2 V)), Delivered q Q ∧
      (∀ t, (Z t).Certificate (S t)) ∧ ∀ e, e ∈ edges univ Q ↔ ∃ t, e ∈ S t := by
  choose owner ho using own
  let J (t) := {i // owner i = t}
  let part (t) : J t → Demand V T := fun i => q i.val
  have one (t : A) := (Z t).local_pack (part t)
    (fun i => by change (Z t).owns (q i.val); exact Eq.mp (congrArg (fun s => (Z s).owns (q i.val)) i.property) (ho i.val))
    (fun v => (on_subtype (P := fun i => owner i = t)
      (fun i => v = (q i).src ∨ v = (q i).dst)).trans (load v))
    (fun i => avoid i.val)
    (fun i => (on_subtype (P := fun i => owner i = t)
      (fun j => (q i.val).team = (q j).team)).trans (teams i.val))
  choose P hp cert within using one
  let Q : Paths G q := fun i => P (owner i) ⟨i,rfl⟩
  have at_piece (t) (i : J t) : Q i.val = P t i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have disj (i j) (h : owner i ≠ owner j) (v) (hi : v ∈ (Q i).support)
      (hj : v ∈ (Q j).support) : False :=
    Finset.disjoint_left.mp (sep h)
      (within _ ⟨i,rfl⟩ v hi) (within _ ⟨j,rfl⟩ v hj)
  refine ⟨Q,fun t => edges univ (P t),⟨fun i => (hp _).path ⟨i,rfl⟩,
    fun i => (hp _).length ⟨i,rfl⟩,fun i => (hp _).avoid ⟨i,rfl⟩,?_,?_⟩,cert,?_⟩
  · intro i j hij
    by_cases h : owner i = owner j
    · have he : Q i = P (owner j) ⟨i,h⟩ := at_piece (owner j) ⟨i,h⟩
      rw [he]
      exact (hp (owner j)).apart (show (⟨i,h⟩ : J (owner j)) ≠ ⟨j,rfl⟩ from
        fun e => hij (congrArg Subtype.val e))
    · apply Finset.disjoint_left.mpr
      intro e hi hj
      induction e using Sym2.ind with
      | _ u v =>
        exact disj i j h u
          (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨_,mem_used.mp hi,by simp⟩))
          (Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨_,mem_used.mp hj,by simp⟩))
  · intro i j hij ht
    by_cases h : owner i = owner j
    · have he : Q i = P (owner j) ⟨i,h⟩ := at_piece (owner j) ⟨i,h⟩
      rw [he]
      exact (hp (owner j)).team ⟨i,h⟩ ⟨j,rfl⟩ (fun e => hij (congrArg Subtype.val e)) ht
    · exact Finset.disjoint_left.mpr fun v hi hj =>
        disj i j h v (mem_inside.mp hi).2.2 (mem_inside.mp hj).2.2
  · intro e
    constructor
    · intro h
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact ⟨owner i,mem_biUnion.mpr ⟨⟨i,rfl⟩,mem_univ _,hi⟩⟩
    · rintro ⟨t,h⟩
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨i.val,mem_univ _,by rw [at_piece t i]; exact hi⟩

end EGScale.Routing.Zone

end CyclePartitionProof
