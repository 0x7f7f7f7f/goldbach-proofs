import Conjectures.Cuts.Refutededa36a62f2c235ebdaa4937.Core

/-
SPDX-License-Identifier: Apache-2.0
Discard earlier open sets from the corresponding closed cover, then group
the remainders by their labels. Only finitely many remainders need be
considered near any point.
-/

namespace SepDims359
open Set

variable {X I J : Type} [TopologicalSpace X]

def OrderTwo (C : I → Set X) : Prop :=
  ∀ i j k x, x ∈ C i → x ∈ C j → x ∈ C k → i = j ∨ i = k ∨ j = k

theorem regroup [Countable I] (U : J → Set X) (label : I → J)
    (R C : I → Set X) (op : ∀ i, IsOpen (R i)) (cl : ∀ i, IsClosed (C i))
    (cov : ∀ x, ∃ i, x ∈ R i) (sub : ∀ i, R i ⊆ C i)
    (fit : ∀ i, C i ⊆ U (label i))
    (edge : ∀ i j x, x ∈ C i → x ∉ R i → x ∈ C j → x ∉ R j → i = j) :
    ∃ H : J → Set X, (∀ u, IsClosed (H u)) ∧ (∀ x, ∃ u, x ∈ H u) ∧
      (∀ u, H u ⊆ U u) ∧ OrderTwo H := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let G (i : I) := C i \ ⋃ j, ⋃ _ : f j < f i, R j
  have gcl (i) : IsClosed (G i) :=
    (cl i).sdiff (isOpen_iUnion fun j => isOpen_iUnion fun _ => op j)
  have le {x : X} {i j : I} (gi : x ∈ G i) (rj : x ∈ R j) : f i ≤ f j :=
    le_of_not_gt (fun lt => gi.2 (mem_iUnion₂.mpr ⟨j,lt,rj⟩))
  have order : OrderTwo G := by
    intro i j k x hi hj hk
    have inner {u v} (gu : x ∈ G u) (gv : x ∈ G v) (ru : x ∈ R u) (rv : x ∈ R v) :
        u = v := hf (le_antisymm (le gu rv) (le gv ru))
    by_cases ri : x ∈ R i
    · by_cases rj : x ∈ R j
      · exact Or.inl (inner hi hj ri rj)
      by_cases rk : x ∈ R k
      · exact Or.inr (Or.inl (inner hi hk ri rk))
      exact Or.inr (Or.inr (edge j k x hj.1 rj hk.1 rk))
    · by_cases rj : x ∈ R j
      · by_cases rk : x ∈ R k
        · exact Or.inr (Or.inr (inner hj hk rj rk))
        exact Or.inr (Or.inl (edge i k x hi.1 ri hk.1 rk))
      exact Or.inl (edge i j x hi.1 ri hj.1 rj)
  let H (u : J) := ⋃ i, ⋃ _ : label i = u, G i
  refine ⟨H,?_,?_,?_,?_⟩
  · intro u
    apply isOpen_compl_iff.mp
    refine isOpen_iff_forall_mem_open.mpr ?_
    intro x hx
    obtain ⟨k,hk⟩ := cov x
    let A := {i | f i ≤ f k ∧ label i = u}
    have fa : A.Finite :=
      ((finite_Iic (f k)).preimage hf.injOn).subset (fun _ h => h.1)
    let F := ⋃ i ∈ A, G i
    have fc : IsClosed F := fa.isClosed_biUnion fun i _ => gcl i
    refine ⟨R k \ F,?_,(op k).sdiff fc,hk,?_⟩
    · intro y hy mem
      obtain ⟨i,lab,gi⟩ := mem_iUnion₂.mp mem
      exact hy.2 (mem_iUnion₂.mpr ⟨i,⟨le gi hy.1,lab⟩,gi⟩)
    · intro mem
      obtain ⟨i,hi,gi⟩ := mem_iUnion₂.mp mem
      exact hx (mem_iUnion₂.mpr ⟨i,hi.2,gi⟩)
  · intro x
    obtain ⟨k,hk⟩ := cov x
    have ex : ∃ n, ∃ i, f i = n ∧ x ∈ R i := ⟨f k,k,rfl,hk⟩
    obtain ⟨i,fi,ri⟩ := Nat.find_spec ex
    refine ⟨label i,mem_iUnion₂.mpr ⟨i,rfl,sub i ri,?_⟩⟩
    intro earlier
    obtain ⟨j,lt,rj⟩ := mem_iUnion₂.mp earlier
    exact (not_lt_of_ge (fi.le.trans (Nat.find_min' ex ⟨j,rfl,rj⟩))) lt
  · intro u x hx
    obtain ⟨i,rfl,gi⟩ := mem_iUnion₂.mp hx
    exact fit i gi.1
  · intro u v w x hu hv hw
    obtain ⟨i,rfl,gi⟩ := mem_iUnion₂.mp hu
    obtain ⟨j,rfl,gj⟩ := mem_iUnion₂.mp hv
    obtain ⟨k,rfl,gk⟩ := mem_iUnion₂.mp hw
    rcases order i j k x gi gj gk with e | e | e
    · exact Or.inl (congrArg label e)
    · exact Or.inr (Or.inl (congrArg label e))
    · exact Or.inr (Or.inr (congrArg label e))

end SepDims359
