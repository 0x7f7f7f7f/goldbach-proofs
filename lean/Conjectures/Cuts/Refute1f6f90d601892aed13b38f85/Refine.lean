import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Dimension

/-
SPDX-License-Identifier: Apache-2.0
Turn a clopen basis and a countable network into disjoint finite refinements.
-/

namespace M0356
open Set TopologicalSpace
open Ishiki.M1M3 CountableTopologyNetworks CompactTestNetworks

private theorem disjoint_pieces {X : Type} [TopologicalSpace X] {I : Type} [Countable I]
    (V : I → Set X) (vc : ∀ i, IsClopen (V i)) (cover : ∀ x, ∃ i, x ∈ V i) :
    ∃ W : I → Set X, (∀ i, IsOpen (W i)) ∧ (∀ i, W i ⊆ V i) ∧
      (∀ x, ∃ i, x ∈ W i) ∧ ∀ i j x, x ∈ W i → x ∈ W j → i = j := by
  classical
  obtain ⟨c, ic⟩ := Countable.exists_injective_nat I
  let B (i : I) := {j | c j < c i}
  let W (i : I) := V i \ ⋃ j ∈ B i, V j
  refine ⟨W, ?_, fun _ => sdiff_subset, ?_, ?_⟩
  · intro i
    have fin : (B i).Finite := (finite_lt_nat (c i)).preimage ic.injOn
    exact (vc i).isOpen.sdiff (fin.isClosed_biUnion (fun j _ => (vc j).isClosed))
  · intro x
    have ex : ∃ n, ∃ i, c i = n ∧ x ∈ V i := by
      obtain ⟨i, hi⟩ := cover x
      exact ⟨_, i, rfl, hi⟩
    obtain ⟨i, ci, hi⟩ := Nat.find_spec ex
    refine ⟨i, hi, ?_⟩
    intro h
    obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
    have le : Nat.find ex ≤ c j := Nat.find_min' ex ⟨j,rfl,hxj⟩
    exact (not_lt_of_ge (ci ▸ le : c i ≤ c j)) hj
  · intro i j x hi hj
    apply ic
    exact le_antisymm
      (le_of_not_gt (fun h => hi.2 (mem_iUnion₂.mpr ⟨j,h,hj.1⟩)))
      (le_of_not_gt (fun h => hj.2 (mem_iUnion₂.mpr ⟨i,h,hi.1⟩)))

theorem dim_of_network {X : Type} [TopologicalSpace X] (N : Network X)
    (base : ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U) :
    DimBound X 0 := by
  classical
  intro F ff op cov
  have w (x : (univ : Set X)) : ∃ V : Set X, IsClopen V ∧ x.val ∈ V ∧
      ∃ U : F, V ⊆ U.val := by
    obtain ⟨U,fu,xu⟩ := mem_sUnion.mp (show x.val ∈ ⋃₀ F by rw [cov]; trivial)
    obtain ⟨V,cl,xv,sub⟩ := base U (op U fu) x.val xu
    exact ⟨V, cl, xv, ⟨U,fu⟩, sub⟩
  choose V cl mem U sub using w
  obtain ⟨S,countS,cs⟩ := subcover N univ V (fun x => (cl x).isOpen) mem
  have : Countable S := countS.to_subtype
  have : Finite F := ff.to_subtype
  have covS (x : X) : ∃ i : S, x ∈ V i.val := by
    obtain ⟨i,hi,h⟩ := cs ⟨x,trivial⟩
    exact ⟨⟨i,hi⟩,h⟩
  obtain ⟨W,ow,ws,cw,dw⟩ := disjoint_pieces (fun i : S => V i.val)
    (fun i => cl i.val) covS
  let T (u : F) := ⋃ i : S, ⋃ (_ : U i.val = u), W i
  refine ⟨range T, finite_range _, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u,rfl⟩
    exact isOpen_iUnion fun i => isOpen_iUnion fun _ => ow i
  · apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi⟩ := cw x
    exact mem_sUnion.mpr ⟨T (U i.val),mem_range_self _,mem_iUnion₂.mpr ⟨i,rfl,hi⟩⟩
  · rintro _ ⟨u,rfl⟩
    refine ⟨u.val,u.property,?_⟩
    intro x hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hx
    exact hi ▸ sub i.val (ws i h)
  · intro x
    rw [show ((↑(0+1 : ℕ)) : ℕ∞) = 1 from by simp, encard_le_one_iff_subsingleton]
    rintro _ ⟨⟨u,rfl⟩,hu⟩ _ ⟨⟨v,rfl⟩,hv⟩
    obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp hu
    obtain ⟨j,hj,xj⟩ := mem_iUnion₂.mp hv
    obtain rfl := dw i j x xi xj
    exact congrArg T (hi.symm.trans hj)

theorem Palette.dim (A : Palette) : DimBound A.space 0 := by
  obtain ⟨N⟩ := compact_open_network (Y := Pt) (E := ℝ)
  exact dim_of_network (restrict N A.space) A.clopen_base

end M0356