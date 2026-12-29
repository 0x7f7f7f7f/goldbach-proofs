import Conjectures.Cuts.Refute91d97b49daf27e1631af3bc3.Spaces
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Uniformity

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Yoshito Ishiki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoshito Ishiki
Adapted for version 4.36.0 with changes to imports, namespace and API spelling.
Source: https://github.com/DRMacIver/topology-by-example/blob/main/lean/TopologyByExample/OpenProblems/Resolved/CompactOpenFunctions/Networks.lean
-/

namespace SplitGraph.Net

open Set Topology TopologicalSpace

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A countable family refining all open neighbourhoods pointwise. -/
structure Network (X : Type*) [TopologicalSpace X] where
  /-- The sets of the network. -/
  sets : Set (Set X)
  countable : sets.Countable
  refine : ∀ {U : Set X}, IsOpen U → ∀ x ∈ U, ∃ A ∈ sets, x ∈ A ∧ A ⊆ U

theorem of_basis (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    Nonempty (Network X) :=
  ⟨⟨countableBasis X, countable_countableBasis X,
    fun op _ hx => (isBasis_countableBasis X).exists_subset_of_mem_open hx op⟩⟩

/-- Pull the network back to a subspace. -/
def restrict (N : Network X) (A : Set X) : Network A where
  sets := (fun B : Set X => (Subtype.val : A → X) ⁻¹' B) '' N.sets
  countable := N.countable.image _
  refine := by
    intro U hu x hx
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨B, hB, xb, bv⟩ := N.refine hV x.val hx
    exact ⟨_, ⟨B, hB, rfl⟩, xb, preimage_mono bv⟩

/-- Push a network forward along a continuous surjection. -/
def map (N : Network X) (q : X → Z) (cq : Continuous q) (onto : Function.Surjective q) :
    Network Z where
  sets := (fun B : Set X => q '' B) '' N.sets
  countable := N.countable.image _
  refine := by
    intro U hu z hz
    obtain ⟨x, rfl⟩ := onto z
    obtain ⟨B, hB, xb, bv⟩ := N.refine (hu.preimage cq) x hz
    exact ⟨_, ⟨B, hB, rfl⟩, mem_image_of_mem _ xb, image_subset_iff.mpr bv⟩

theorem separable (N : Network X) : SeparableSpace X := by
  classical
  let B := {A : N.sets // A.val.Nonempty}
  have : Countable N.sets := N.countable.to_subtype
  let s (i : B) : X := i.property.choose
  refine ⟨⟨range s, countable_range _, dense_iff_inter_open.mpr ?_⟩⟩
  intro U op hu
  obtain ⟨x, hx⟩ := hu
  obtain ⟨V, hV, xv, vu⟩ := N.refine op x hx
  let i : B := ⟨⟨V, hV⟩, x, xv⟩
  exact ⟨s i, vu i.property.choose_spec, mem_range_self i⟩

/-- Every family of neighborhoods indexed by a specified subspace has a
countable subfamily covering the subspace. -/
theorem subcover (N : Network X) (A : Set X) (V : A → Set X)
    (op : ∀ x, IsOpen (V x)) (mem : ∀ x : A, x.val ∈ V x) :
    ∃ S : Set A, S.Countable ∧ ∀ x : A, ∃ a ∈ S, x.val ∈ V a := by
  classical
  have : Countable N.sets := N.countable.to_subtype
  let B := {i : N.sets // ∃ a : A, i.val ⊆ V a}
  let s (i : B) : A := i.property.choose
  refine ⟨range s, countable_range _, fun x => ?_⟩
  obtain ⟨D, hD, xd, dv⟩ := N.refine (op x) x.val (mem x)
  let i : B := ⟨⟨D, hD⟩, x, dv⟩
  exact ⟨s i, mem_range_self i, i.property.choose_spec xd⟩

/-- On the inverse image of one metric layer, countably many opens of the
original space suffice to recognize the traces of all coordinate opens. -/
theorem layer_tests (N : Network X) (q : X → Z) (cq : Continuous q) (M : Set Z)
    [MetrizableSpace M] :
    ∃ D : Set (Set X), D.Countable ∧ (∀ W ∈ D, IsOpen W) ∧
      ∀ V : Set Z, IsOpen V → ∀ x, q x ∈ M → q x ∈ V →
        ∃ W ∈ D, x ∈ W ∧ ∀ y ∈ W, q y ∈ M → q y ∈ V := by
  classical
  let F := q ⁻¹' M
  let := TopologicalSpace.metrizableSpaceMetric M
  let h : F → M := fun x => ⟨q x.val, x.property⟩
  have ch : Continuous h := (cq.comp continuous_subtype_val).subtype_mk _
  let r : F → range h := rangeFactorization h
  have cr : Continuous r := ch.subtype_mk _
  let L := map (restrict N F) r cr Set.rangeFactorization_surjective
  have : SeparableSpace (range h) := separable L
  have test (B : countableBasis (range h)) : ∃ W : Set X, IsOpen W ∧
      (Subtype.val : F → X) ⁻¹' W = r ⁻¹' B.val :=
    isOpen_induced_iff.mp ((isOpen_of_mem_countableBasis B.property).preimage cr)
  choose W wo we using test
  refine ⟨range W, countable_range _, forall_mem_range.mpr wo, ?_⟩
  intro V vopen x xm xv
  let a : F := ⟨x, xm⟩
  let T : Set (range h) := (fun z : range h => z.val.val) ⁻¹' V
  have ot : IsOpen T := vopen.preimage (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨B, hB, ab, bt⟩ := (isBasis_countableBasis (range h)).exists_subset_of_mem_open
    (show r a ∈ T from xv) ot
  let b : countableBasis (range h) := ⟨B, hB⟩
  have aw : a ∈ (Subtype.val : F → X) ⁻¹' W b := (we b).symm ▸ ab
  refine ⟨W b, mem_range_self b, aw, fun y yw ym => ?_⟩
  let v : F := ⟨y, ym⟩
  have vw : v ∈ (Subtype.val : F → X) ⁻¹' W b := yw
  rw [we b] at vw
  exact bt vw

end SplitGraph.Net

namespace SplitGraph
open Set Topology TopologicalSpace

theorem has_network : Nonempty (Net.Network Y) := by
  let h : ℝ × C(K, ℝ) → ℝ × (K → ℝ) := fun w => (w.1,w.2)
  have ch : Continuous h :=
    continuous_fst.prodMk (continuous_pi fun p => (continuous_eval_const p).comp continuous_snd)
  let A := {w | admissible (h w)}
  let lift : A → Y := fun a => ⟨h a.val,a.property⟩
  obtain ⟨N⟩ := Net.of_basis (ℝ × C(K, ℝ))
  have onto : Function.Surjective lift :=
    fun y => ⟨⟨(pos y,⟨read y,y.property.1⟩),y.property⟩,rfl⟩
  exact ⟨Net.map (Net.restrict N A) lift
    ((ch.comp continuous_subtype_val).subtype_mk _) onto⟩

end SplitGraph
