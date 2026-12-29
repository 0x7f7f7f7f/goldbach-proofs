import Conjectures.Cuts.Refute1f6f90d601892aed13b38f85.Chains

/-
SPDX-License-Identifier: Apache-2.0
A final state with no further losses inside a given member. Its membership
test on all allowed updates is determined by the countable loss relation.
-/

namespace M0356.Layer
open Set PiNat

variable {A : Palette} (B : Layer A)

structure Terminal (p : Pt) (V : Set A.space) (u : Step) (m : ℕ) : Prop where
  start : u.element A ∈ V
  low : ∀ f ∈ V, f.val p < 1
  rule : ∀ v, Lift p m u v → (v.element A ∈ V ↔ ¬ B.loss u v)

theorem terminal_of_member {p : Pt} (good : p ∉ B.infiniteLoss)
    (off : p ∉ B.excluded) (V : Set A.space) (hV : V ∈ B.sets)
    (zero : Step.start.element A ∈ V) (low : ∀ f ∈ V, f.val p < 1) :
    ∃ u m, B.Terminal p V u m := by
  classical
  by_contra none
  let S := {u : Step // u.element A ∈ V} × ℕ
  have out (s : S) : ∃ t : S, B.link p s.1.val t.1.val s.2 t.2 := by
    have advance : ∃ v, Lift p s.2 s.1.val v ∧ v.element A ∈ V ∧ B.loss s.1.val v := by
      by_contra! stop
      apply none
      refine ⟨s.1.val,s.2,s.1.property,low,?_⟩
      intro v lift
      exact ⟨stop v lift,fun nl => by
        by_contra nv
        exact nl ⟨V,hV,s.1.property,nv⟩⟩
    obtain ⟨v,l,hv,drop⟩ := advance
    have miss : p ∉ B.test s.1.val v :=
      fun h => off (mem_iUnion₂.mpr ⟨s.1.val,v,h⟩)
    obtain ⟨k,hk⟩ := exists_disjoint_cylinder (B.compact_test _ _).isClosed miss
    exact ⟨(⟨v,hv⟩,max (s.2+1) k),lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      l,drop,hk.mono_right (cylinder_anti p (le_max_right _ _))⟩
  choose nextS prop using out
  let path : ℕ → S := Nat.rec (motive := fun _ => S) (⟨Step.start,zero⟩,0)
    (fun _ s => nextS s)
  exact good ⟨fun n => (path n).1.val, fun n => (path n).2, fun n => prop (path n)⟩

end M0356.Layer