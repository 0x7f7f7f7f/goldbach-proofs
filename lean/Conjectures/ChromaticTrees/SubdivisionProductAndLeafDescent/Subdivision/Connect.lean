import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Tail

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts
namespace Layout
variable {G H A B J : Model} {k : ℕ}

def connect (a : Layout k G A) (c : Layout k H B) (t : Tail k B J) :
    Layout k (graft G H) (graft A J) where
  old
    | .inl v => left A J (a.old v)
    | .inr w => right A J (t.embed (c.old w))
  point
    | none,0 => left A J A.root
    | none,i+1 => right A J (t.pos i)
    | some (.inl e),i => left A J (a.point e i)
    | some (.inr e),i => right A J (t.embed (c.point e i))
  root := congrArg (left A J) a.root
  start := by
    rintro (_|e|e)
    · exact congrArg (left A J) a.root.symm
    · exact congrArg (left A J) (a.start e)
    exact congrArg (fun v => right A J (t.embed v)) (c.start e)
  finish := by
    rintro (_|e|e)
    · exact congrArg (right A J) (t.finish.trans (congrArg t.embed c.root.symm))
    · exact congrArg (left A J) (a.finish e)
    exact congrArg (fun v => right A J (t.embed v)) (c.finish e)
  onto := by
    rintro (v|v)
    · rcases a.onto v with ⟨u,rfl⟩|⟨e,i,hp,hi,rfl⟩
      · exact .inl ⟨.inl u,rfl⟩
      exact .inr ⟨some (.inl e),i,hp,hi,rfl⟩
    rcases t.onto v with ⟨u,rfl⟩|⟨i,hi,rfl⟩
    · rcases c.onto u with ⟨w,rfl⟩|⟨e,i,hp,hi,rfl⟩
      · exact .inl ⟨.inr w,rfl⟩
      exact .inr ⟨some (.inr e),i,hp,hi,rfl⟩
    exact .inr ⟨none,i+1,by omega,by omega,rfl⟩
  advance := by
    rintro (_|e|e) i hi
    · cases i with
      | zero => exact ⟨none,by simp [edge,graft,left,right,t.start]⟩
      | succ i =>
        obtain ⟨j,hj⟩ := t.advance i (by omega)
        exact ⟨some (.inr j),congrArg (Sym2.map (right A J)) hj⟩
    · obtain ⟨j,hj⟩ := a.advance e i hi
      exact ⟨some (.inl j),congrArg (Sym2.map (left A J)) hj⟩
    obtain ⟨j,hj⟩ := c.advance e i hi
    obtain ⟨q,hq⟩ := t.inherited j
    rw [hj] at hq
    exact ⟨some (.inr q),congrArg (Sym2.map (right A J)) hq⟩
  exhaust := by
    rintro (_|j|j)
    · exact ⟨none,0,by omega,by simp [edge,graft,left,right,t.start]⟩
    · obtain ⟨e,i,hi,he⟩ := a.exhaust j
      exact ⟨some (.inl e),i,hi,congrArg (Sym2.map (left A J)) he⟩
    rcases t.exhaust j with ⟨q,hq⟩|⟨i,hi,h⟩
    · obtain ⟨e,i,hi,he⟩ := c.exhaust q
      rw [he] at hq
      exact ⟨some (.inr e),i,hi,congrArg (Sym2.map (right A J)) hq⟩
    exact ⟨none,i+1,by omega,congrArg (Sym2.map (right A J)) h⟩

theorem realize {x : RTree} (h : Realizes G x) (k : ℕ) :
    ∃ A, Realizes A (stretch (k+1) x) ∧ Nonempty (Layout k G A) := by
  induction h with
  | single =>
    refine ⟨leaf,?_,⟨trivial k⟩⟩
    change Realizes leaf (stretch (k+1) tip)
    rw [stretch_tip]
    exact .single
  | @attach G H s y hg hh ih jh =>
    obtain ⟨A,ha,⟨a⟩⟩ := ih
    obtain ⟨B,hb,⟨c⟩⟩ := jh
    obtain ⟨J,hj,⟨t⟩⟩ := Tail.realize hb k
    refine ⟨graft A J,?_,⟨a.connect c t⟩⟩
    have he : node (y ::ₘ s) = branch (node s) y := by rw [branch,children_node]
    rw [he,stretch_branch]
    exact ha.graftR hj

end Layout

end StanleyRed.Subdivision
