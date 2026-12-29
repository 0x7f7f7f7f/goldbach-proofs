import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Routes

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open Cuts

/-- Attach a bare chain of k edges above the root of a model. -/
structure Tail (k : ℕ) (B J : Model) where
  embed : B.V → J.V
  pos : ℕ → J.V
  start : pos 0 = J.root
  finish : pos k = embed B.root
  onto : ∀ v, (∃ u, v = embed u) ∨ ∃ i, i < k ∧ v = pos i
  inherited : ∀ e, ∃ j, edge J j = Sym2.map embed (edge B e)
  advance : ∀ i, i < k → ∃ j, edge J j = s(pos i,pos (i+1))
  exhaust : ∀ j, (∃ e, edge J j = Sym2.map embed (edge B e)) ∨
    ∃ i, i < k ∧ edge J j = s(pos i,pos (i+1))

namespace Tail

variable {k : ℕ} {B J : Model}

def empty (B : Model) : Tail 0 B B where
  embed := id
  pos := fun _ => B.root
  start := rfl
  finish := rfl
  onto := fun v => .inl ⟨v,rfl⟩
  inherited := fun e => ⟨e,rfl⟩
  advance := fun i hi => by omega
  exhaust := fun j => .inl ⟨j,rfl⟩

def extend (t : Tail k B J) : Tail (k+1) B (graft leaf J) where
  embed v := right leaf J (t.embed v)
  pos
    | 0 => (graft leaf J).root
    | i+1 => right leaf J (t.pos i)
  start := rfl
  finish := congrArg (right leaf J) t.finish
  onto := by
    rintro (u|v)
    · exact .inr ⟨0,by omega,by cases u; rfl⟩
    rcases t.onto v with ⟨w,rfl⟩|⟨i,hi,rfl⟩
    · exact .inl ⟨w,rfl⟩
    exact .inr ⟨i+1,by omega,rfl⟩
  inherited := by
    intro e
    obtain ⟨j,hj⟩ := t.inherited e
    exact ⟨some (.inr j),congrArg (Sym2.map (right leaf J)) hj⟩
  advance := by
    rintro (_|i) hi
    · exact ⟨none,by simp [edge,graft,t.start,right,leaf]⟩
    obtain ⟨j,hj⟩ := t.advance i (by omega)
    exact ⟨some (.inr j),congrArg (Sym2.map (right leaf J)) hj⟩
  exhaust := by
    rintro (_|e|e)
    · exact .inr ⟨0,by omega,by simp [edge,graft,t.start,right,leaf]⟩
    · exact e.elim
    rcases t.exhaust e with ⟨u,hu⟩|⟨i,hi,h⟩
    · exact .inl ⟨u,congrArg (Sym2.map (right leaf J)) hu⟩
    exact .inr ⟨i+1,by omega,congrArg (Sym2.map (right leaf J)) h⟩

theorem realize {x : RTree} (h : Realizes B x) (k : ℕ) :
    ∃ J, Realizes J (stick k x) ∧ Nonempty (Tail k B J) := by
  induction k with
  | zero => exact ⟨B,h,⟨empty B⟩⟩
  | succ k ih =>
    obtain ⟨J,hj,⟨t⟩⟩ := ih
    exact ⟨graft leaf J,Realizes.single.graftR hj,⟨t.extend⟩⟩

end Tail

/-- A simultaneous replacement of all the indexed edges in a tree model.
Cardinality will turn the vertex-surjectivity condition into bijectivity. -/
structure Layout (k : ℕ) (G A : Model) where
  old : G.V → A.V
  point : G.E → ℕ → A.V
  root : old G.root = A.root
  start : ∀ e, point e 0 = old (G.src e)
  finish : ∀ e, point e (k+1) = old (G.dst e)
  onto : ∀ v, (∃ u, v = old u) ∨ ∃ e i, 0 < i ∧ i < k+1 ∧ v = point e i
  advance : ∀ e i, i < k+1 → ∃ j, edge A j = s(point e i,point e (i+1))
  exhaust : ∀ j, ∃ e i, i < k+1 ∧ edge A j = s(point e i,point e (i+1))

namespace Layout

def trivial (k : ℕ) : Layout k leaf leaf where
  old := id
  point e := e.elim
  root := rfl
  start e := e.elim
  finish e := e.elim
  onto v := .inl ⟨v,rfl⟩
  advance e := e.elim
  exhaust j := j.elim

end Layout

end StanleyRed.Subdivision
