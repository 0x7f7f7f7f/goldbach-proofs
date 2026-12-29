import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Positions

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

open SimpleGraph Cuts

abbrev Slots (b : ℕ) {W : Type} (G : SimpleGraph W) :=
  W ⊕ (G.edgeSet × Fin (b-1))

variable {V U W : Type} {b : ℕ} {F : SimpleGraph V} {J : SimpleGraph U} {G : SimpleGraph W}

def fill (b : ℕ) (G : SimpleGraph W) (old : W → V) (point : G.edgeSet → ℕ → V) :
    Slots b G → V
  | .inl v => old v
  | .inr (e,i) => point e (i.val+1)

/-- A path description on actual graph vertices and unordered edges.
For each original edge e, the two chosen endpoints are its ends, indices
1 through b−1 are the new vertices, and the b consecutive segments are
exactly the new edges.  Bijectivity makes all internal vertices distinct
and excludes unused vertices.  No tree closure or polynomial enters here. -/
structure Routes (b : ℕ) (F : SimpleGraph V) (G : SimpleGraph W) where
  old : W → V
  point : G.edgeSet → ℕ → V
  src : G.edgeSet → W
  dst : G.edgeSet → W
  ends : ∀ e, s(src e,dst e) = e.val
  start : ∀ e, point e 0 = old (src e)
  finish : ∀ e, point e b = old (dst e)
  slots : Function.Bijective (fill b G old point)
  edges : ∀ s : Sym2 V, s ∈ F.edgeSet ↔
    ∃ (e : G.edgeSet) (i : ℕ), i < b ∧ s = s(point e i,point e (i+1))

namespace Routes
variable (p : Routes b F G) (q : Routes b J G)

/-- Reversing an independently oriented edge reverses its internal slots. -/
def align : Slots b G → Slots b G
  | .inl u => .inl u
  | .inr (e,i) => .inr (e, if p.src e = q.src e then i else i.rev)

theorem undo (z : Slots b G) : q.align p (p.align q z) = z := by
  rcases z with z|⟨e,i⟩
  · rfl
  by_cases h : p.src e = q.src e
  · simp [align,h]
  simp [align,h,Ne.symm h]

def orient : Slots b G ≃ Slots b G :=
  ⟨p.align q,q.align p,p.undo q,q.undo p⟩

def index (p : Routes b F G) : Slots b G ≃ V := Equiv.ofBijective _ p.slots

def matchVertices : V ≃ U :=
  p.index.symm.trans ((p.orient q).trans q.index)

theorem match_slot (z : Slots b G) :
    p.matchVertices q (fill b G p.old p.point z) = fill b G q.old q.point (p.align q z) := by
  change q.index (p.orient q (p.index.symm (p.index z))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem match_old (u : W) : p.matchVertices q (p.old u) = q.old u :=
  p.match_slot q (.inl u)

theorem swapped (e : G.edgeSet) :
    p.src e=q.src e ∧ p.dst e=q.dst e ∨ p.src e=q.dst e ∧ p.dst e=q.src e :=
  Sym2.eq_iff.mp ((p.ends e).trans (q.ends e).symm)

theorem match_point (e : G.edgeSet) (i : ℕ) (hi : i ≤ b) :
    p.matchVertices q (p.point e i) =
      if p.src e = q.src e then q.point e i else q.point e (b-i) := by
  by_cases h0 : i=0
  · subst i
    rw [p.start,p.match_old,Nat.sub_zero,q.start,q.finish]
    split
    · exact congrArg q.old ‹_›
    exact congrArg q.old ((p.swapped q e).resolve_left (by rintro ⟨h,_⟩; contradiction)).1
  by_cases he : i=b
  · subst i
    rw [p.finish,p.match_old,q.finish,Nat.sub_self,q.start]
    rcases p.swapped q e with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [ite_eq_left h1,h2]
    split
    · rw [h2,← (show p.src e=q.src e from by assumption),h1]
    rw [h2]
  let t : Fin (b-1) := ⟨i-1,by omega⟩
  have h := p.match_slot q (.inr (e,t))
  have ht : t.val+1=i := Nat.sub_add_cancel (by omega)
  have hr : t.rev.val+1=b-i := by rw [Fin.val_rev,ht]; omega
  by_cases hd : p.src e = q.src e
  · simpa [align,fill,ht,hd] using h
  simpa only [align,fill,ht,hr,ite_eq_right hd] using h

theorem maps_adj {v w : V} (h : F.Adj v w) :
    J.Adj (p.matchVertices q v) (p.matchVertices q w) := by
  obtain ⟨e,i,hi,he⟩ := (p.edges _).mp (F.mem_edgeSet.mpr h)
  apply J.mem_edgeSet.mp
  rw [q.edges]
  have hf : s(p.matchVertices q v,p.matchVertices q w) =
      s(p.matchVertices q (p.point e i),p.matchVertices q (p.point e (i+1))) :=
    congrArg (Sym2.map (p.matchVertices q)) he
  rw [hf,p.match_point q e i hi.le,p.match_point q e (i+1) hi]
  by_cases hd : p.src e = q.src e
  · exact ⟨e,i,hi,by simp [hd]⟩
  refine ⟨e,b-(i+1),by omega,?_⟩
  rw [ite_eq_right hd,ite_eq_right hd,show b-(i+1)+1=b-i by omega,Sym2.eq_swap]

theorem match_inverse (v : V) : q.matchVertices p (p.matchVertices q v) = v := by
  obtain ⟨z,rfl⟩ := p.slots.surjective v
  rw [match_slot,match_slot,undo]

/-- Thus the subdivision is well defined up to graph isomorphism,
including when all the edge orientations are chosen independently. -/
def graphIso : F ≃g J := by
  refine ⟨p.matchVertices q,?_⟩
  intro v w
  refine ⟨fun h => ?_,p.maps_adj q⟩
  have h' := q.maps_adj p h
  rwa [match_inverse,match_inverse] at h'

end Routes

end StanleyRed.Subdivision
