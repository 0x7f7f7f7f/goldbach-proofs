import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Profiles
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Reroot

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def stitch (u v : State) : State := (u.1+v.1-1,u.2+v.2)
def merge (x t : RTree) : RTree := node (x.children+t.children)

@[simp] theorem merge_tip (x : RTree) : merge x tip = x := by simp [merge,tip]

@[simp] theorem stitch_tip (a : State) : stitch a (1,0) = a := by simp [stitch]

theorem merge_branch (x y t : RTree) :
    merge (branch x y) t = branch (merge x t) y := by
  simp [merge,branch]

theorem merge_branch' (x y t : RTree) :
    merge x (branch t y) = branch (merge x t) y := by
  simp [merge,branch]

def link (e : Bool) (a c : State) : State := if e then keep a c else drop a c

theorem linked {x y : RTree} {a c : State} (ha : a ∈ cuts x) (hc : c ∈ cuts y) (e : Bool) :
    link e a c ∈ cuts (branch x y) := by
  refine mem_branch.mpr ⟨a,ha,c,hc,?_⟩
  cases e <;> simp [link]

theorem unlinked {x y : RTree} {z : State} (h : z ∈ cuts (branch x y)) :
    ∃ a ∈ cuts x, ∃ c ∈ cuts y, ∃ e, z = link e a c := by
  obtain ⟨a,ha,c,hc,he⟩ := mem_branch.mp h
  refine ⟨a,ha,c,hc,?_⟩
  rcases he with rfl|rfl
  · exact ⟨true,rfl⟩
  exact ⟨false,rfl⟩

theorem stitch_branch {a : State} (ha : 0 < a.1) (c d : State) (e : Bool) :
    stitch (link e a c) d = link e (stitch a d) c := by
  cases e <;> simp [stitch,link,drop,keep,add_right_comm a.2]
  omega

theorem stitch_branch' {a : State} (ha : 0 < a.1) (c d : State) (e : Bool) :
    stitch d (link e a c) = link e (stitch d a) c := by
  cases e <;> simp [stitch,link,drop,keep,add_assoc]
  omega

theorem link_symm (a c : State) (e : Bool) : close (link e a c) = close (link e c a) := by
  cases e
  · simp only [link,Bool.false_eq_true,ite_false,close,drop,Multiset.add_cons]
    rw [add_comm,Multiset.cons_swap]
  simp [link,keep,close,add_comm]

theorem merge_mem {x t : RTree} {a d : State} (ha : a ∈ cuts x) (hd : d ∈ cuts t) :
    stitch a d ∈ cuts (merge x t) := by
  induction t using branch_ind generalizing d with
  | single =>
    simp only [cuts_tip,Multiset.mem_singleton] at hd
    simpa only [hd,stitch_tip,merge_tip]
  | graft t y ih _ =>
    obtain ⟨d,h0,c,hc,e,rfl⟩ := unlinked hd
    rw [stitch_branch' (valid h0).1,merge_branch']
    exact linked (ih h0) hc e

theorem link_mem {a c : State} {i : ℕ} {e : Bool} (h : i ∈ (link e a c).2) :
    i ∈ a.2 ∨ i ∈ c.2 ∨ i = c.1 ∧ e = false := by
  cases e
  · simp only [link,Bool.false_eq_true,ite_false,drop,close,Multiset.mem_add,
      Multiset.mem_cons] at h
    exact h.imp id fun h' => h'.symm.imp id fun e => ⟨e,rfl⟩
  simpa [link,keep] using h

theorem repoint_aux {x t : RTree} {a d : State} {i : ℕ}
    (ha : a ∈ cuts x) (hi : i ∈ a.2) (hd : d ∈ cuts t) :
    ∃ y, ReRoot (merge x t) y ∧ ∃ z ∈ cuts y, z.1 = i ∧ close z = close (stitch a d) := by
  induction x using branch_ind generalizing a d t with
  | single =>
    simp only [cuts_tip,Multiset.mem_singleton] at ha
    simp [ha] at hi
  | graft x y ih jh =>
    obtain ⟨u,hu,c,hc,e,rfl⟩ := unlinked ha
    rw [merge_branch,stitch_branch (valid hu).1]
    rcases link_mem hi with hi'|hi'|⟨rfl,rfl⟩
    · have h := ih hu hi' (linked hd hc e)
      rwa [merge_branch',stitch_branch' (valid hd).1] at h
    · have h := jh hc hi' (linked (show (1,0) ∈ cuts tip by simp) (merge_mem hu hd) e)
      rw [merge_branch',merge_tip,stitch_branch' (by decide : (0:ℕ)<(1, (0:Bag)).1),
        stitch_tip,link_symm c] at h
      obtain ⟨z,hz,hc'⟩ := h
      exact ⟨z,(ReRoot.move (merge x t) y).trans hz,hc'⟩
    exact ⟨_,ReRoot.move (merge x t) y,_,linked hc (merge_mem hu hd) false,rfl,link_symm ..⟩

theorem repoint {x : RTree} {l : Bag} {i : ℕ} (hl : l ∈ profile x) (hi : i ∈ l) :
    ∃ y, ReRoot x y ∧ ∃ z ∈ cuts y, z.1 = i ∧ close z = l := by
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hl
  rcases Multiset.mem_cons.mp hi with rfl|hi
  · exact ⟨x,.refl _,a,ha,rfl,rfl⟩
  simpa only [merge_tip,stitch_tip] using
    repoint_aux ha hi (show (1,0) ∈ cuts tip by simp)

end StanleyRed.Subdivision
