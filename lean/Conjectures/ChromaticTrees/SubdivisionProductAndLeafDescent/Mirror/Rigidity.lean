import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Diagonal

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

variable {A D B : RTree} {K : List RTree}

/-- Rigidity under equality of the two orientations combined, with no
reflection assumption on the kernel. -/
theorem symmetric_rigid (ha : A.order = B.order) (hd : D.order = B.order)
    (he : discrepancy K A D B = 0) : A = B ∧ D = B := by
  suffices ∀ n : ℕ, ∀ (K : List RTree) (A D B : RTree), B.order < n →
      A.order = B.order → D.order = B.order → discrepancy K A D B = 0 →
        A = B ∧ D = B from this _ K A D B (Nat.lt_succ_self _) ha hd he
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro K A D B hn ha hd he
    have hχ := degree_chi ha hd he
    rcases extremal ha hd hχ with h|⟨u,v,a,h⟩
    · exact h
    obtain ⟨V,X,Y,Z,rfl,rfl,rfl,hx,hy,hz⟩ := peel h hχ (must_peel h he)
    have e : discrepancy (V::(K++[V])) X Y Z = 0 := by
      simpa only [discrepancy,push_caps] using he
    obtain ⟨rfl,rfl⟩ := ih _ X Y Z (by omega) hx hy e
    exact ⟨rfl,rfl⟩

theorem combined (ha : A.order = B.order) (hd : D.order = B.order)
    (he : (wholeTree K A D).U + (wholeTree K D A).U =
      (wholeTree K B B).U + (wholeTree K B B).U) : A = B ∧ D = B :=
  symmetric_rigid (K:=K) ha hd (sub_eq_zero.mpr he)

theorem mirror_rigid (ha : A.order = B.order) (hd : D.order = B.order)
    (hs : (wholeTree K A D).U = (wholeTree K D A).U)
    (he : (wholeTree K A D).U = (wholeTree K B B).U) : A = B ∧ D = B :=
  combined (K:=K) ha hd (by rw [← hs,he])

theorem chain_append_list (K J : List RTree) (A : RTree) :
    chain (K++J) A = chain K (chain J A) := by
  induction K with
  | nil => rfl
  | cons V K ih => rw [List.cons_append,chain,ih,chain]

theorem chain_reverse (K : List RTree) (A : RTree) :
    chain K.reverse A = returnTree K A := by
  induction K generalizing A with
  | nil => rfl
  | cons V K ih => rw [List.reverse_cons,chain_append,ih,returnTree]

theorem path_flip (K : List RTree) (A D : RTree) :
    (wholeTree K A D).U = (wholeTree K.reverse D A).U := by
  rw [retreat,edge_symm,wholeTree,chain_reverse]

theorem palindrome (hk : K.reverse = K) (ha : A.order = B.order) (hd : D.order = B.order)
    (he : (wholeTree K A D).U = (wholeTree K B B).U) : A = B ∧ D = B :=
  mirror_rigid ha hd (by rw [path_flip K A D,hk]) he

/-- Zero kernel vertices, i.e. a single edge between the roots. -/
theorem direct_edge (ha : A.order = B.order) (hd : D.order = B.order)
    (he : (node (D ::ₘ A.children)).U = (node (B ::ₘ B.children)).U) :
    A = B ∧ D = B :=
  palindrome (K:=[]) rfl ha hd he

/-- Both tails are attached at the root of one arbitrary true tree. -/
theorem same_port (V : RTree) (ha : A.order = B.order) (hd : D.order = B.order)
    (he : (join (join V A) D).U = (join (join V B) B).U) :
    A = B ∧ D = B :=
  palindrome (K:=[V]) rfl ha hd (by
    change (join A (join V D)).U = (join B (join V B)).U
    rw [slide,slide,he])

end StanleyRed.Mirror
