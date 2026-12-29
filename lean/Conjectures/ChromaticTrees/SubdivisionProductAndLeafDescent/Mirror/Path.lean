import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Bounds

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

/-- One rooted tree for each vertex of the path in the kernel, with
all off-path branches attached. The empty list denotes a single edge. -/
def chain : List RTree → RTree → RTree
  | [], D => D
  | V::K, D => join V (chain K D)

def wholeTree (K : List RTree) (A D : RTree) : RTree := join A (chain K D)

def returnTree : List RTree → RTree → RTree
  | [], A => A
  | V::K, A => returnTree K (join V A)

def mass : List RTree → ℕ
  | [] => 0
  | V::K => V.order + mass K

def intact : List RTree → R[X]
  | [] => 1
  | V::K => V.L * intact K

def fromRight : List RTree → R[X]
  | [] => 1
  | V::K => (returnTree K V).D

theorem return_order (K : List RTree) (A : RTree) :
    (returnTree K A).order = A.order + mass K := by
  induction K generalizing A with
  | nil => simp [returnTree,mass]
  | cons V K ih => rw [returnTree,ih,join_order,mass]; omega

theorem intact_top (K : List RTree) : Top (intact K) (mass K) 1 := by
  induction K with
  | nil => exact Top.one
  | cons V K ih => simpa only [one_mul,intact,mass] using (Top.tree V).mul ih

theorem right_top (K : List RTree) : Top (fromRight K) (mass K) 1 := by
  cases K with
  | nil => exact Top.one
  | cons V K =>
    rw [fromRight,mass,← return_order,← D_degree]
    exact ⟨le_rfl,(returnTree K V).D_monic.coeff_natDegree⟩

theorem good_intact (K : List RTree) {i j : ℕ} : Good i j (mass K) (intact K) := by
  induction K with
  | nil => exact Good.one
  | cons V K ih => exact (Good.L V).mul ih

theorem good_right (K : List RTree) {i j : ℕ} : Good i j (mass K) (fromRight K) := by
  cases K with
  | nil => exact Good.one
  | cons V K =>
    rw [fromRight,mass,← return_order]
    exact Good.D _

theorem cap_close (A D : RTree) : (join A D).U = closeP (A.L * D.D) := by
  rw [← closeP_L,join_L]

theorem close_mul_C (f : R[X]) (a : R) : closeP (f * C a) = closeP f * a := by
  rw [mul_comm,closeP_C_mul,mul_comm]

theorem edge_symm (A D : RTree) : (join A D).U = (join D A).U := by
  rw [cap_close,cap_close,D_eq,D_eq,mul_add,mul_add,map_add,map_add,
    close_mul_C,close_mul_C,closeP_L,closeP_L,mul_comm A.L,mul_comm A.U]

theorem slide (A V D : RTree) : (join A (join V D)).U = (join (join V A) D).U := by
  rw [cap_close,cap_close,D_eq,join_L,join_L,mul_add,map_add,close_mul_C,
    closeP_L,cap_close,D_eq A,mul_add,add_mul,map_add]
  rw [show A.L * (V.L * D.D) = V.L * A.L * D.D by ring,
    show V.L * C A.U * D.D = C A.U * (V.L * D.D) by ring,closeP_C_mul]

theorem retreat (K : List RTree) (A D : RTree) :
    (wholeTree K A D).U = (join (returnTree K A) D).U := by
  induction K generalizing A with
  | nil => rfl
  | cons V K ih =>
    rw [wholeTree,chain,slide,returnTree]
    exact ih _

theorem pull_right (K : List RTree) (D : RTree) :
    (chain K D).U = closeP (D.L * fromRight K) := by
  cases K with
  | nil => simp [chain,fromRight,closeP_L]
  | cons V K =>
    change (wholeTree K V D).U = _
    rw [retreat,edge_symm,cap_close,fromRight]

theorem chain_append (K : List RTree) (V Y : RTree) :
    chain (K ++ [V]) Y = chain K (join V Y) := by
  induction K with
  | nil => rfl
  | cons W K ih => rw [List.cons_append,chain,ih,chain]

theorem push_caps (K : List RTree) (V X Y : RTree) :
    (wholeTree (V::(K++[V])) X Y).U = (wholeTree K (join V X) (join V Y)).U := by
  rw [wholeTree,chain,chain_append,slide,wholeTree]

/-- Split according to the first deleted edge along the axis. The
right-hand segment can contain arbitrarily many further cuts. -/
def separate : List RTree → R[X] → R[X] → R
  | [], F, G => closeP F * closeP G
  | V::K, F, G => closeP F * closeP (G * fromRight (V::K)) + separate K (F * V.L) G

theorem separate_expansion (K : List RTree) (F : R[X]) (D : RTree) :
    closeP (F * (chain K D).D) =
      closeP (F * intact K * D.L) + separate K F D.L := by
  induction K generalizing F with
  | nil =>
    rw [chain,D_eq,mul_add,map_add,close_mul_C,intact,mul_one,separate,closeP_L]
  | cons V K ih =>
    rw [D_eq,mul_add,map_add,close_mul_C,pull_right,chain,join_L,← mul_assoc,ih,
      separate,intact,mul_assoc F V.L]
    abel

theorem expansion (K : List RTree) (A D : RTree) :
    (wholeTree K A D).U =
      closeP (A.L * intact K * D.L) + separate K A.L D.L := by
  rw [wholeTree,cap_close,separate_expansion]

/-- The symmetric discrepancy is defined without a reflection hypothesis. -/
def discrepancy (K : List RTree) (A D B : RTree) : R :=
  (wholeTree K A D).U + (wholeTree K D A).U -
    ((wholeTree K B B).U + (wholeTree K B B).U)

def splitDiff (K : List RTree) (F : R[X]) (A D B : RTree) : R :=
  separate K (A.L*F) D.L + separate K (D.L*F) A.L -
    (separate K (B.L*F) B.L + separate K (B.L*F) B.L)

theorem discrepancy_eq (K : List RTree) (A D B : RTree) :
    discrepancy K A D B =
      (closeP (chi A D B * intact K) + closeP (chi A D B * intact K)) +
      splitDiff K 1 A D B := by
  unfold discrepancy splitDiff chi
  simp only [expansion,mul_one,sub_mul,map_sub]
  rw [show A.L * intact K * D.L = A.L * D.L * intact K by ring,
    show D.L * intact K * A.L = A.L * D.L * intact K by ring,
    show B.L * intact K * B.L = B.L * B.L * intact K by ring]
  abel

end StanleyRed.Mirror
