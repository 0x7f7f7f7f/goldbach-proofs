import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Points

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

def outSum (P : Pack) (i : ℕ) (W : Bag → R[X]) :=
  over P.edges fun z => if z.2.card = i then W z.1 else 0

def inSum (P : Pack) (i : ℕ) (W : Bag → R[X]) :=
  over P.edges fun z => if z.1.card = i then W z.2 else 0

theorem side_eval (P : Pack) (i : ℕ) (W : Bag → R[X]) :
    over (P.sides i) W = P.outSum i W + P.inSum i W := by
  rw [sides,over_map,filter_over,links,over,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map]
  rfl

theorem edge_total {P : Pack} {z : Bag × Bag} (h : z ∈ P.edges) :
    z.1.card + z.2.card = P.size := by
  rw [← Multiset.card_add,(edge_spec h).1,size]

theorem edges_count (P : Pack) : P.edges.card + 1 = P.size := by
  induction P with
  | atom A => simp [edges]
  | join P Q ih jh =>
    rw [edges,size_join,Multiset.card_cons,Multiset.card_add,
      Multiset.card_map,Multiset.card_map]
    omega

theorem edges_one {P : Pack} (h : P.size=1) : P.edges = 0 :=
  Multiset.card_eq_zero.mp (by have := P.edges_count; omega)

theorem outSum_one {P : Pack} (h : P.size=1) (i : ℕ) (W : Bag → R[X]) :
    P.outSum i W = 0 := by simp [outSum,edges_one h,over]

theorem over_two (P : Pack) (v : R[X]) :
    (over P.edges fun _ => if P.size=2 then v else 0) = if P.size=2 then v else 0 := by
  by_cases hp : P.size=2
  · obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp (show P.edges.card = 1 from by
      have := P.edges_count; omega)
    simp [hz,over]
  simp [hp,over]

theorem over_ite {ι : Type} {K : Type} [AddCommMonoid K] (s : Multiset ι)
    (p : Prop) [Decidable p] (f : ι → K) :
    (over s fun z => if p then f z else 0) = if p then over s f else 0 := by
  by_cases h : p <;> simp [h,over]

theorem over_add {ι : Type} {K : Type} [AddCommMonoid K] (s : Multiset ι)
    (f g : ι → K) :
    (over s fun z => f z + g z) = over s f + over s g := Multiset.sum_map_add

theorem over_left {ι : Type} (s : Multiset ι) (k : R[X]) (f : ι → R[X]) :
    (over s fun z => k * f z) = k * over s f := Multiset.sum_map_mul_left

theorem over_right {ι : Type} (s : Multiset ι) (k : R[X]) (f : ι → R[X]) :
    (over s fun z => f z * k) = over s f * k := Multiset.sum_map_mul_right

theorem over_join_edges (P Q : Pack) (f : Bag × Bag → R[X]) :
    over (join P Q).edges f =
      f (P.labels,Q.labels) + ((over P.edges fun z => f (z.1+Q.labels,z.2)) +
        (over Q.edges fun z => f (P.labels+z.1,z.2))) := by
  simp only [edges,over,Multiset.map_cons,Multiset.sum_cons,Multiset.map_add,Multiset.sum_add,
    Multiset.map_map,Function.comp_def]

theorem outSum_join (P Q : Pack) (i : ℕ) (W : Bag → R[X]) (hw : ∀ a b, W (a+b) = W a * W b) :
    (join P Q).outSum i W = (if Q.size=i then W P.labels else 0) +
      (P.outSum i W * W Q.labels + W P.labels * Q.outSum i W) := by
  unfold outSum
  rw [over_join_edges]
  simp only [size,hw,← over_right,← over_left,ite_mul,mul_ite,zero_mul,mul_zero]
  rfl

theorem inSum_one (P Q : Pack) (W : Bag → R[X]) :
    (join P Q).inSum 1 W = if P.size=1 then W Q.labels else 0 := by
  unfold inSum
  rw [over_join_edges]
  have h (A B : Pack) (g : Bag × Bag → Bag) (hg : ∀ z, (g z).card = z.1.card+B.size) :
      (over A.edges fun z => if (g z).card = 1 then W z.2 else 0) = 0 := by
    apply over_zero
    intro z hz
    have := (edge_spec hz).2.1
    have := B.size_pos
    rw [hg,ite_eq_right (by omega : z.1.card+B.size≠1)]
  rw [h P Q (fun z => z.1+Q.labels) (by intro z; simp [size]),
    h Q P (fun z => P.labels+z.1) (by intro z; simp [size,add_comm]),add_zero,add_zero]
  rfl

theorem inSum_two (P Q : Pack) (W : Bag → R[X]) :
    (join P Q).inSum 2 W = (if P.size=2 then W Q.labels else 0) +
      ((if Q.size=1 then P.inSum 1 W else 0) + (if P.size=1 then Q.inSum 1 W else 0)) := by
  unfold inSum
  rw [over_join_edges]
  have h (A B : Pack) (g : Bag × Bag → Bag) (hg : ∀ z, (g z).card = z.1.card+B.size) :
      (over A.edges fun z => if (g z).card = 2 then W z.2 else 0) =
        if B.size=1 then A.inSum 1 W else 0 := by
    unfold inSum
    rw [← over_ite]
    apply over_congr
    intro z hz
    have := (edge_spec hz).2.1
    have := B.size_pos
    rw [hg]
    split_ifs <;> first | rfl | omega
  rw [h P Q (fun z => z.1+Q.labels) (by intro z; simp [size]),
    h Q P (fun z => P.labels+z.1) (by intro z; simp [size,add_comm])]
  rfl

end StanleyRed.Decoration.Pack
