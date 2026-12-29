import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Degree

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

variable {A D B V T X : RTree} {r u v g : ℕ} {a : R}

/-- Add one branch to the root of the first tree. -/
def join (V X : RTree) : RTree := node (X ::ₘ V.children)

theorem join_order (V X : RTree) : (join V X).order = V.order + X.order := by
  have h := order_node V.children
  rw [node_children] at h
  rw [join,order_node,total_cons]; omega

theorem join_L (V X : RTree) : (join V X).L = V.L * X.D := by
  rw [join,L_eq,children_node,Multiset.map_cons,Multiset.prod_cons,L_eq]
  ring

theorem High_D (X : RTree) : dcoeff X.order X.D = 1 := by
  rw [D_eq,map_add,dcoeff_C,dcoeff_L_high X (fun _ hy => child_lt hy),
    pderiv_U_high X (fun _ hy => child_lt hy),(Top.tree X).peak,map_one,zero_add]

def Short (T : RTree) (r : ℕ) : Prop := ∀ y ∈ T.children, y.order < r

theorem Short.mono (h : Short T r) (hr : r ≤ u) : Short T u :=
  fun y hy => (h y hy).trans_le hr

theorem Short.deriv (h : Short T r) : dcoeff r T.L = 0 := dcoeff_L_high T h

theorem extract_cap (ht : T.order < r+r) (hm : Short T (r+1)) (hh : ¬ Short T r) :
    ∃ V X : RTree, T = join V X ∧ X.order = r ∧
      V.order+r = T.order ∧ dcoeff r T.L = V.L := by
  unfold Short at hh
  push Not at hh
  obtain ⟨X,hx,hx'⟩ := hh
  have hr : X.order = r := by have := hm X hx; omega
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hx
  let V := node s
  have eq : T = join V X := by rw [join,show V = node s from rfl,children_node,← hs,node_children]
  have ho : V.order + r = T.order := by rw [eq,join_order,hr]
  refine ⟨V,X,eq,hr,ho,?_⟩
  have hv : Short V r := fun y hy => (child_lt hy).trans (show V.order < r by omega)
  rw [eq,join_L,dcoeff_mul,hv.deriv,← hr,High_D,zero_mul,zero_add,mul_one]

def countAt (T : RTree) (r g : ℕ) : R := (dcoeff r T.L).coeff (g-r)

theorem cap_data (he : T.order = g) (ht : g < r+r) (hm : Short T (r+1)) :
    (dcoeff r T.L).natDegree ≤ g-r ∧
    ((Short T r ∧ countAt T r g = 0) ∨ (¬ Short T r ∧ countAt T r g = 1)) := by
  by_cases hs : Short T r
  · exact ⟨by simp [hs.deriv],Or.inl ⟨hs,by simp [countAt,hs.deriv]⟩⟩
  obtain ⟨V,X,_,_,ho,hd⟩ := extract_cap (by omega) hm hs
  have hg : g-r = V.order := by omega
  exact ⟨by rw [hd,hg,L_degree],Or.inr ⟨hs,by rw [countAt,hd,hg,(Top.tree V).peak]⟩⟩

theorem peak_cap_sum (h : Peak A D B u v a) (hur : u ≤ r)
    (hχ : (chi A D B).natDegree ≤ B.order)
    (ha : (dcoeff r A.L).natDegree ≤ B.order-r)
    (hd : (dcoeff r D.L).natDegree ≤ B.order-r) :
    dcoeff r A.L + dcoeff r D.L = dcoeff r B.L + dcoeff r B.L := by
  let s := dcoeff r A.L + dcoeff r D.L - (dcoeff r B.L + dcoeff r B.L)
  have he : B.L * s =
      dcoeff r (chi A D B) -
        (dcoeff r A.L * (D.L - B.L) + dcoeff r D.L * (A.L - B.L)) := by
    unfold s chi
    rw [map_sub,dcoeff_mul,dcoeff_mul]
    ring
  have hl : (dcoeff r A.L * (D.L - B.L)).natDegree ≤ B.order :=
    natDegree_mul_le.trans ((Nat.add_le_add ha h.right.bound).trans
      (by have := h.lt; omega))
  have hr : (dcoeff r D.L * (A.L - B.L)).natDegree ≤ B.order :=
    natDegree_mul_le.trans ((Nat.add_le_add hd h.left.bound).trans
      (by have := h.lt; omega))
  apply sub_eq_zero.mp
  apply zero_of_flat (B:=B)
  · simp
  rw [he]
  exact (natDegree_sub_le _ _).trans (max_le ((dcoeff_degree _ _).trans hχ)
    (natDegree_add_le_of_degree_le hl hr))

theorem all_caps {x y z : R} {P Q W : Prop}
    (hx : (P ∧ x = 0) ∨ (¬ P ∧ x = 1))
    (hy : (Q ∧ y = 0) ∨ (¬ Q ∧ y = 1))
    (hz : (W ∧ z = 0) ∨ (¬ W ∧ z = 1))
    (he : x+y=z+z) (hs : ¬ (P ∧ Q ∧ W)) : ¬ P ∧ ¬ Q ∧ ¬ W := by
  have hh : (1:R)+(1:R) ≠ 0 := by rw [one_add_one_eq_two]; exact two_ne_zero
  have hh' := Ne.symm hh
  rcases hx with ⟨hp,rfl⟩|⟨hp,rfl⟩ <;>
    rcases hy with ⟨hq,rfl⟩|⟨hq,rfl⟩ <;>
    rcases hz with ⟨hw,rfl⟩|⟨hw,rfl⟩ <;> simp_all

def Small (A D B : RTree) (u : ℕ) : Prop := Short A u ∧ Short D u ∧ Short B u

theorem maximal_child (h : ¬ Small A D B u) :
    ∃ r, u ≤ r ∧ Small A D B (r+1) ∧ ¬ Small A D B r := by
  let s := A.children + (D.children+B.children)
  have iff' (i : ℕ) : Small A D B i ↔ ∀ x ∈ s, x.order < i := by
    simp only [Small,Short,s,Multiset.mem_add]
    exact ⟨fun ⟨a,d,b⟩ x hx => hx.elim (a _) (fun h' => h'.elim (d _) (b _)),
      fun he => ⟨fun x hx => he x (.inl hx),
        fun x hx => he x (.inr (.inl hx)),fun x hx => he x (.inr (.inr hx))⟩⟩
  have hs : s ≠ 0 := by intro hs; apply h; rw [iff',hs]; simp
  obtain ⟨x,hx,hm⟩ := Multiset.exists_max_image order hs
  refine ⟨x.order,?_,(iff' _).mpr (fun y hy => Nat.lt_succ_of_le (hm y hy)),?_⟩
  · by_contra! hu
    exact h ((iff' _).mpr (fun y hy => (hm y hy).trans_lt hu))
  exact fun hz => lt_irrefl _ ((iff' _).mp hz x hx)

/-- If a large branch is present, the first differential of the connected
product forces one such branch on every side and exactly the same cap. -/
theorem peel (h : Peak A D B u v a) (hχ : (chi A D B).natDegree ≤ B.order)
    (hn : ¬ Small A D B u) :
    ∃ V X Y Z : RTree, A = join V X ∧ D = join V Y ∧ B = join V Z ∧
      X.order = Z.order ∧ Y.order = Z.order ∧ Z.order < B.order := by
  obtain ⟨r,hur,⟨ha,hd,hb⟩,hs⟩ := maximal_child hn
  have ht : B.order < r+r := h.high.trans_le (Nat.add_le_add hur hur)
  obtain ⟨da,ea⟩ := cap_data h.ha ht ha
  obtain ⟨dd,ed⟩ := cap_data h.hd ht hd
  obtain ⟨_,eb⟩ := cap_data rfl ht hb
  have eq := peak_cap_sum h hur hχ da dd
  have eq' := congrArg (fun f : R[X] => f.coeff (B.order-r)) eq
  simp only [coeff_add] at eq'
  obtain ⟨na,nd,nb⟩ := all_caps ea ed eb eq' hs
  obtain ⟨U,X,ex,hx,ox,hux⟩ := extract_cap (h.ha.trans_lt ht) ha na
  obtain ⟨W,Y,ey,hy,oy,hwy⟩ := extract_cap (h.hd.trans_lt ht) hd nd
  obtain ⟨V,Z,ez,hz,oz,hvz⟩ := extract_cap ht hb nb
  rw [hux,hwy,hvz] at eq
  have ha' := h.ha
  have hd' := h.hd
  obtain ⟨hu,hw⟩ := midpoint (by omega : U.order = V.order) (by omega : W.order = V.order) eq
  subst U W
  exact ⟨V,X,Y,Z,ex,ey,ez,hx.trans hz.symm,hy.trans hz.symm,by have := V.order_pos; omega⟩

end StanleyRed.Mirror
