import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Orient

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

/-- Two edges are removed and precisely two vertices lie off the
distinguished root component. -/
def remVal (W : Bag → R[X]) (a : State) :=
  if a.2.sum.card=2 then W a.1 else 0

def residual (P : Pack) (W : Bag → R[X]) := P.gather 2 (remVal W)

theorem remVal_pair (W : Bag → R[X]) (u v w : Bag) :
    remVal W (u,v ::ₘ {w}) = if v.card+w.card=2 then W u else 0 := by
  simp [remVal]

theorem gather_left (P : Pack) (n : ℕ) (k : R[X]) (f : State → R[X]) :
    (P.gather n fun a => k * f a) = k * P.gather n f := by
  unfold gather
  rw [← over_left]
  apply over_congr
  intro a _
  by_cases h : a.2.card = n <;> simp [h]

theorem gather_right (P : Pack) (n : ℕ) (k : R[X]) (f : State → R[X]) :
    (P.gather n fun a => f a * k) = P.gather n f * k := by
  unfold gather
  rw [← over_right]
  apply over_congr
  intro a _
  by_cases h : a.2.card = n <;> simp [h]

theorem residual_join (P Q : Pack) (W : Bag → R[X]) (hw : ∀ a b, W (a+b) = W a * W b) :
    (join P Q).residual W =
      P.residual W * W Q.labels + W P.labels * Q.residual W +
      P.outSum 1 W * Q.outSum 1 W + (if Q.size=1 then P.outSum 1 W else 0) +
      (if Q.size=2 then W P.labels else 0) := by
  unfold residual
  rw [gather_two,← gather_right,← gather_left]
  have hp : (P.gather 2 fun a => remVal W (a.1+Q.labels,a.2)) =
      (P.gather 2 fun a => remVal W a * W Q.labels) := by
    apply gather_congr
    intro a _ _
    by_cases h : a.2.sum.card=2 <;> simp [remVal,h,hw]
  have hq : (Q.gather 2 fun a => remVal W (P.labels+a.1,a.2)) =
      (Q.gather 2 fun a => W P.labels * remVal W a) := by
    apply gather_congr
    intro a _ _
    by_cases h : a.2.sum.card=2 <;> simp [remVal,h,hw]
  rw [hp,hq]
  have h1 : (over P.edges fun u => over Q.edges fun v =>
      remVal W (u.1+v.1,u.2 ::ₘ {v.2})) = P.outSum 1 W * Q.outSum 1 W := by
    unfold outSum
    rw [← over_right]
    apply over_congr
    intro u hu
    rw [← over_left]
    apply over_congr
    intro v hv
    have := (edge_spec hu).2.2
    have := (edge_spec hv).2.2
    rw [remVal_pair,hw]
    split_ifs <;> first | rfl | omega | simp
  have h2 : (over P.edges fun u => remVal W (u.1,u.2 ::ₘ {Q.labels})) =
      if Q.size=1 then P.outSum 1 W else 0 := by
    unfold outSum
    rw [← over_ite]
    apply over_congr
    intro u hu
    have := (edge_spec hu).2.2
    have h := Q.size_pos
    rw [remVal_pair]
    unfold size at h ⊢
    split_ifs <;> first | rfl | omega
  have h3 : (over Q.edges fun v => remVal W (P.labels,v.1 ::ₘ {v.2})) =
      if Q.size=2 then W P.labels else 0 := by
    rw [← over_two Q]
    apply over_congr
    intro v hv
    rw [remVal_pair,edge_total hv]
  rw [h1,h2,h3]

end StanleyRed.Decoration.Pack
