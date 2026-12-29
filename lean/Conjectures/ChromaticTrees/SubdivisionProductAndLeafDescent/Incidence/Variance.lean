import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Triple

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open scoped Classical

theorem out_variance (P : Pack) (W : Bag → R[X])
    (hw : ∀ a b, W (a+b) = W a * W b) :
    P.outSum 1 W ^ 2 - W P.labels * 2 * (P.residual W - P.outSum 2 W) =
      P.outSum 1 (fun t => W t ^ 2) := by
  have hw2 : ∀ a b, W (a+b) ^ 2 = W a ^ 2 * W b ^ 2 := by
    intro a b
    rw [hw,mul_pow]
  induction P with
  | atom A =>
    simp [residual,outSum,edges,gather,cuts,over]
  | join P Q ih jh =>
    rw [outSum_join _ _ _ W hw,outSum_join _ _ _ W hw,
      residual_join _ _ _ hw,outSum_join _ _ _ _ hw2,
      labels,hw,← ih,← jh]
    by_cases hq : Q.size=1
    · simp only [ite_eq_left hq,outSum_one hq]
      ring
    simp only [ite_eq_right hq]
    ring

theorem root_cross (P Q : Pack) (h : 3 ≤ (join P Q).size) (W : Bag → R[X])
    (hw : ∀ a b, W (a+b) = W a * W b) :
    (join P Q).outSum 1 W * (join P Q).inSum 1 W =
      W (join P Q).labels * (if P.size=1 then Q.outSum 1 W else 0) := by
  rw [inSum_one]
  by_cases hp : P.size=1
  · rw [size_join] at h
    have hq : Q.size ≠ 1 := by omega
    rw [outSum_join _ _ _ W hw,labels,hw,outSum_one hp]
    simp [hp,hq,mul_right_comm]
  simp [hp]

theorem leaf_variance_three (P : Pack) (h : 3 ≤ P.size) (W : Bag → R[X])
    (hw : ∀ a b, W (a+b) = W a * W b) :
    ((P.sides 1).map W).sum ^ 2 -
      W P.labels * 2 * ((P.triple.map W).sum - ((P.sides 2).map W).sum) =
      ((P.sides 1).map (fun t => W t ^ 2)).sum := by
  cases P with
  | atom A => simp at h
  | join P Q =>
    have hh : (join P Q).inSum 1 (fun t => W t ^ 2) = (join P Q).inSum 1 W ^ 2 := by
      rw [inSum_one,inSum_one]
      by_cases hp : P.size=1 <;> simp [hp]
    change (over ((join P Q).sides 1) W)^2 - W (join P Q).labels * 2 *
      (over (join P Q).triple W - over ((join P Q).sides 2) W) =
      over ((join P Q).sides 1) fun t => W t ^ 2
    rw [side_eval,side_eval,side_eval,triple_join,← out_variance _ W hw,hh]
    have he := root_cross P Q h W hw
    rw [add_sq,mul_assoc,he]
    ring

theorem leaf_variance (P : Pack) (h : 4 ≤ P.size) (W : Bag → R[X])
    (hw : ∀ a b, W (a+b) = W a * W b) (_h1 : W 0 = 1) :
    ((P.sides 1).map W).sum ^ 2 -
      W P.labels * 2 * ((P.triple.map W).sum - ((P.sides 2).map W).sum) =
      ((P.sides 1).map (fun t => W t ^ 2)).sum :=
  leaf_variance_three P (by omega) W hw

end StanleyRed.Decoration.Pack
