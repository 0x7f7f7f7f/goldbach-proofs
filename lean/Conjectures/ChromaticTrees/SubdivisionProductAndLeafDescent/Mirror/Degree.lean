import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Parity
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mark

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

variable {A D B : RTree} {u v g : ℕ} {a : R} {f h : R[X]}

/-- A degree bound with the coefficient at the bound, possibly zero. -/
structure Top (f : R[X]) (n : ℕ) (a : R) : Prop where
  bound : f.natDegree ≤ n
  peak : f.coeff n = a

theorem Top.mul {b : R} (hf : Top f u a) (hh : Top h v b) :
    Top (f*h) (u+v) (a*b) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hf.bound hh.bound),by
    rw [coeff_mul_add_eq_of_natDegree_le hf.bound hh.bound, hf.peak, hh.peak]⟩

theorem Top.tree (A : RTree) : Top A.L A.order 1 :=
  ⟨A.L_degree.le, A.L_degree ▸ A.L_monic.coeff_natDegree⟩

theorem Top.one : Top 1 0 1 := by constructor <;> simp

theorem dcoeff_degree (j : ℕ) (f : R[X]) : (dcoeff j f).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_dcoeff, coeff_eq_zero_of_natDegree_lt hi, map_zero]

theorem top_ne (hf : f ≠ 0) : f.coeff f.natDegree ≠ 0 :=
  leadingCoeff_ne_zero.mpr hf

theorem zero_of_flat (h0 : f.coeff 0 = 0) (he : (B.L * f).natDegree ≤ B.order) :
    f = 0 := by
  by_contra hn
  rw [natDegree_mul B.L_monic.ne_zero hn, L_degree] at he
  exact top_ne hn ((show f.natDegree = 0 by omega) ▸ h0)

theorem diff_lt (he : A.order = B.order) :
    (A.L - B.L).natDegree < B.order := by
  have hb := natDegree_sub_le A.L B.L
  rw [A.L_degree,B.L_degree,he,max_self] at hb
  refine lt_of_le_of_ne hb ?_
  intro hc
  have hn : A.L-B.L ≠ 0 := by
    intro hz
    rw [hz,natDegree_zero] at hc
    exact B.order_pos.ne hc
  have h := top_ne hn
  rw [hc,coeff_sub,← he,(Top.tree A).peak,he,(Top.tree B).peak,sub_self] at h
  exact h rfl

def chi (A D B : RTree) : R[X] := A.L * D.L - B.L * B.L
def sigma (A D B : RTree) : R[X] := (A.L - B.L) + (D.L - B.L)

theorem chi_eq (A D B : RTree) :
    chi A D B = B.L * sigma A D B + (A.L - B.L) * (D.L - B.L) := by
  unfold chi sigma
  ring

theorem sigma_zero (A D B : RTree) : (sigma A D B).coeff 0 = 0 := by
  simp [sigma]

theorem sigma_eq_zero (ha : A.order = B.order) (hd : D.order = B.order)
    (hz : sigma A D B = 0) : A = B ∧ D = B := by
  apply midpoint ha hd
  unfold sigma at hz
  rw [sub_add_sub_comm] at hz
  exact sub_eq_zero.mp hz

/-- Coefficients of the two individual discrepancies and of their sum. -/
structure Peak (A D B : RTree) (u v : ℕ) (a : R) : Prop where
  ha : A.order = B.order
  hd : D.order = B.order
  lt : u < B.order
  high : B.order < u+u
  eq : B.order+v = u+u
  ne : a ≠ 0
  left : Top (A.L-B.L) u a
  right : Top (D.L-B.L) u (-a)
  mid : Top (sigma A D B) v (a*a)

theorem extremal (ha : A.order = B.order) (hd : D.order = B.order)
    (hχ : (chi A D B).natDegree ≤ B.order) :
    (A = B ∧ D = B) ∨ ∃ u v a, Peak A D B u v a := by
  let u := max (A.L-B.L).natDegree (D.L-B.L).natDegree
  have lt : u < B.order := max_lt (diff_lt ha) (diff_lt hd)
  have l : (A.L-B.L).natDegree ≤ u := le_max_left _ _
  have r : (D.L-B.L).natDegree ≤ u := le_max_right _ _
  have hprod : ((A.L-B.L)*(D.L-B.L)).natDegree ≤ u+u :=
    natDegree_mul_le.trans (Nat.add_le_add l r)
  have hσ : (B.L * sigma A D B).natDegree ≤ max B.order (u+u) := by
    rw [show B.L * sigma A D B = chi A D B - (A.L-B.L)*(D.L-B.L) by
      rw [chi_eq,add_sub_cancel_right]]
    exact (natDegree_sub_le _ _).trans (max_le_max hχ hprod)
  by_cases hz : sigma A D B = 0
  · exact Or.inl (sigma_eq_zero ha hd hz)
  right
  have high : B.order < u+u := by
    by_contra! h
    rw [max_eq_left h] at hσ
    exact hz (zero_of_flat (sigma_zero ..) hσ)
  let v := u+u-B.order
  have eq : B.order+v = u+u := by unfold v; omega
  rw [max_eq_right high.le,natDegree_mul B.L_monic.ne_zero hz,B.L_degree] at hσ
  have hv : (sigma A D B).natDegree ≤ v := by omega
  let a := (A.L-B.L).coeff u
  have hr : (D.L-B.L).coeff u = -a := by
    have hu := coeff_eq_zero_of_natDegree_lt (show (sigma A D B).natDegree < u by omega)
    rw [sigma, coeff_add, add_comm] at hu
    exact eq_neg_of_add_eq_zero_left hu
  have ne : a ≠ 0 := by
    have hp : 0 < u := by omega
    rcases max_choice (A.L-B.L).natDegree (D.L-B.L).natDegree with hl|hd'
    · change u = _ at hl
      have hn : A.L-B.L ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hl; omega
      unfold a
      rw [hl]
      exact top_ne hn
    · change u = _ at hd'
      have hn : D.L-B.L ≠ 0 := by intro hh; rw [hh,natDegree_zero] at hd'; omega
      intro hh
      rw [hh,neg_zero,hd'] at hr
      exact top_ne hn hr
  refine ⟨u,v,a,ha,hd,lt,high,eq,ne,⟨l,rfl⟩,⟨r,hr⟩,hv,?_⟩
  have hh := coeff_eq_zero_of_natDegree_lt (hχ.trans_lt high)
  rw [chi_eq,coeff_add,coeff_mul_add_eq_of_natDegree_le l r,hr,← eq,
    coeff_mul_add_eq_of_natDegree_le (Top.tree B).bound hv,(Top.tree B).peak,one_mul,
    mul_neg,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp hh

end StanleyRed.Mirror
