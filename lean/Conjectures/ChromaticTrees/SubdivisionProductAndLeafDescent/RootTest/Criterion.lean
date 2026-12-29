import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.RootTest.Truncate
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.RootTest.Valid

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.RootTest
open RTree Polynomial
open scoped Classical

open Decoration

def data (n : ℕ) (u : R) (i : ℕ) := MvPolynomial.pderiv (n - i) u

/-- The first b high derivatives, in ascending order of the deficit. -/
def highRow (n b : ℕ) (u : R) : R[X] :=
  ∑ i ∈ Finset.range b, C (data n u i) * X ^ i

theorem highRow_coeff {n b : ℕ} {u : R} {i : ℕ} (hi : i < b) :
    (highRow n b u).coeff i = data n u i := by
  simp [highRow,hi]

theorem row_iff {n b N : ℕ} {u : R} {P : R[X]} :
    RootSpec N b (data n u) P ↔
    P.natDegree < b ∧ P.coeff 0 = 1 ∧ X ^ b ∣ P ^ N - highRow n b u := by
  rw [RootSpec, X_pow_dvd_iff]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  apply forall_congr'
  intro i
  exact forall_congr' fun hi => by rw [coeff_sub,highRow_coeff hi,sub_eq_zero]

theorem data_zero (x : RTree) : data x.order x.U 0 = 1 := by
  rw [data, Nat.sub_zero, x.pderiv_U_high (fun _ h => child_lt h)]
  exact (show x.L.coeff x.order = 1 by
    have e := x.L_monic.leadingCoeff
    rw [leadingCoeff,L_degree] at e
    exact e)

theorem highRow_unique (x : RTree) {b N : ℕ} (hb : 0 < b) (hn : 0 < N) :
    ∃! P : R[X], P.natDegree < b ∧ P.coeff 0 = 1 ∧
      X ^ b ∣ P ^ N - highRow x.order b x.U := by
  simp_rw [← row_iff]
  exact unique_truncated_root hn hb (data_zero x)

/-- The sole candidate obtained by the recurrence, without a search over trees. -/
def candidate (n b N : ℕ) (u : R) : R[X] :=
  reflect b (truncatedRoot N b (data n u))

def thetaOf (E : R[X]) : R →ₐ[ℚ] R := MvPolynomial.aeval (fun j => closeP (E ^ j))

def Test (n b N : ℕ) (u : R) : Prop :=
  Valid b (candidate n b N u) ∧ thetaOf (candidate n b N u) (project b u) = u

theorem test_iff_check (n b N : ℕ) (u : R) :
    Test n b N u ↔ FactorCheck b (candidate n b N u) ∧
      thetaOf (candidate n b N u) (project b u) = u := by
  rw [Test,factor_check_iff]

theorem candidate_eq {B : RTree} {n b N : ℕ} {u : R}
    (hN : 0 < N) (hb : B.order = b)
    (high : ∀ i, i < b → MvPolynomial.pderiv (n-i) u = (wt B.P ^ N).coeff i) :
    candidate n b N u = B.L := by
  have h0 : data n u 0 = 1 := by
    rw [data, high 0 (hb ▸ B.order_pos)]
    exact constant_pow B.P_zero N
  have h : RootSpec N b (data n u) (wt B.P) :=
    ⟨hb ▸ B.P_degree,B.P_zero,fun i hi => (high i hi).symm⟩
  rw [candidate,root_unique hN (root_spec hN (hb ▸ B.order_pos) h0) h,← hb]
  rfl

open Cuts

/-- On graph cut sums, projection cannot introduce a p₀. Each component
has positive size, and any nonzero projected index is a positive quotient. -/
theorem theta_project_U_mem (B x : RTree) :
    theta B (project B.order x.U) ∈ AlgebraOf B := by
  obtain ⟨G,hG⟩ := exists_model x
  rw [← hG.cut_U, cutU, map_sum, map_sum]
  apply Subalgebra.sum_mem
  intro s _
  rw [mon, map_prod, map_prod]
  apply Subalgebra.prod_mem
  intro c hc
  obtain ⟨u,hu⟩ := mem_blocks.mp hc
  have hc' : 0 < c.card := Finset.card_pos.mpr ⟨u,by rw [← hu]; exact mem_block.mpr .rfl⟩
  rw [project_p]
  split
  · rename_i hd
    have hi := Nat.div_pos (Nat.le_of_dvd hc' hd) B.order_pos
    rw [theta_p]
    exact Algebra.subset_adjoin (s:=Set.range fun i : ℕ => q B (i+1))
      ⟨c.card/B.order - 1,congrArg (q B) (Nat.sub_add_cancel hi)⟩
  rw [map_zero]
  exact (AlgebraOf B).zero_mem

theorem candidate_valid_mem {x B : RTree} {n b N : ℕ} (hb : B.order = b)
    (he : B.L = candidate n b N x.U) :
    Test n b N x.U ↔ x.U ∈ AlgebraOf B := by
  rw [Test, ← he, ← hb]
  change Valid B.order B.L ∧ theta B (project B.order x.U) = x.U ↔ _
  constructor
  · intro h
    exact h.2 ▸ theta_project_U_mem B x
  exact fun h => ⟨valid_tree B,test_of_member B h⟩

theorem sound {x : RTree} {n b N : ℕ} (h : Test n b N x.U) :
    ∃ B : RTree, B.order = b ∧ B.L = candidate n b N x.U ∧ x.U ∈ AlgebraOf B := by
  obtain ⟨B,hb,he⟩ := h.1.realize
  exact ⟨B,hb,he,(candidate_valid_mem hb he).mp h⟩

theorem complete {x B : RTree} {n b N : ℕ} (hN : 0 < N) (hb : B.order = b)
    (high : ∀ i, i < b → MvPolynomial.pderiv (n-i) x.U = (wt B.P ^ N).coeff i)
    (mem : x.U ∈ AlgebraOf B) : Test n b N x.U :=
  (candidate_valid_mem hb (candidate_eq hN hb high).symm).mpr mem

/-- Exact algebraic content of the test before using any rigidity argument. -/
theorem test_iff_high_and_mem (x : RTree) {b N : ℕ} (hN : 0 < N) :
    Test x.order b N x.U ↔ ∃ B : RTree, B.order = b ∧ x.U ∈ AlgebraOf B ∧
        ∀ i, i < b → MvPolynomial.pderiv (x.order-i) x.U = (wt B.P ^ N).coeff i := by
  constructor
  · intro h
    obtain ⟨B,hb,he,hm⟩ := sound h
    have ep : wt B.P = truncatedRoot N b (data x.order x.U) := by
      rw [L,hb,candidate] at he
      have eq := congrArg (reflect b) he
      rwa [reflect_reflect,reflect_reflect] at eq
    refine ⟨B,hb,hm,?_⟩
    rw [ep]
    exact fun i hi => ((root_spec hN (hb ▸ B.order_pos) (data_zero x)).2.2 i hi).symm
  rintro ⟨B,hb,hm,hh⟩
  exact complete hN hb hh hm

end StanleyRed.RootTest
