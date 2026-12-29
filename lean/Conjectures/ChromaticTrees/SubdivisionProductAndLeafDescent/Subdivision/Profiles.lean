import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Cuts

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def mono (s : Bag) : R := (s.map p).prod

@[simp] theorem mono_zero : mono 0 = 1 := by simp [mono]

@[simp] theorem mono_cons (i : ℕ) (s : Bag) :
    mono (i ::ₘ s) = p i * mono s := by simp [mono]

@[simp] theorem mono_add (s t : Bag) : mono (s+t) = mono s * mono t := by simp [mono]

theorem mono_is_monomial (s : Bag) : mono s = MvPolynomial.monomial s.toFinsupp 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | cons i s ih =>
    rw [mono_cons,ih,← Multiset.singleton_add,add_comm ({i} : Bag),Multiset.toFinsupp_add,
      Multiset.toFinsupp_singleton,MvPolynomial.monomial_add_single,pow_one,mul_comm]

theorem mono_pure (s : Bag) : Pure s.sum (mono s) := by
  induction s using Multiset.induction_on with
  | empty => simp [Pure]
  | cons i s ih =>
    unfold Pure at *
    rw [mono_cons,Multiset.sum_cons,map_mul,wt_p,ih,map_mul,mul_mul_mul_comm,pow_add]

theorem complete_mono {x : RTree} {a : State} (h : a ∈ cuts x) :
    complete x.order (mono a.2) = mono (close a) := by
  obtain ⟨hp,_,hm⟩ := valid h
  rw [complete,Finset.sum_eq_single_of_mem a.2.sum (Finset.mem_range.mpr (by omega))]
  · rw [layer,mono_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,
      show x.order - a.2.sum = a.1 by omega,close,mono_cons]
  intro i _ hi
  rw [layer,mono_pure,Polynomial.coeff_C_mul_X_pow,ite_eq_right hi,mul_zero]

theorem complete_run (x : RTree) (n : ℕ) (f : State → R) :
    complete n (run x f) = run x (fun a => complete n (f a)) := by
  unfold run
  induction cuts x using Multiset.induction_on with
  | empty => simp [complete,layer]
  | cons a s ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,← ih]
    simp [complete,layer,mul_add,Finset.sum_add_distrib]

theorem complete_closed {x : RTree} (h : x.P = run x fun a => mono a.2) :
    x.U = run x fun a => mono (close a) := by
  rw [U,h,complete_run]
  exact run_congr fun _ ha => complete_mono ha

theorem expansion_P (x : RTree) : x.P = run x fun a => mono a.2 := by
  induction x using branch_ind with
  | single => simp [tip,cuts,run]
  | graft x y ih jh =>
    have h : (branch x y).P = x.P * (y.P + y.U) := by
      rw [branch,P_node,forest_cons,Q_eq,mul_comm]
      rfl
    rw [h,ih,complete_closed jh,jh,run_branch,← run_add,← run_right]
    apply run_congr
    intro a _
    rw [← run_left]
    apply run_congr
    intro c _
    simp [keep,drop,mul_add]

theorem expansion_U (x : RTree) : x.U = run x fun a => mono (close a) :=
  complete_closed (expansion_P x)

/-- Unrooted partition profile, with one occurrence per edge subset. -/
def profile (x : RTree) : Multiset Bag := (cuts x).map close

def coefficient (u : R) (l : Bag) : ℚ := u.coeff l.toFinsupp

theorem coefficient_sum (t : Multiset Bag) (l : Bag) :
    coefficient ((t.map mono).sum) l = t.count l := by
  induction t using Multiset.induction_on with
  | empty => simp [coefficient]
  | cons i t ih =>
    unfold coefficient at *
    rw [Multiset.map_cons,Multiset.sum_cons,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih,mono_is_monomial,
      MvPolynomial.coeff_monomial,Multiset.count_cons]
    by_cases hi : i = l
    · simp [hi,add_comm]
    simp [hi,Ne.symm hi]

theorem coefficient_U (x : RTree) (l : Bag) :
    coefficient x.U l = (profile x).count l := by
  rw [← coefficient_sum,expansion_U]
  simp only [run,profile,Multiset.map_map,Function.comp_def]

theorem profile_iff {x y : RTree} : profile x = profile y ↔ x.U = y.U := by
  constructor
  · intro h
    rw [expansion_U,expansion_U]
    have e := congrArg (fun t : Multiset Bag => (t.map mono).sum) h
    simpa only [run,profile,Multiset.map_map,Function.comp_def] using e
  intro h
  refine Multiset.ext.mpr fun l => ?_
  have e := (coefficient_U x l).symm.trans ((congrArg (fun u => coefficient u l) h).trans
    (coefficient_U y l))
  exact Nat.cast_injective e

theorem valid_profile {x : RTree} {l : Bag} (h : l ∈ profile x) :
    (∀ i ∈ l, 0 < i) ∧ l.sum = x.order := by
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp h
  obtain ⟨hp,hq,hw⟩ := valid ha
  refine ⟨fun i hi => ?_, by simpa only [close,Multiset.sum_cons] using hw⟩
  exact (Multiset.mem_cons.mp hi).elim (fun e => e.symm ▸ hp) (hq i)

end StanleyRed.Subdivision
