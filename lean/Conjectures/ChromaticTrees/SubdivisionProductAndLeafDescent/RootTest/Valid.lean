import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.RootTest
open RTree Polynomial
open scoped Classical

/-- The factor contributed by a nonempty child: its open polynomial plus
the closure of that polynomial. -/
def factor (E : R[X]) : R[X] := E + C (closeP E)

theorem factor_tree (x : RTree) : factor x.L = x.D := by rw [factor, closeP_L, D_eq]

/-- A purely polynomial certificate. It starts from the leaf, and at each
step splits off a nonempty child by exact multiplication in R[X]. -/
inductive Valid : ℕ → R[X] → Prop
  | leaf : Valid 1 X
  | join {i j : ℕ} {E F : R[X]} : Valid i E → Valid j F → Valid (i+j) (E * factor F)

theorem valid_tree (B : RTree) : Valid B.order B.L := by
  induction B using graft_induction with
  | h => simpa using Valid.leaf
  | k x y hx hy =>
    rw [order_graftR, L_graftR, ← factor_tree]
    exact hx.join hy

theorem Valid.realize {b : ℕ} {E : R[X]} (h : Valid b E) :
    ∃ B : RTree, B.order = b ∧ B.L = E := by
  induction h with
  | leaf => exact ⟨node 0, by simp, by simp⟩
  | join _ _ h k =>
    obtain ⟨x,rfl,rfl⟩ := h
    obtain ⟨y,rfl,rfl⟩ := k
    exact ⟨graftR x y,order_graftR x y,by rw [L_graftR,factor_tree]⟩

theorem L_injective : Function.Injective RTree.L := by
  intro x y h
  have he : x.order = y.order := by rw [← L_degree, ← L_degree y, h]
  rw [L,L,he] at h
  have e := congrArg (reflect y.order) h
  rw [reflect_reflect,reflect_reflect] at e
  exact P_injective (by rw [← wt_one x.P,← wt_one y.P,e])

theorem valid_iff {b : ℕ} {E : R[X]} :
    Valid b E ↔ ∃! B : RTree, B.order = b ∧ B.L = E := by
  constructor
  · intro h
    obtain ⟨B,rfl,rfl⟩ := h.realize
    exact ⟨B,⟨rfl,rfl⟩,fun _ hx => L_injective hx.2⟩
  rintro ⟨B,⟨rfl,rfl⟩,_⟩
  exact valid_tree _

/-- Integer coefficients in the block variables p_i. -/
def integerRing : Subring R := (MvPolynomial.map (Int.castRingHom ℚ)).range

def Integral (E : R[X]) := ∀ i : ℕ, E.coeff i ∈ integerRing

theorem Integral.close {E : R[X]} (h : Integral E) : closeP E ∈ integerRing := by
  rw [closeP_sum E (Nat.lt_succ_self _)]
  apply integerRing.sum_mem
  intro i _
  exact integerRing.mul_mem (h i) ⟨_,MvPolynomial.map_X _ i⟩

theorem Integral.factor {E : R[X]} (h : Integral E) : Integral (RootTest.factor E) := by
  intro i
  rw [RootTest.factor,coeff_add,coeff_C]
  apply integerRing.add_mem (h i)
  split
  · exact h.close
  exact integerRing.zero_mem

theorem Integral.mul {E F : R[X]} (h : Integral E) (k : Integral F) : Integral (E*F) := by
  intro i
  rw [coeff_mul]
  exact integerRing.sum_mem (fun z _ => integerRing.mul_mem (h z.1) (k z.2))

theorem Valid.integral {b : ℕ} {E : R[X]} (h : Valid b E) : Integral E := by
  induction h with
  | leaf =>
    intro i
    rw [coeff_X]
    split
    · exact integerRing.one_mem
    exact integerRing.zero_mem
  | join _ _ h k => exact h.mul k.factor

/-- The top variable occurs exactly once and with coefficient one. -/
def Top (b : ℕ) (Q : R[X]) : Prop :=
  ∃ T : R[X], (∀ i, Below b (T.coeff i)) ∧ Q = C (p b) + T

theorem coeff_low (x : RTree) (i : ℕ) : Below x.order (x.L.coeff i) := by
  rcases i.eq_zero_or_pos with rfl | hi
  · rw [L_coeff_zero]
    exact fun φ _ => map_zero φ
  by_cases h : i ≤ x.order
  · rw [L, coeff_reflect,revAt_le h]
    exact layer_below _ (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (by rw [L_degree]; omega)]
  exact fun φ _ => map_zero φ

theorem Valid.top {b : ℕ} {E : R[X]} (h : Valid b E) : Top b (factor E) := by
  obtain ⟨B,rfl,rfl⟩ := h.realize
  obtain ⟨t,ht,e⟩ := B.U_top
  refine ⟨B.L+C t, ?_, ?_⟩
  · intro i φ hφ
    rw [coeff_add, coeff_C, map_add,coeff_low B i φ hφ]
    split
    · rw [ht φ hφ]
    rw [map_zero]
  rw [factor, closeP_L,e,map_add,add_left_comm]

theorem Valid.weight {b : ℕ} {E : R[X]} (h : Valid b E) (i : ℕ) (hi : i ≤ b) :
    Pure (b - i) (E.coeff i) := by
  obtain ⟨B,rfl,rfl⟩ := h.realize
  rw [L,coeff_reflect,revAt_le hi]
  exact layer_pure _ _

/-- The simultaneous version of the certificate. Each checked factor has
smaller positive order, a unique top variable and the right closure. -/
def FactorCheck (b : ℕ) (E : R[X]) : Prop :=
  E.Monic ∧ E.natDegree = b ∧ E.coeff 0 = 0 ∧ Integral E ∧
  (∀ i ≤ b, Pure (b-i) (E.coeff i)) ∧
  ∃ s : Multiset (ℕ × R[X]),
    b = (s.map Prod.fst).sum + 1 ∧ E = X * (s.map (fun z => factor z.2)).prod ∧
    ∀ z ∈ s, 0 < z.1 ∧ z.1 < b ∧ Valid z.1 z.2 ∧ Top z.1 (factor z.2) ∧
      (factor z.2).coeff 0 = closeP z.2 ∧ factor z.2 - C ((factor z.2).coeff 0) = z.2

theorem valid_product (s : Multiset (ℕ × R[X])) (h : ∀ z ∈ s, Valid z.1 z.2) :
    Valid ((s.map Prod.fst).sum + 1) (X * (s.map (fun z => factor z.2)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simpa using Valid.leaf
  | @cons z s ih =>
    have hk := (ih (fun y hy => h y (by simp [hy]))).join (h z (by simp))
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,Multiset.prod_cons,
      show z.1 + (s.map Prod.fst).sum + 1 = (s.map Prod.fst).sum + 1 + z.1 by omega,
      mul_comm (factor z.2),← mul_assoc]
    exact hk

theorem factor_check_iff {b : ℕ} {E : R[X]} : FactorCheck b E ↔ Valid b E := by
  constructor
  · rintro ⟨_,_,_,_,_,s,hb,he,h⟩
    rw [hb,he]
    exact valid_product s (fun z hz => (h z hz).2.2.1)
  intro h
  obtain ⟨B,rfl,rfl⟩ := h.realize
  refine ⟨B.L_monic,B.L_degree,B.L_coeff_zero,h.integral,h.weight,
    B.children.map (fun D => (D.order,D.L)),?_,?_,?_⟩
  · simpa [Multiset.map_map,Function.comp_def,total] using B.total_children.symm
  · simp [Multiset.map_map,factor_tree,L_eq B]
  intro z hz
  obtain ⟨D,hd,rfl⟩ := Multiset.mem_map.mp hz
  refine ⟨D.order_pos,child_lt hd,valid_tree D,(valid_tree D).top,?_,?_⟩
  · simp [factor]
  simp [factor]

end StanleyRed.RootTest
