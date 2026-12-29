import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Divisible

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A cut with two large non-divisible sides contradicts membership.
The proof uses nonnegative evaluations instead of a monomial order. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree

def PositiveAt (φ : R →ₐ[ℚ] ℚ) (f : R[X]) : Prop := ∀ i, 0 ≤ φ (f.coeff i)

variable {φ : R →ₐ[ℚ] ℚ} {f g : R[X]}

theorem PositiveAt.mul (hf : PositiveAt φ f) (hg : PositiveAt φ g) :
    PositiveAt φ (f*g) := by
  intro i
  rw [coeff_mul, map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_mul]
  exact mul_nonneg (hf _) (hg _)

theorem PositiveAt.close (hf : PositiveAt φ f) (hp : ∀ i, 0 ≤ φ (p i)) :
    0 ≤ φ (closeP f) := by
  rw [closeP_sum f (Nat.lt_succ_self _), map_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  rw [map_mul]
  exact mul_nonneg (hf _) (hp _)

theorem positive_L (hp : ∀ i, 0 ≤ φ (p i)) (x : RTree) : PositiveAt φ x.L := by
  induction x using graft_induction with
  | h =>
    intro i
    rw [L_single, coeff_X]
    split <;> simp
  | k x y hx hy =>
    rw [L_graftR]
    apply hx.mul
    intro i
    rw [D_eq, coeff_add, coeff_C, map_add]
    apply add_nonneg (hy i)
    split
    · rw [← closeP_L]
      exact hy.close hp
    rw [map_zero]

theorem U_ge_atom (hp : ∀ i, 0 ≤ φ (p i)) (x : RTree) :
    φ (p x.order) ≤ φ x.U := by
  rw [← closeP_L, closeP_sum _ (n:=x.order+1) (by rw [L_degree]; omega), map_sum]
  have h (i : ℕ) (_ : i ∈ Finset.range (x.order+1)) : 0 ≤ φ (x.L.coeff i * p i) := by
    rw [map_mul]
    exact mul_nonneg (positive_L hp x _) (hp _)
  have ht := Finset.single_le_sum h (Finset.mem_range.mpr (Nat.lt_succ_self _))
  have hl := x.L_monic.coeff_natDegree
  rw [L_degree] at hl
  rwa [hl, one_mul] at ht

theorem U_graft (x y : RTree) :
    (graftR x y).U = closeP (x.L * y.L) + x.U * y.U := by
  rw [← closeP_L, L_graftR, D_eq, mul_add, map_add, mul_comm x.L (C _),
    closeP_C_mul, closeP_L, mul_comm y.U]

theorem U_ge_cut (hp : ∀ i, 0 ≤ φ (p i)) (x y : RTree) :
    φ (p x.order) * φ (p y.order) ≤ φ (graftR x y).U := by
  rw [U_graft, map_add, map_mul φ x.U y.U]
  have ht := ((positive_L hp x).mul (positive_L hp y)).close hp
  exact le_trans (mul_le_mul (U_ge_atom hp x) (U_ge_atom hp y) (hp _)
    ((hp _).trans (U_ge_atom hp x))) (le_add_of_nonneg_left ht)

def paint (b : ℕ) (v : ℚ) : R →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun i => if b ∣ i then 1 else if i < b then 0 else v

theorem paint_p (b i : ℕ) (v : ℚ) :
    paint b v (p i) = if b ∣ i then 1 else if i < b then 0 else v :=
  MvPolynomial.aeval_X _ _

theorem paint_nonneg (b : ℕ) {v : ℚ} (hv : 0 ≤ v) (i : ℕ) :
    0 ≤ paint b v (p i) := by
  rw [paint_p]; split_ifs <;> simp [hv]

theorem paint_q (B : RTree) (v : ℚ) (i : ℕ) :
    paint B.order v (q B i) = 1 := by
  have hm : (B.L ^ i).map (paint B.order v).toRingHom = X ^ (B.order*i) := by
    rw [Polynomial.map_pow, isolated_L _ B, pow_mul]
    intro j hj hjb
    change paint B.order v (p j) = 0
    rw [paint_p, ite_eq_right (fun h => hjb.not_ge (Nat.le_of_dvd hj h)), ite_eq_left hjb]
  change (paint B.order v).toRingHom (closeP _) = _
  rw [closeP_power _ hm]
  change paint B.order v (p _) = _
  rw [paint_p, ite_eq_left (dvd_mul_right _ _)]

theorem paint_const (B : RTree) (v : ℚ) {u : R} (hm : u ∈ AlgebraOf B) :
    paint B.order v u = paint B.order 0 u := by
  unfold AlgebraOf at hm
  induction hm using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨i,rfl⟩ := ha; rw [paint_q, paint_q]
  | algebraMap => simp
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]

theorem large_cut (B x y : RTree) (hm : (graftR x y).U ∈ AlgebraOf B)
    (hn : B.order ∣ (graftR x y).order) (hx : B.order ≤ x.order)
    (hy : B.order ≤ y.order) : B.order ∣ y.order := by
  by_contra h
  have nx : ¬ B.order ∣ x.order := by
    intro he
    rw [order_graftR] at hn
    exact h ((Nat.dvd_add_iff_right he).mpr hn)
  let w := (graftR x y).U
  let v := paint B.order 0 w + 1
  have h₀ : 0 ≤ paint B.order 0 w :=
    (paint_nonneg _ le_rfl _).trans (U_ge_atom (paint_nonneg _ le_rfl) _)
  have hv : 1 ≤ v := le_add_of_nonneg_left h₀
  have hv' := zero_le_one.trans hv
  have ht := U_ge_cut (paint_nonneg B.order hv') x y
  rw [paint_p, paint_p, ite_eq_right nx, ite_eq_right h, ite_eq_right hx.not_gt,
    ite_eq_right hy.not_gt, paint_const B v hm] at ht
  exact (lt_add_one (paint B.order 0 w)).not_ge ((le_mul_of_one_le_right hv' hv).trans ht)

/-- The root has no branch heavier than half the tree. -/
def Balanced (x : RTree) := ∀ y ∈ x.children, y.order + y.order ≤ x.order

theorem balance (x : RTree) : ∃ y, ReRoot x y ∧ Balanced y := by
  suffices ∀ m : ℕ, ∀ z : RTree, (∀ y ∈ z.children, y.order < m) →
      ∃ w, ReRoot z w ∧ Balanced w from this _ x (fun _ h => child_lt h)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro z hz
    by_cases h : Balanced z
    · exact ⟨z,.refl _,h⟩
    unfold Balanced at h
    push Not at h
    obtain ⟨y,hy,he⟩ := h
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hy
    have ez : z = graftR (node s) y := by rw [graftR, children_node, ← hs, node_children]
    rw [ez, order_graftR] at he
    obtain ⟨w,hw,hb⟩ := ih y.order (hz y hy) (graftR y (node s)) (by
      intro a ha
      rw [graftR, children_node, Multiset.mem_cons] at ha
      rcases ha with rfl | ha
      · omega
      exact child_lt ha)
    exact ⟨w,ez.symm ▸ (ReRoot.move (node s) y).trans hw,hb⟩

inductive Far (x : RTree) : RTree → Prop
  | child {y : RTree} : y ∈ x.children → Far x y
  | down {y z : RTree} : Far x y → z ∈ y.children → Far x z

theorem Far.le_half {x y : RTree} (h : Far x y) (hb : Balanced x) :
    y.order + y.order ≤ x.order := by
  induction h with
  | child h => exact hb _ h
  | down _ hz ih => have := child_lt hz; omega

theorem Far.expose {x y : RTree} (h : Far x y) : ∃ z, ReRoot x (graftR z y) := by
  induction h with
  | @child y h =>
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem h
    exact ⟨node s, by rw [graftR, children_node, ← hs, node_children]; exact .refl _⟩
  | @down a y _ hy ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem hy
    have he : graftR a z = graftR (graftR (node s) z) y := by
      simp [graftR,hs,Multiset.cons_swap]
    exact ⟨_,he ▸ hz.trans (.move z a)⟩

theorem same_order {x y : RTree} (h : ReRoot x y) : x.order = y.order := by
  induction h with
  | refl => rfl
  | move => rw [order_graftR, order_graftR, Nat.add_comm]
  | trans _ _ a b => exact a.trans b

def Clean (b : ℕ) (x : RTree) := ∀ y, Far x y → b ≤ y.order → b ∣ y.order

theorem clean_of_member (B x : RTree) (hb : Balanced x) (hn : B.order ∣ x.order)
    (hm : x.U ∈ AlgebraOf B) : Clean B.order x := by
  intro y hy h
  have he := hy.le_half hb
  obtain ⟨z,hz⟩ := hy.expose
  have ho := same_order hz
  rw [ho] at he hn
  rw [order_graftR] at he
  exact large_cut B z y (hz.equal_U ▸ hm) hn (by omega) h

end StanleyRed.Decoration
