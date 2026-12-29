import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Counting the edges whose far side is divisible by the block size. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree

def tally (b : ℕ) (s : Multiset (ℕ × ℕ)) : ℕ × ℕ :=
  ((s.map Prod.fst).sum + 1, (s.map fun t => t.2 + if b ∣ t.1 then 1 else 0).sum)

def score (b : ℕ) (x : RTree) := (fold (tally b) x).2

theorem tally_order (b : ℕ) (x : RTree) : (fold (tally b) x).1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node, order_node]
    simp only [tally, total, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl ih

theorem score_node (b : ℕ) (s : Multiset RTree) :
    score b (node s) = (s.map fun y => score b y + if b ∣ y.order then 1 else 0).sum := by
  simp only [score, fold_node, tally, Multiset.map_map, Function.comp_def, tally_order]

theorem score_graft (b : ℕ) (x y : RTree) :
    score b (graftR x y) = score b x + score b y + if b ∣ y.order then 1 else 0 := by
  have h := score_node b x.children
  rw [node_children] at h
  rw [graftR, score_node, Multiset.map_cons, Multiset.sum_cons, ← h]
  omega

theorem score_one (x : RTree) : score 1 x = x.order - 1 := by
  induction x using graft_induction with
  | h => simp [score_node]
  | k x y hx hy =>
    rw [score_graft, hx, hy, ite_eq_left (one_dvd _), order_graftR]
    have := x.order_pos
    have := y.order_pos
    omega

def values (b : ℕ) (a z : ℚ) : R →ₐ[ℚ] ℚ :=
  MvPolynomial.aeval fun i => if b ∣ i then a * z ^ i else 0

@[simp] theorem values_p (b : ℕ) (a z : ℚ) (i : ℕ) :
    values b a z (p i) = if b ∣ i then a * z ^ i else 0 :=
  MvPolynomial.aeval_X _ _

theorem layer_vanish (b : ℕ) (a z : ℚ) (f : R) {i : ℕ} (h : ¬ b ∣ i) :
    values b a z (layer f i) = 0 := by
  induction f using MvPolynomial.induction_on generalizing i with
  | C r =>
    have hn : i ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    simp [layer, wt, algebraMap_apply, MvPolynomial.algebraMap_eq, coeff_C, hn]
  | add f g hf hg =>
    rw [show layer (f+g) i = layer f i + layer g i by simp [layer],
      map_add, hf h, hg h, add_zero]
  | mul_X f j hf =>
    rw [layer_mul_p]
    split
    · rename_i hj
      rw [map_mul, values_p]
      split
      · rename_i hd
        rw [hf (mt (Nat.dvd_sub_iff_left hj hd).mp h), zero_mul]
      rw [mul_zero]
    rw [map_zero]

theorem values_U_L (b : ℕ) (a z : ℚ) (x : RTree) :
    values b a z x.U = if b ∣ x.order then
      a * x.L.eval₂ (values b a z).toRingHom z else 0 := by
  let φ := values b a z
  have he : x.L.eval₂ φ.toRingHom z =
      ∑ i ∈ Finset.range (x.order+1), φ (x.L.coeff i) * z ^ i := by
    conv_lhs => rw [as_sum_range_C_mul_X_pow' _ (show x.L.natDegree < x.order+1 by
      rw [L_degree]; omega)]
    rw [eval₂_eq_eval_map, Polynomial.map_sum, eval_finsetSum]
    simp [φ]
  rw [← closeP_L, closeP_sum _ (n:=x.order+1) (by rw [L_degree]; omega), map_sum, he,
    Finset.mul_sum]
  have van (i : ℕ) (hi : i ∈ Finset.range (x.order+1)) (h : ¬ b ∣ x.order-i) :
      φ (x.L.coeff i) = 0 := by
    have hil : i ≤ x.order := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [L, coeff_reflect, revAt_le hil]
    exact layer_vanish b a z x.P h
  split
  · rename_i hx
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [map_mul, values_p]
    split
    · unfold φ; ring
    rename_i h
    have hn := van i hi (mt (Nat.dvd_sub_iff_right (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi)) hx).mp h)
    rw [hn, mul_zero, zero_mul, mul_zero]
  rename_i hx
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_mul, values_p]
  split
  · rename_i h
    have hn := van i hi (mt (Nat.dvd_sub_iff_left (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi)) h).mp hx)
    exact mul_eq_zero_of_left hn _
  rw [mul_zero]

theorem values_L (b : ℕ) (a z : ℚ) (x : RTree) :
    x.L.eval₂ (values b a z).toRingHom z = z ^ x.order * (1+a) ^ score b x := by
  induction x using graft_induction with
  | h => simp [score_node]
  | k x y hx hy =>
    rw [score_graft, order_graftR, L_graftR, eval₂_mul, hx, D_eq, eval₂_add, hy, eval₂_C,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, values_U_L, hy, pow_add, pow_add,
      pow_add]
    split <;> ring

theorem values_U (b : ℕ) (a z : ℚ) (x : RTree) (h : b ∣ x.order) :
    values b a z x.U = a * (z ^ x.order * (1+a) ^ score b x) := by
  rw [values_U_L, ite_eq_left h, values_L]

def allVal (a : ℚ) := values 1 a 1
@[simp] theorem allVal_p (a : ℚ) (i : ℕ) : allVal a (p i) = a := by simp [allVal]

theorem allVal_U (a : ℚ) (x : RTree) :
    allVal a x.U = a * (1+a) ^ (x.order-1) := by
  simp [allVal, values_U _ _ _ x (one_dvd _), score_one]

theorem allVal_closeP (a : ℚ) (f : R[X]) :
    allVal a (closeP f) = a * f.eval₂ (allVal a).toRingHom 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, eval₂_add, mul_add, hf, hg]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, closeP_C_mul_X_pow, map_mul, allVal_p, eval₂_mul,
      eval₂_C, eval₂_pow, eval₂_X, one_pow, mul_one, mul_comm]
    rfl

theorem allVal_q (a : ℚ) (B : RTree) (i : ℕ) :
    allVal a (q B i) = a * ((1+a) ^ (B.order-1)) ^ i := by
  rw [q, allVal_closeP, eval₂_pow, allVal, values_L, score_one, one_pow, one_mul]

theorem split_eval (B : RTree) (f : R) :
    let b := B.order
    let a := (2:ℚ)^b - 1
    allVal a (theta B (project b f)) = values b a (2^(b-1)) f := by
  intro b a
  have he : (allVal a).comp ((theta B).comp (project b)) = values b a (2^(b-1)) := by
    apply MvPolynomial.algHom_ext
    intro i
    change allVal a (theta B (project b (p i))) = values b a (2^(b-1)) (p i)
    rw [project_p, values_p]
    split
    · rename_i h
      rw [theta_p, allVal_q, show 1+a=(2:ℚ)^b by dsimp [a]; ring, ← pow_mul (2:ℚ) b (B.order-1),
        show b*(B.order-1)=(b-1)*b by apply Nat.mul_comm, pow_mul, ← pow_mul _ b,
        Nat.mul_div_cancel' h]
    rw [map_zero, map_zero]
  exact DFunLike.congr_fun he f

theorem score_of_member (B x : RTree) {N : ℕ} (hn : x.order = B.order * N)
    (hm : x.U ∈ AlgebraOf B) : score B.order x + 1 = N := by
  let b := B.order
  let a := (2:ℚ)^b - 1
  have h : allVal a (theta B (project b x.U)) = values b a (2^(b-1)) x.U :=
    split_eval B x.U
  have hd : b ∣ x.order := ⟨N, hn⟩
  have hb : 0 < b := B.order_pos
  have ha : a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) hb.ne'))
  rw [test_of_member B hm, values_U _ _ _ _ hd, allVal_U] at h
  have h' := mul_left_cancel₀ ha h
  rw [show 1+a=(2:ℚ)^b by dsimp [a]; ring, ← pow_mul, ← pow_mul, ← pow_mul,
    ← pow_add, pow_right_inj₀ (by norm_num) (by norm_num)] at h'
  have hx := x.order_pos
  rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one, Nat.one_mul] at h'
  change x.order = b * N at hn
  have hnn : x.order = b * (score b x + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have he := Nat.mul_le_mul_right x.order hb
    rw [Nat.one_mul] at he
    have hf := Nat.mul_le_mul_left b hx
    rw [Nat.mul_one] at hf
    omega
  exact Nat.eq_of_mul_eq_mul_left hb (hnn.symm.trans hn)

end StanleyRed.Decoration
