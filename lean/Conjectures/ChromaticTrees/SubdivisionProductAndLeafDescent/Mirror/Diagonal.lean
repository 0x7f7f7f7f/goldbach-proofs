import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Mirror.Pair

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Mirror
open Polynomial RTree

open MvPolynomial (pderiv)
variable {i j n m u v r s : ℕ} {P Q f g : R[X]} {A D B : RTree} {a b : R}

def hit (s i : ℕ) : R := if s=i then 1 else 0

theorem last_pair (hf : Top f r a) (hg : Top g s b)
    (hp : Top P n 1) (hq : Top Q m 1) (he : r+n+(s+m) = i+j) :
    (f*P).coeff i * (g*Q).coeff j = hit (r+n) i * (a*b) := by
  have hx := hf.mul hp
  have hy := hg.mul hq
  unfold hit
  split
  · rename_i e
    rw [← e,show j=s+m by omega,hx.peak,hy.peak,mul_one,mul_one,one_mul]
  · rename_i e
    rcases lt_or_gt_of_ne e with hl|hr
    · rw [coeff_eq_zero_of_natDegree_lt (hx.bound.trans_lt hl),zero_mul,zero_mul]
    rw [coeff_eq_zero_of_natDegree_lt (hy.bound.trans_lt (show s+m < j by omega)),mul_zero,zero_mul]

theorem sample_expand (i j : ℕ) (P Q : R[X]) (A D B : RTree) :
    sampleDiff i j P Q A D B =
      (B.L*P).coeff i * (sigma A D B*Q).coeff j +
      (sigma A D B*P).coeff i * (B.L*Q).coeff j +
      ((A.L-B.L)*P).coeff i * ((D.L-B.L)*Q).coeff j +
      ((D.L-B.L)*P).coeff i * ((A.L-B.L)*Q).coeff j := by
  simp only [sampleDiff,sample,sigma,sub_mul,add_mul,coeff_add,coeff_sub]
  ring

/-- The four possible top products, before summing over cut positions. -/
theorem sample_top (h : Peak A D B u v a) (hp : Top P n 1) (hq : Top Q m 1)
    (he : u+u+n+m = i+j) :
    sampleDiff i j P Q A D B =
      (hit (B.order+n) i + hit (v+n) i - 2 * hit (u+n) i) * (a*a) := by
  have hv := h.eq
  rw [sample_expand,last_pair (Top.tree B) h.mid hp hq (by omega),
    last_pair h.mid (Top.tree B) hp hq (by omega),
    last_pair h.left h.right hp hq (by omega),last_pair h.right h.left hp hq (by omega)]
  ring

/-- The path initial masses, counted at one chosen marker. -/
def tally : List RTree → ℕ → ℕ → R
  | [], x, t => hit x t
  | V::K, x, t => hit x t + tally K (x+V.order) t

theorem tally_before (K : List RTree) {x t : ℕ} (ht : t < x) : tally K x t = 0 := by
  induction K generalizing x with
  | nil => simp [tally,hit,ht.ne']
  | cons V K ih => rw [tally,ih (by omega)]; simp [hit,ht.ne']

theorem tally_after (K : List RTree) {x t : ℕ} (ht : x + mass K < t) : tally K x t = 0 := by
  induction K generalizing x with
  | nil => rw [mass] at ht; simp [tally,hit,show x ≠ t by omega]
  | cons V K ih =>
    rw [mass] at ht
    rw [tally,ih (by omega)]
    simp [hit,show x ≠ t by omega]

theorem tally_first (K : List RTree) (x : ℕ) : tally K x x = 1 := by
  cases K with
  | nil => simp [tally,hit]
  | cons V K =>
    rw [tally,tally_before K (by have := V.order_pos; omega)]
    simp [hit]

theorem tally_last (K : List RTree) (x : ℕ) : tally K x (x+mass K) = 1 := by
  induction K generalizing x with
  | nil => simp [tally,mass,hit]
  | cons V K ih =>
    rw [mass,← Nat.add_assoc,tally,ih]
    simp [hit,show x ≠ x + V.order + mass K by have := V.order_pos; omega]

theorem tally_simple (K : List RTree) (x t : ℕ) : tally K x t = 0 ∨ tally K x t = 1 := by
  induction K generalizing x with
  | nil => by_cases h : x=t <;> simp [tally,hit,h]
  | cons V K ih =>
    by_cases h : x=t
    · subst t; exact Or.inr (tally_first _ _)
    rw [tally,show hit x t = 0 by simp [hit,h],zero_add]
    exact ih _

def score (K : List RTree) (g u v n i : ℕ) : R :=
  tally K (g+n) i + tally K (v+n) i - 2 * tally K (u+n) i

theorem score_cons (V : RTree) (K : List RTree) (g u v n i : ℕ) :
    score (V::K) g u v n i =
      (hit (g+n) i + hit (v+n) i - 2 * hit (u+n) i) +
      score K g u v (n+V.order) i := by
  simp only [score,tally,Nat.add_assoc]
  ring

theorem axis_mark (h : Peak A D B u v a) (hs : Small A D B u) (hi : u ≤ i) (hj : u ≤ j)
    (K : List RTree) (hp : Top P n 1) (hf : Good i j n P)
    (he : u+u+n+mass K = i+j) :
    pderiv j (pderiv i (splitDiff K P A D B)) =
      (score K B.order u v n i + score K B.order u v n j) * (a*a) := by
  induction K generalizing P n with
  | nil =>
    rw [mass] at he
    rw [splitDiff_nil,blockDiff_pair h hs hi hj hf Good.one (by have := h.high; omega),
      sample_top h hp Top.one he,sample_top h hp Top.one (by omega),← add_mul]
    rfl
  | cons V K ih =>
    have e := blockDiff_pair h hs hi hj hf (good_right (V::K))
      (by have := h.high; omega)
    rw [splitDiff_cons,map_add,map_add,e,
      sample_top h hp (right_top (V::K)) he,
      sample_top h hp (right_top (V::K)) (by omega),score_cons,score_cons]
    have hp' : Top (P*V.L) (n+V.order) 1 := by simpa only [one_mul] using hp.mul (Top.tree V)
    rw [ih hp' (hf.mul (Good.L V)) (by rw [mass] at he; omega)]
    ring

theorem score_ne (h : Peak A D B u v a) (K : List RTree) :
    score K B.order u v 0 u + score K B.order u v 0 (u+mass K) ≠ 0 := by
  have hu := h.lt
  have hv := h.eq
  unfold score
  simp only [Nat.add_zero,tally_first,tally_last,
    tally_before K hu,tally_after K (by omega : v+mass K < u+mass K)]
  rcases tally_simple K v u with h₁|h₁ <;>
    rcases tally_simple K B.order (u+mass K) with h₂|h₂ <;>
    rw [h₁,h₂] <;> norm_num

theorem must_peel {K : List RTree} (h : Peak A D B u v a) (he : discrepancy K A D B = 0) :
    ¬ Small A D B u := by
  intro hs
  have hz := only_separate h hs he
  rw [axis_mark h hs le_rfl (Nat.le_add_right _ _) K Top.one Good.one (by omega)] at hz
  exact (mul_ne_zero (score_ne h K) (mul_ne_zero h.ne h.ne)) hz

end StanleyRed.Mirror
