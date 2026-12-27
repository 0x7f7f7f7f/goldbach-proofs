import Mathlib
import Conjectures.Bsd.LinearCutoffOrderTable

/-!
# Sharp recovery from finite Euler products

The signed prerequisite supplies the elliptic factor bound, the uniform
remainder for the prime product and a nontrivial value.  The estimates
below allow arbitrary residual masks. The extremal interpolation and
mask lemmas do not depend on the elliptic input.

Related interpolation estimates include Kondo, Mori and Movassagh,
arXiv:2102.01960, Lemmas 5 and 7. See also Bos, Ma’u and Waldron,
Extremal Growth of Polynomials, the remark after Corollary 2.3,
for the norm on fixed nodes. This proof treats every allowed budget,
including a single row attaining the lower bounds on all radii.
-/

noncomputable section
namespace RobustGrid

open Finset

def u (M i : ℕ) : ℂ := 3 + (i : ℂ) / (M : ℂ)

lemma u_norm {M i : ℕ} (hi : i < M) : ‖u M i‖ ≤ 4 := by
  have hM : 0 < M := Nat.zero_lt_of_lt hi
  have h : (i : ℝ) / M ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)
  refine (norm_add_le ..).trans ?_
  rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
  norm_num
  linarith

/-- Removing grid points can only increase the gaps between surviving indices. -/
private lemma spacing {k : ℕ → ℕ} (hk : StrictMono k) (i j : ℕ) :
    ‖(i : ℂ) - j‖ ≤ ‖(k i : ℂ) - k j‖ := by
  have aux (a b : ℕ) (h : b ≤ a) : ‖(a : ℂ) - b‖ ≤ ‖(k a : ℂ) - k b‖ := by
    rw [← Nat.cast_sub h, ← Nat.cast_sub (hk.monotone h),
      Complex.norm_natCast, Complex.norm_natCast]
    have gap := hk.add_le_nat (a - b) b
    rw [Nat.sub_add_cancel h] at gap
    exact_mod_cast (show a - b ≤ k a - k b by omega)
  rcases le_total j i with h | h
  · exact aux i j h
  · rw [norm_sub_rev, norm_sub_rev (k i : ℂ)]
    exact aux j i h

private lemma weight_bound {M d i : ℕ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hkm : ∀ j ∈ range (d + 1), k j < M) (hi : i ∈ range (d + 1))
    {x : ℂ} (hx : ‖x‖ ≤ 2) :
    ‖(Lagrange.basis (range (d + 1)) (u M ∘ k) i).eval x‖ ≤
      (6 * (M : ℝ)) ^ d / d.factorial * (d.choose i : ℝ) := by
  have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
  have den : (i.factorial : ℝ) * (d - i).factorial ≤
      ∏ j ∈ (range (d + 1)).erase i, ‖(k i : ℂ) - k j‖ := by
    rw [← CutGrid.grid_den, Nat.add_sub_of_le hi']
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => spacing hk i j)
  have num : (∏ j ∈ (range (d + 1)).erase i, ‖x - u M (k j)‖ * (M : ℝ)) ≤
      (6 * (M : ℝ)) ^ d := by
    have card : ((range (d + 1)).erase i).card = d := by
      rw [card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
    refine (prod_le_prod₀ (fun _ _ => by positivity)
      (g := fun _ => 6 * (M : ℝ)) ?_).trans_eq (by rw [prod_const, card])
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (norm_sub_le ..).trans (by linarith [u_norm (hkm j (mem_of_mem_erase hj))])
  have value (j : ℕ) :
      ‖(Lagrange.basisDivisor (u M (k i)) (u M (k j))).eval x‖ =
        ‖x - u M (k j)‖ * (M : ℝ) / ‖(k i : ℂ) - k j‖ := by
    have gap : u M (k i) - u M (k j) = ((k i : ℂ) - k j) / M := by
      unfold u
      rw [sub_div, add_sub_add_left_eq_sub]
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, norm_mul, gap, norm_div,
      Complex.norm_natCast, inv_div]
    ring
  rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
  simp_rw [Function.comp_apply, value]
  rw [prod_div_distrib]
  refine (div_le_div₀ (by positivity) num (by positivity) den).trans_eq ?_
  have fac : (d.factorial : ℝ) =
      (d.choose i : ℝ) * i.factorial * (d - i).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hi').symm
  have cp : 0 < (d.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  rw [fac]
  field_simp

private lemma scale {M d r : ℕ} (hr : M ≤ r * (d + 1)) :
    (6 * (M : ℝ)) ^ d / d.factorial * 2 ^ d ≤ 3 * (36 * (r : ℝ)) ^ d := by
  have hM : (M : ℝ) ≤ r * ((d : ℝ) + 1) := by exact_mod_cast hr
  have hexp : Real.exp ((d : ℝ) + 1) ≤ 3 * (3 : ℝ) ^ d := by
    rw [Real.exp_add, ← mul_one (d : ℝ), Real.exp_nat_mul, mul_comm]
    have exp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact mul_le_mul exp1 (pow_le_pow_left₀ (by positivity) exp1 d) (by positivity) (by norm_num)
  calc
    _ ≤ (6 * (r * ((d : ℝ) + 1))) ^ d / d.factorial * 2 ^ d := by gcongr
    _ = (12 * (r : ℝ)) ^ d * (((d : ℝ) + 1) ^ d / d.factorial) := by
      rw [show (12 : ℝ) = 6 * 2 by norm_num]
      simp only [mul_pow]
      ring
    _ ≤ (12 * (r : ℝ)) ^ d * (3 * 3 ^ d) := mul_le_mul_of_nonneg_left
      ((Real.pow_div_factorial_le_exp _ (by positivity) d).trans hexp) (by positivity)
    _ = _ := by
      rw [show (36 : ℝ) = 12 * 3 by norm_num]
      simp only [mul_pow]
      ring

/-- Any increasing choice of `d + 1` points on the grid controls the polynomial
on the disk of radius two. The bound depends only on the sampling ratio. -/
theorem grid (d M r : ℕ) (hm : 0 < M) (hr : M ≤ r * (d + 1))
    (k : ℕ → ℕ) (hk : StrictMono k) (hkm : ∀ i ∈ range (d + 1), k i < M)
    (P : Polynomial ℂ) (hp : P.natDegree ≤ d) (ε : ℝ) (he : 0 ≤ ε)
    (hy : ∀ i ∈ range (d + 1), ‖P.eval (u M (k i))‖ ≤ ε) (x : ℂ) (hx : ‖x‖ ≤ 2) :
    ‖P.eval x‖ ≤ 3 * (36 * (r : ℝ)) ^ d * ε := by
  have inj : Function.Injective (u M ∘ k) := by
    intro i j h
    apply hk.injective
    have hM : (M : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    exact_mod_cast (div_left_inj₀ hM).mp (add_left_cancel h)
  have hd : P.degree < ((range (d + 1)).card : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h := congrArg (Polynomial.eval x) (Lagrange.eq_interpolate inj.injOn hd)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  rw [h]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scale hr) he)
  have choose : (2 : ℝ) ^ d = ∑ i ∈ range (d + 1), (d.choose i : ℝ) := by
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  rw [choose, mul_sum, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, mul_comm]
  exact mul_le_mul (weight_bound hk hkm hi hx) (hy i hi) (norm_nonneg _) (by positivity)

end RobustGrid
end


namespace ExtremalGrid
noncomputable section

open Finset RobustGrid

def last (M d i : ℕ) := M - (d + 1) + i

def radius (M d : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range (d + 1), ‖(Lagrange.basis (range (d + 1)) (u M ∘ last M d) i).eval (1 - (a : ℂ))‖

/-- Each gap in the final consecutive block is at most the corresponding
gap in any strictly increasing sequence of indices. -/
private lemma gaps {M d : ℕ} {k : ℕ → ℕ} (hk : StrictMono k) (i j : ℕ) :
    ‖(last M d i : ℂ) - last M d j‖ ≤ ‖(k i : ℂ) - k j‖ := by
  have aux (s t : ℕ) (h : t ≤ s) :
      ‖(last M d s : ℂ) - last M d t‖ ≤ ‖(k s : ℂ) - k t‖ := by
    have g := hk.add_le_nat (s - t) t
    rw [Nat.sub_add_cancel h] at g
    unfold last
    rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub,
      ← Nat.cast_sub h, ← Nat.cast_sub (hk.monotone h),
      Complex.norm_natCast, Complex.norm_natCast]
    exact_mod_cast (show s - t ≤ k s - k t by omega)
  rcases le_total j i with h | h
  · exact aux i j h
  · rw [norm_sub_rev, norm_sub_rev (k i : ℂ)]
    exact aux j i h

private lemma endpoint (M i : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ‖1 - (a : ℂ) - u M i‖ = a + (2 + (i : ℝ) / M) := by
  have e : 1 - (a : ℂ) - u M i = -((a + (2 + (i : ℝ) / M) : ℝ) : ℂ) := by
    unfold u
    push_cast
    ring
  rw [e, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- The j-th selected node lies at or to the left of the j-th node of the final block.
The left endpoint of the disk is farthest from every grid node. -/
private lemma distance_le {M d : ℕ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hkm : ∀ i ∈ range (d + 1), k i < M) {a : ℝ} (ha : 0 ≤ a)
    {z : ℂ} (hz : ‖z - 1‖ ≤ a) {j : ℕ} (hj : j ∈ range (d + 1)) :
    ‖z - u M (k j)‖ ≤ ‖1 - (a : ℂ) - u M (last M d j)‖ := by
  have le : k j ≤ last M d j := by
    have g := hk.add_le_nat (d - j) j
    rw [Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at g
    have h := hkm d (mem_range.mpr (Nat.lt_succ_self d))
    unfold last
    omega
  have h0 := endpoint M (k j) 0 le_rfl
  simp only [Complex.ofReal_zero, sub_zero, zero_add] at h0
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ?_
  rw [h0, endpoint _ _ _ ha]
  exact add_le_add hz (add_le_add le_rfl
    (div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)))

private lemma divisor_norm (M i j : ℕ) (z : ℂ) :
    ‖(Lagrange.basisDivisor (u M i) (u M j)).eval z‖ =
      ‖z - u M j‖ * (M : ℝ) / ‖(i : ℂ) - j‖ := by
  have gap : u M i - u M j = ((i : ℂ) - j) / M := by
    unfold u
    rw [sub_div, add_sub_add_left_eq_sub]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, norm_mul, gap, norm_div,
    Complex.norm_natCast, inv_div]
  ring


def amplification (M d : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ range (d+1), ∏ j ∈ (range (d+1)).erase i,
    (((M:ℝ)*(3+a) - (d+1) + j) / |(i:ℝ)-j|)

lemma radius_formula {M d : ℕ} (hm : d < M) (a : ℝ) (ha : 0 ≤ a) :
    radius M d a = amplification M d a := by
  unfold radius amplification
  refine sum_congr rfl ?_
  intro i hi
  simp only [Lagrange.basis, Polynomial.eval_prod, norm_prod, Function.comp_apply]
  refine prod_congr rfl ?_
  intro j hj
  rw [divisor_norm, endpoint _ _ _ ha]
  have hg : ‖(last M d i : ℂ) - last M d j‖ = |(i:ℝ)-j| := by
    unfold last
    rw [Nat.cast_add, Nat.cast_add, add_sub_add_left_eq_sub]
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  rw [hg]
  congr 1
  have hp : (M:ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  rw [last, Nat.cast_add, Nat.cast_sub (by omega : d+1 ≤ M), Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private lemma basis_le {M d : ℕ} {k : ℕ → ℕ} (hk : StrictMono k)
    (hkm : ∀ i ∈ range (d + 1), k i < M) {a : ℝ} (ha : 0 ≤ a)
    {z : ℂ} (hz : ‖z - 1‖ ≤ a) (i : ℕ) :
    ‖(Lagrange.basis (range (d + 1)) (u M ∘ k) i).eval z‖ ≤
      ‖(Lagrange.basis (range (d + 1)) (u M ∘ last M d) i).eval (1 - (a : ℂ))‖ := by
  simp only [Lagrange.basis, Polynomial.eval_prod, norm_prod, Function.comp_apply]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
  have hne : last M d i ≠ last M d j := by
    exact fun h => (ne_of_mem_erase hj).symm (Nat.add_left_cancel h)
  have hpos : 0 < ‖(last M d i : ℂ) - last M d j‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
  rw [divisor_norm, divisor_norm]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right (distance_le hk hkm ha hz (mem_of_mem_erase hj)) (by positivity))
    hpos (gaps hk i j)

/-- Interpolation on the final consecutive block, evaluated at the left endpoint
of the disk, bounds the interpolation norm for every sampling set on the grid. -/
theorem extremal {M d : ℕ} (hm : d < M) (k : ℕ → ℕ) (hk : StrictMono k)
    (hkm : ∀ i ∈ range (d + 1), k i < M) (P : Polynomial ℂ) (hp : P.natDegree ≤ d)
    (ε : ℝ) (he : 0 ≤ ε) (hy : ∀ i ∈ range (d + 1), ‖P.eval (u M (k i))‖ ≤ ε)
    (a : ℝ) (ha : 0 ≤ a) (z : ℂ) (hz : ‖z - 1‖ ≤ a) :
    ‖P.eval z‖ ≤ ε * radius M d a := by
  have inj : Function.Injective (u M ∘ k) := by
    intro i j h
    apply hk.injective
    have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm).ne'
    exact_mod_cast (div_left_inj₀ hM).mp (add_left_cancel h)
  have hd : P.degree < ((range (d + 1)).card : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    rw [card_range]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h := congrArg (Polynomial.eval z) (Lagrange.eq_interpolate inj.injOn hd)
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
  rw [h, radius, mul_sum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
  exact mul_le_mul (hy i hi) (basis_le hk hkm ha hz i) (norm_nonneg _) he

theorem one_le {M d : ℕ} (hm : d < M) (a : ℝ) (ha : 0 ≤ a) :
    1 ≤ radius M d a := by
  have hkm (i : ℕ) (hi : i ∈ range (d + 1)) : id i < M :=
    (Nat.le_of_lt_succ (mem_range.mp hi)).trans_lt hm
  simpa using extremal hm id strictMono_id hkm (1 : Polynomial ℂ) (by simp)
    1 zero_le_one (by simp) a ha 1 (by simpa using ha)

end
end ExtremalGrid


noncomputable section
namespace ExtremalGrid

open Finset RobustGrid

/-- A unit factor that makes a Lagrange divisor positive to the left of its nodes. -/
private def orient (x y : ℂ) : ℂ := (‖x - y‖ : ℂ)⁻¹ * (-(x - y))

private lemma norm_orient {x y : ℂ} (h : x ≠ y) : ‖orient x y‖ = 1 := by
  rw [orient, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), norm_neg, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

private lemma orient_eval {x y z : ℂ} (h : x ≠ y) (hz : (‖z - y‖ : ℂ) = y - z) :
    orient x y * (Lagrange.basisDivisor x y).eval z =
      (‖(Lagrange.basisDivisor x y).eval z‖ : ℂ) := by
  rw [orient, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, norm_inv,
    Complex.ofReal_mul, Complex.ofReal_inv, hz]
  rw [mul_assoc, ← mul_assoc (-(x - y)), neg_mul, mul_inv_cancel₀ (sub_ne_zero.mpr h)]
  ring

private lemma node_left (M i : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (‖1 - (a : ℂ) - u M i‖ : ℂ) = u M i - (1 - (a : ℂ)) := by
  have h : 0 ≤ 3 + (i : ℝ) / M - (1 - a) := by
    linarith [show 0 ≤ (i : ℝ) / M by positivity]
  have e : u M i - (1 - (a : ℂ)) = ((3 + (i : ℝ) / M - (1 - a) : ℝ) : ℂ) := by
    simp [u]
  rw [norm_sub_rev, e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h]

/-- A single interpolating polynomial attains the full sum of absolute weights along
the entire real ray to the left of one. -/
theorem witness {M d : ℕ} (hm : d < M) :
    ∃ W : Polynomial ℂ, W.natDegree ≤ d ∧
      (∀ i ∈ range (d + 1), ‖W.eval (u M (last M d i))‖ ≤ 1) ∧
      ∀ a : ℝ, 0 ≤ a → ‖W.eval (1 - (a : ℂ))‖ = radius M d a := by
  let v := u M ∘ last M d
  have hv : Function.Injective v := by
    intro i j h
    have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm).ne'
    have : last M d i = last M d j := by
      exact_mod_cast (div_left_inj₀ hM).mp (add_left_cancel h)
    exact Nat.add_left_cancel this
  let s := range (d + 1)
  let r (i : ℕ) := ∏ j ∈ s.erase i, orient (v i) (v j)
  refine ⟨Lagrange.interpolate s v r, ?_, ?_, ?_⟩
  · rw [Polynomial.natDegree_le_iff_degree_le]
    simpa only [s, card_range, Nat.add_sub_cancel] using
      Lagrange.degree_interpolate_le r (s := s) hv.injOn
  · intro i hi
    change ‖(Lagrange.interpolate s v r).eval (v i)‖ ≤ 1
    rw [Lagrange.eval_interpolate_at_node r hv.injOn hi]
    apply le_of_eq
    unfold r
    rw [norm_prod]
    exact prod_eq_one fun j hj => norm_orient (hv.ne (mem_erase.mp hj).1.symm)
  · intro a ha
    have he : (Lagrange.interpolate s v r).eval (1 - (a : ℂ)) = (radius M d a : ℂ) := by
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, radius, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis, Polynomial.eval_prod,
        norm_prod, Complex.ofReal_prod]
      unfold r
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun j hj => ?_
      exact orient_eval (hv.ne (mem_erase.mp hj).1.symm) (node_left M (last M d j) ha)
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg fun _ _ => norm_nonneg _

end ExtremalGrid
end

namespace RobustSets

open Finset

theorem pick (S T : Finset ℕ) (M d t : ℕ) (hs : S ⊆ Finset.range M) (ht : T ⊆ Finset.range M)
    (cs : M ≤ S.card + t) (ct : d + t < T.card) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i ∈ Finset.range (d + 1), k i ∈ S ∧ k i ∈ T := by
  have hcard : d < (S ∩ T).card := by
    have hu := card_le_card (union_subset hs ht)
    rw [card_range] at hu
    have := card_union_add_card_inter S T
    omega
  -- List the common indices in order, then continue above the entire sample.
  let k (i : ℕ) := if hi : i < (S ∩ T).card then (S ∩ T).orderEmbOfFin rfl ⟨i, hi⟩ else M + i
  have hmem (i : ℕ) (hi : i < (S ∩ T).card) : k i ∈ S ∧ k i ∈ T := by
    unfold k
    rw [dite_eq_left hi]
    exact mem_inter.mp (orderEmbOfFin_mem _ _ _)
  refine ⟨k, ?_, fun i hi => hmem i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hcard)⟩
  intro i j hij
  by_cases hj : j < (S ∩ T).card
  · unfold k
    rw [dite_eq_left (hij.trans hj), dite_eq_left hj]
    exact ((S ∩ T).orderEmbOfFin rfl).strictMono (show i < j from hij)
  · have hkj : k j = M + j := dite_eq_right hj
    rw [hkj]
    by_cases hi : i < (S ∩ T).card
    · exact lt_of_lt_of_le (mem_range.mp (hs (hmem i hi).1)) (Nat.le_add_right M j)
    · unfold k
      rw [dite_eq_right hi]
      omega

private theorem blocks (M l t : ℕ) (h : l + t ≤ M) :
    ∃ S T : Finset ℕ, S ⊆ Finset.range M ∧ T ⊆ Finset.range M ∧
      M ≤ S.card + t ∧ l + t ≤ T.card ∧
      ∀ i ∈ S ∩ T, ∃ j ∈ Finset.range l, M - l + j = i := by
  -- The first t indices belong only to T. Both sets include the last l indices.
  have hd : Disjoint (range t) (Ico (M - l) M) := by
    rw [disjoint_left]
    intro i hi hi'
    simp only [mem_range, mem_Ico] at hi hi'
    omega
  refine ⟨Ico t M, range t ∪ Ico (M - l) M, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_range.mpr (mem_Ico.mp hi).2
  · intro i hi
    simp only [mem_union, mem_range, mem_Ico] at hi ⊢
    omega
  · rw [Nat.card_Ico]
    omega
  · rw [card_union_of_disjoint hd, card_range, Nat.card_Ico]
    omega
  · intro i hi
    simp only [mem_inter, mem_union, mem_range, mem_Ico] at hi
    exact ⟨i - (M - l), mem_range.mpr (by omega), by omega⟩

open scoped Classical

theorem realize (M l t : ℕ) (h : l + t ≤ M) (R P : ℕ → ℂ) (δ : ℝ) (hd : 0 ≤ δ)
    (hc : ∀ j ∈ Finset.range l, ‖P (M - l + j) - R (M - l + j)‖ ≤ 3 * δ) :
    ∃ y : ℕ → ℂ,
      M ≤ ((Finset.range M).filter fun i => ‖y i - R i‖ ≤ δ).card + t ∧
      l + t ≤ ((Finset.range M).filter fun i => ‖y i - P i‖ ≤ 2 * δ).card := by
  obtain ⟨S, T, hs, ht, cs, ct, hint⟩ := blocks M l t h
  -- On the common block, divide the discrepancy in the ratio of the two tolerances.
  let z (i : ℕ) := R i + (P i - R i) / 3
  have hz (i : ℕ) (hi : i ∈ S ∩ T) : ‖z i - R i‖ ≤ δ ∧ ‖z i - P i‖ ≤ 2 * δ := by
    obtain ⟨j, hj, hji⟩ := hint i hi
    have hij := hc j hj
    rw [hji] at hij
    constructor
    · unfold z
      rw [add_sub_cancel_left, norm_div]
      norm_num
      linarith
    · rw [show z i - P i = -(2 * (P i - R i)) / 3 by unfold z; ring]
      rw [norm_div, norm_neg, norm_mul]
      norm_num
      linarith
  let y (i : ℕ) : ℂ := if i ∈ S then (if i ∈ T then z i else R i) else P i
  refine ⟨y, cs.trans (Nat.add_le_add_right (card_le_card ?_) t), ct.trans (card_le_card ?_)⟩
  · intro i hi
    refine mem_filter.mpr ⟨hs hi, ?_⟩
    by_cases hi' : i ∈ T
    · simpa [y, hi, hi'] using (hz i (mem_inter.mpr ⟨hi, hi'⟩)).1
    · simp [y, hi, hi', hd]
  · intro i hi
    refine mem_filter.mpr ⟨ht hi, ?_⟩
    by_cases hi' : i ∈ S
    · simpa [y, hi', hi] using (hz i (mem_inter.mpr ⟨hi', hi⟩)).2
    · simp only [y, ite_eq_right hi', sub_self, norm_zero]
      positivity

end RobustSets

namespace OutlierTaylor

open Finset Polynomial

/-- Absolute convergence at radius `4q` controls every Taylor remainder
on the closed disk of radius four, with a single constant for all degrees. -/
theorem poly_scale (q : ℝ) (hq : 1 ≤ q) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ d : ℕ, ∃ P : Polynomial ℂ, P.natDegree ≤ d ∧
      ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z - P.eval z‖ ≤ M / q ^ d := by
  let a (n : ℕ) := (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  have series (w : ℂ) : HasSum (fun n : ℕ => a n * w ^ n) (f w) := by
    simpa only [a, sub_zero, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using
      Complex.hasSum_taylorSeries_of_entire hf 0 w
  have hqp : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let R : ℂ := ↑(4 * q)
  have hR : ‖R‖ = 4 * q := by
    rw [show R = ↑(4 * q) from rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  let b (n : ℕ) := ‖a n * R ^ n‖
  have hb : Summable b := (series R).summable.norm
  refine ⟨∑' n, b n, tsum_nonneg (fun _ => norm_nonneg _), ?_⟩
  intro d
  refine ⟨∑ n ∈ range (d + 1), monomial n (a n), ?_, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun n hn =>
      (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hn))
  intro z hz
  simp only [eval_finsetSum, eval_monomial]
  have tail := (hasSum_nat_add_iff' (d + 1)).mpr (series z)
  have majorant := (hasSum_nat_add_iff' (d + 1)).mpr hb.hasSum
  refine (tail.norm_le_of_bounded (majorant.div_const (q ^ d)) ?_).trans ?_
  · intro n
    let k := n + (d + 1)
    change ‖a k * z ^ k‖ ≤ ‖a k * R ^ k‖ / q ^ d
    rw [le_div_iff₀ (by positivity), norm_mul (a k) (z ^ k), norm_mul (a k) (R ^ k),
      norm_pow, norm_pow, hR, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k)
        (pow_le_pow_right₀ hq (show d ≤ k by unfold k; omega)) (by positivity) (by positivity))
      (norm_nonneg _)
  · exact div_le_div_of_nonneg_right
      (sub_le_self _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (by positivity)

end OutlierTaylor


namespace OutlierTaylor
open Filter

def dgr (j n : ℕ) := (j + 1) * Nat.log 2 (n+1)
def rate (q : ℕ) : ℝ := 96 * (2 : ℝ)^q
noncomputable def tol (q d : ℕ) : ℝ := 1 / rate q ^ d

lemma to_inf (j : ℕ) : Tendsto (dgr j) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (2^b : ℕ)] with n h
  have hl : b ≤ Nat.log 2 (n+1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n+1 ≠ 0)).mpr (by omega)
  exact hl.trans (Nat.le_mul_of_pos_left _ (by omega))

lemma tol_pos (q d : ℕ) : 0 < tol q d := by unfold tol rate; positivity

lemma decay (q j : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M / (128 * (2:ℝ)^q) ^ dgr j n ≤ tol q (dgr j n) / 2 := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4/3)).comp (to_inf j)
  filter_upwards [ht.eventually_ge_atTop (2*M)] with n h
  let d := dgr j n
  change 2*M ≤ ((4:ℝ)/3)^d at h
  have eq : 128 * (2:ℝ)^q = (4/3) * rate q := by unfold rate; ring
  rw [eq, mul_pow, div_le_div_iff₀ (by unfold rate; positivity) (by norm_num)]
  unfold tol
  change M*2 ≤ 1 / rate q ^ d * ((4 / 3)^d * rate q ^ d)
  rw [mul_comm (((4:ℝ)/3)^d), ← mul_assoc, one_div, inv_mul_cancel₀ (by unfold rate; positivity), one_mul, mul_comm M]
  exact h

def rowIndex (q j : ℕ) := q*(j+1)+j

lemma scale_power (q j n : ℕ) :
    (128 * (2:ℝ)^q) ^ dgr j n ≤ ((n:ℝ)+1)^(7*(rowIndex q j + 1)) := by
  have hx : (2:ℝ) ^ Nat.log 2 (n+1) ≤ (n:ℝ)+1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  rw [show (128:ℝ)=2^7 by norm_num, ← pow_add, dgr, ← pow_mul, ← Nat.mul_assoc,
    Nat.mul_comm _ (Nat.log 2 (n+1)), pow_mul]
  apply (pow_le_pow_left₀ (by positivity) hx _).trans
  apply pow_le_pow_right₀ (by simp)
  unfold rowIndex
  nlinarith

lemma scaled (q j : ℕ) {M : ℝ} (h : 0 ≤ M) :
    ∀ᶠ n : ℕ in atTop, M / ((n:ℝ)+1)^(7*(rowIndex q j + 1)) ≤ tol q (dgr j n) / 2 := by
  filter_upwards [decay q j M] with n hn
  exact (div_le_div_of_nonneg_left h (by positivity) (scale_power q j n)).trans hn

lemma small_poly (q j : ℕ) (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    ∀ᶠ n : ℕ in atTop, ∃ P : Polynomial ℂ, P.natDegree ≤ dgr j n ∧
      ∀ z : ℂ, ‖z‖ ≤ 4 → ‖f z - P.eval z‖ ≤ tol q (dgr j n) / 2 := by
  have hr : (1:ℝ) ≤ 128 * 2^q :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  obtain ⟨M, _, hm⟩ := poly_scale _ hr f hf
  filter_upwards [decay q j M] with n hn
  obtain ⟨P,hp,he⟩ := hm (dgr j n)
  exact ⟨P,hp, fun z hz => (he z hz).trans hn⟩

end OutlierTaylor

noncomputable section
namespace RobustFit

open Filter Finset OutlierTaylor RobustGrid
open scoped Classical

def width (q d : ℕ) : ℕ := 2^q * (d + 1)

def hits (M : ℕ) (y g : ℕ → ℂ) (δ : ℝ) : Finset ℕ :=
  (range M).filter (fun i => ‖y i - g i‖ ≤ δ)

def credible (q d t : ℕ) (y g : ℕ → ℂ) (δ : ℝ) : Prop :=
  width q d ≤ (hits (width q d) y g δ).card + t

open CutFit CutEuler

lemma u_re (j M i : ℕ) : 11 + 10 * (j : ℝ) ≤ (shift j (u M i)).re := by
  have hq : u M i = ((3 + (i : ℝ) / (M : ℝ) : ℝ) : ℂ) := by simp [u]
  rw [shift, hq, Complex.add_re, Complex.one_re, Complex.re_ofReal_mul,
    Complex.sub_re, Complex.ofReal_re, Complex.one_re]
  have h : 0 ≤ (i : ℝ) / (M : ℝ) := by positivity
  unfold CutFit.scale
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) h]


def floorNoise (q d : ℕ) : ℝ := 1 / (80 * (2:ℝ)^q)^d

lemma noise_le (q d : ℕ) : tol q d ≤ floorNoise q d := by
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  unfold rate
  linarith [show 0 < (2:ℝ)^q by positivity]

def measured (q d : ℕ) (P : Polynomial ℂ) (i : ℕ) : ℂ :=
  P.eval (u (width q d) i)

def fit (q d t : ℕ) (y : ℕ → ℂ) (δ : ℝ) (P : Polynomial ℂ) : Prop :=
  P.natDegree ≤ d ∧ d + t < (hits (width q d) y (measured q d P) (2 * δ)).card

def values (f : ℂ → Nat.Primes → ℂ) (q n i : ℕ) : ℂ :=
  ∏ p ∈ early n, f (shift q (u (width q (Nat.log 2 (n+1))) i)) p

def close (q d : ℕ) (V F : ℕ → ℂ) : Prop :=
  ∀ i ∈ range (width q d), ‖V i - F i‖ ≤ tol q d

def witnessFor (q d : ℕ) (V : ℕ → ℂ) (F : ℂ → ℂ) (Q : Polynomial ℂ) : Prop :=
  Q.natDegree ≤ d ∧ close q d V (measured q d Q) ∧
    ∀ z : ℂ, ‖z‖ ≤ 2 → ‖F z - Q.eval z‖ ≤ tol q d

lemma width_gt (q d : ℕ) : d < width q d := by
  exact Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^q))

/-- Approximate the reference row and the entire function at a strictly
smaller scale than the one permitted for observations. -/
theorem bridge (f : ℂ → Nat.Primes → ℂ) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hp : ∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s))
    (hf : ∀ s p (j : ℕ), 11 + 10 * (j : ℝ) ≤ s.re →
      ‖f s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j)) (q : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ Q, witnessFor q (Nat.log 2 (n+1))
      (values f q n) (L ∘ shift q) Q := by
  have hd : Differentiable ℂ (L ∘ shift q) :=
    hL.comp (show Differentiable ℂ (shift q) by unfold shift; fun_prop)
  filter_upwards [small_poly q 0 _ hd, scaled q 0 budget_nn] with n hn ht
  simp only [dgr, rowIndex, zero_add, mul_one, one_mul, add_zero] at hn ht
  obtain ⟨Q, hQ, err⟩ := hn
  let d := Nat.log 2 (n+1)
  refine ⟨Q, hQ, ?_, fun z hz => (err z (by linarith)).trans
    (half_le_self (tol_pos _ _).le)⟩
  intro i hi
  let z := u (width q d) i
  have hs : 11 + 10 * (q : ℝ) ≤ (shift q z).re := u_re q _ i
  have he : ‖L (shift q z) - values f q n i‖ ≤ tol q d / 2 :=
    (uniform_tail (n := n) (f (shift q z))
      (hp _ (by linarith [Nat.cast_nonneg (α := ℝ) q])) (fun p => hf _ p q hs)).trans ht
  rw [norm_sub_rev] at he
  have hv : ‖L (shift q z) - Q.eval z‖ ≤ tol q d / 2 := err z (u_norm (mem_range.mp hi))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (L (shift q z)) _).trans
    ((add_le_add he hv).trans_eq (add_halves _))


open ExtremalGrid

variable {q d t : ℕ} {V : ℕ → ℂ} {F : ℂ → ℂ} {Q : Polynomial ℂ} {δ : ℝ}

lemma feasible (hQ : witnessFor q d V F Q) (hδ : floorNoise q d ≤ δ)
    (hb : d + 2*t < width q d) {y : ℕ → ℂ} (hy : credible q d t y V δ) :
    fit q d t y δ Q := by
  have hs : hits (width q d) y V δ ⊆ hits (width q d) y (measured q d Q) (2*δ) := by
    intro i hi
    obtain ⟨hr, hv⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hr, ?_⟩
    have ht := (hQ.2.1 i hr).trans ((noise_le q d).trans hδ)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (V i) _).trans
      ((add_le_add hv ht).trans_eq (two_mul δ).symm)
  refine ⟨hQ.1, ?_⟩
  have h := Nat.le_trans hy (Nat.add_le_add_right (card_le_card hs) t)
  omega

/-- The true clean indices need not agree with the small residual indices. -/
theorem upper (hQ : witnessFor q d V F Q) (hδ : floorNoise q d ≤ δ)
    {y : ℕ → ℂ} (hy : credible q d t y V δ) {P : Polynomial ℂ} (hp : fit q d t y δ P)
    (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (z : ℂ) (hz : ‖z-1‖ ≤ a) :
    ‖F z - P.eval z‖ ≤ (3 * δ + 2 * tol q d) * radius (width q d) d a := by
  let M := width q d
  let S := hits M y V δ
  let T := hits M y (measured q d P) (2*δ)
  have hS : S ⊆ range M := filter_subset ..
  have hT : T ⊆ range M := filter_subset ..
  obtain ⟨k, hk, hs⟩ := RobustSets.pick S T M d t hS hT hy hp.2
  have hm : d < M := width_gt _ _
  have hkm : ∀ i ∈ range (d+1), k i < M := fun i hi =>
    mem_range.mp (hS (hs i hi).1)
  have hval : ∀ i ∈ range (d+1), ‖(Q-P).eval (u M (k i))‖ ≤ 3*δ + tol q d := by
    intro i hi
    obtain ⟨hc, hf⟩ := hs i hi
    have hv : ‖y (k i) - V (k i)‖ ≤ δ := (mem_filter.mp hc).2
    have hw : ‖y (k i) - P.eval (u M (k i))‖ ≤ 2*δ := (mem_filter.mp hf).2
    have hx : ‖V (k i) - Q.eval (u M (k i))‖ ≤ tol q d := hQ.2.1 _ (hS hc)
    rw [norm_sub_rev] at hx hv
    rw [Polynomial.eval_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (V (k i)) _).trans ?_
    exact (add_le_add hx ((norm_sub_le_norm_sub_add_norm_sub _ (y (k i)) _).trans
      (add_le_add hv hw))).trans_eq (by ring)
  have ht := tol_pos q d
  have hpos : 0 < δ := ht.trans_le ((noise_le _ _).trans hδ)
  have hd : (Q-P).natDegree ≤ d := (Polynomial.natDegree_sub_le ..).trans (max_le hQ.1 hp.1)
  have he := extremal hm k hk hkm _ hd _ (by positivity) hval a ha z hz
  rw [Polynomial.eval_sub] at he
  have hz' : ‖z‖ ≤ 2 := by
    apply (norm_le_norm_sub_add z 1).trans
    rw [norm_one]
    linarith
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Q.eval z) _).trans ?_
  apply (add_le_add (hQ.2.2 z hz') he).trans
  have hr := le_mul_of_one_le_right ht.le (ExtremalGrid.one_le hm a ha)
  change _ ≤ (3 * δ + 2 * tol q d) * radius M d a
  linarith only [hr]


/-- A single admissible observation vector and a single feasible polynomial
come close to the extremal error simultaneously on every smaller disk. -/
theorem lower (hQ : witnessFor q d V F Q) (hδ : floorNoise q d ≤ δ)
    (hb : d + 2*t < width q d) :
    ∃ y P, credible q d t y V δ ∧ fit q d t y δ P ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        (3 * δ - 2 * tol q d) * radius (width q d) d a ≤
          ‖F (1 - (a:ℂ)) - P.eval (1 - (a:ℂ))‖ := by
  let M := width q d
  have hm : d < M := width_gt _ _
  obtain ⟨W, hd, hw, hr⟩ := witness hm
  let c := 3 * δ - tol q d
  have ht := tol_pos q d
  have he := (noise_le _ _).trans hδ
  have hc : 0 ≤ c := by unfold c; linarith
  let P := Q + Polynomial.C (c:ℂ) * W
  have hdeg : P.natDegree ≤ d := (Polynomial.natDegree_add_le ..).trans <|
    max_le hQ.1 ((Polynomial.natDegree_C_mul_le ..).trans hd)
  have hgap (z : ℂ) : ‖P.eval z - Q.eval z‖ = c * ‖W.eval z‖ := by
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  have hnear (j : ℕ) (hj : j ∈ range (d+1)) :
      ‖measured q d P (M-(d+1)+j) - V (M-(d+1)+j)‖ ≤ 3 * δ := by
    let i := last M d j
    have hi : i ∈ range M := by
      apply mem_range.mpr
      have := mem_range.mp hj
      unfold i last
      omega
    have hu := hQ.2.1 i hi
    rw [norm_sub_rev] at hu
    change ‖P.eval (u M i) - V i‖ ≤ 3 * δ
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Q.eval (u M i)) _).trans ?_
    rw [hgap]
    exact (add_le_add (mul_le_of_le_one_right hc (hw j hj)) hu).trans_eq
      (by unfold c; ring)
  obtain ⟨y, hy, hp⟩ := RobustSets.realize M (d+1) t (by unfold M; omega) V (measured q d P) δ
    (ht.le.trans he) hnear
  rw [Nat.succ_add] at hp
  refine ⟨y, P, hy, ⟨hdeg, hp⟩, ?_⟩
  intro a ha hb
  let z : ℂ := 1 - (a:ℂ)
  have hz : ‖z‖ ≤ 2 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_one, Complex.norm_real, Real.norm_of_nonneg ha]
    linarith
  have hv := hQ.2.2 z hz
  have hu := norm_sub_le_norm_sub_add_norm_sub (P.eval z) (F z) (Q.eval z)
  rw [hgap, norm_sub_rev (P.eval z)] at hu
  have heval : ‖W.eval z‖ = radius M d a := hr a ha
  rw [heval] at hu
  have hl := le_mul_of_one_le_right ht.le (ExtremalGrid.one_le hm a ha)
  unfold c at hu
  change (3 * δ - 2 * tol q d) * radius M d a ≤ ‖F z - P.eval z‖
  linarith only [hu,hv,hl]



def relaxed (q d t : ℕ) (y : ℕ → ℂ) (δ : ℝ) (P : Polynomial ℂ) : Prop :=
  P.natDegree ≤ d ∧ d + t ≤ (hits (width q d) y (measured q d P) (2 * δ)).card

/-- One fewer residual check allows any prescribed central value, even with
admissible observations from exactly the same fixed reference row. -/
theorem failure (hQ : witnessFor q d V F Q) (hδ : floorNoise q d ≤ δ)
    (hb : d + 2*t < width q d) (v : ℂ) :
    ∃ y P, credible q d t y V δ ∧ relaxed q d t y δ P ∧ P.eval 1 = v := by
  let M := width q d
  have hm : d + t ≤ M := by unfold M; omega
  have ht := (tol_pos q d).trans_le ((noise_le _ _).trans hδ)
  let R : Polynomial ℂ := ∏ i ∈ range d, (Polynomial.X - Polynomial.C (u M (M-d+i)))
  have hdeg : R.natDegree ≤ d := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simp
  have hne : R.eval 1 ≠ 0 := by
    simp only [R, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, prod_ne_zero_iff]
    intro i _
    apply sub_ne_zero.mpr
    intro h
    have e := u_re 0 M (M-d+i)
    rw [← h] at e
    norm_num [shift] at e
  let c := (v - Q.eval 1) / R.eval 1
  let P := Q + Polynomial.C c * R
  have hdp : P.natDegree ≤ d := (Polynomial.natDegree_add_le ..).trans <|
    max_le hQ.1 ((Polynomial.natDegree_C_mul_le ..).trans hdeg)
  have hcenter : P.eval 1 = v := by
    unfold P
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    unfold c
    rw [div_mul_cancel₀ _ hne]
    ring
  have hc (j : ℕ) (hj : j ∈ range d) :
      ‖measured q d P (M-d+j) - V (M-d+j)‖ ≤ 3*δ := by
    let i := M-d+j
    have hi : i ∈ range M := by
      have := mem_range.mp hj
      apply mem_range.mpr
      unfold i
      omega
    have hz : R.eval (u M i) = 0 := by
      unfold R
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero hj (by simp [i])
    change ‖P.eval (u M i) - V i‖ ≤ 3*δ
    unfold P
    rw [Polynomial.eval_add, Polynomial.eval_mul, hz, mul_zero, add_zero, norm_sub_rev]
    exact (hQ.2.1 i hi).trans (by linarith [(noise_le _ _).trans hδ])
  obtain ⟨y, hy, hp⟩ := RobustSets.realize M d t hm V (measured q d P) δ ht.le hc
  exact ⟨y, P, hy, ⟨hdp, hp⟩, hcenter⟩

lemma outer_bound (q d : ℕ) :
    radius (width q d) d 1 ≤ 3 * (36 * (2:ℝ)^q)^d := by
  let M := width q d
  have hm : d < M := width_gt _ _
  obtain ⟨W, hd, hw, hr⟩ := witness hm
  have hs : StrictMono (last M d) := fun i j hij => Nat.add_lt_add_left hij _
  have hv (i : ℕ) (hi : i ∈ range (d+1)) : last M d i < M := by
    have := mem_range.mp hi
    unfold last
    omega
  have h := RobustGrid.grid d M (2^q) (by omega) le_rfl _ hs hv W hd 1 zero_le_one hw
    (1 - ((1:ℝ):ℂ)) (by norm_num)
  rw [hr _ zero_le_one, Nat.cast_pow, Nat.cast_ofNat, mul_one] at h
  exact h

lemma outer_noise (q d : ℕ) (hd : 1 ≤ d) :
    (3 * floorNoise q d + 2 * tol q d) * radius (width q d) d 1 ≤ 14 / 2^d := by
  have he := tol_pos q d
  have hv : 3 * floorNoise q d + 2 * tol q d ≤ 5 * floorNoise q d := by
    linarith [noise_le q d]
  have hr := (ExtremalGrid.one_le (width_gt q d) 1 zero_le_one)
  have hm : 0 ≤ floorNoise q d := he.le.trans (noise_le q d)
  apply (mul_le_mul hv (outer_bound q d) (zero_le_one.trans hr) (by positivity)).trans
  have rat := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10)
    (by norm_num) hd
  have hpow : (36 * (2:ℝ)^q)^d * 2^d = (9/10:ℝ)^d * (80 * (2:ℝ)^q)^d := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hsmall : 15 * ((36 * (2:ℝ)^q)^d * 2^d) ≤ 14 * (80 * (2:ℝ)^q)^d := by
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold floorNoise
  field_simp
  rw [mul_comm (36:ℝ)] at hsmall
  linarith only [hsmall]

end RobustFit
end

noncomputable section
namespace EulerJet

open Filter OutlierTaylor CutFit RobustFit
open scoped Topology

def decoded (q : ℕ) (P : Polynomial ℂ) (s : ℂ) : ℂ :=
  P.eval (1 + (s - 1) / (scale q : ℂ))

def margin (q d i : ℕ) : ℝ := (i.factorial : ℝ) * (14 / 2^d) / (scale q)^i

lemma scale_pos (q : ℕ) : 0 < scale q := zero_lt_one.trans_le (scale_one q)

lemma rescale {L : ℂ → ℂ} {q d : ℕ} {P : Polynomial ℂ}
    (h : ∀ z : ℂ, ‖z - 1‖ ≤ 1 → ‖L (shift q z) - P.eval z‖ ≤ 14 / 2^d) :
    ∀ s : ℂ, ‖s - 1‖ ≤ scale q → ‖L s - decoded q P s‖ ≤ 14 / 2^d := by
  intro s hs
  have hp := scale_pos q
  have ht : ‖1 + (s - 1) / (scale q : ℂ) - 1‖ ≤ 1 := by
    rw [add_sub_cancel_left, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
    exact (div_le_one hp).mpr hs
  have he : shift q (1 + (s - 1) / (scale q : ℂ)) = s := by
    rw [shift, add_sub_cancel_left, mul_div_cancel₀ _ (by exact_mod_cast hp.ne')]
    ring
  unfold decoded
  simpa only [he] using h _ ht

lemma derivatives {L : ℂ → ℂ} (hL : Differentiable ℂ L) {q d : ℕ} {P : Polynomial ℂ}
    (h : ∀ s : ℂ, ‖s - 1‖ ≤ scale q → ‖L s - decoded q P s‖ ≤ 14 / 2^d) (i : ℕ) :
    ‖iteratedDeriv i L 1 - iteratedDeriv i (decoded q P) 1‖ ≤ margin q d i := by
  have hp : Differentiable ℂ (decoded q P) := P.differentiable.comp
    (show Differentiable ℂ (fun s : ℂ => 1 + (s - 1) / (scale q : ℂ)) by fun_prop)
  rw [← iteratedDeriv_sub hL.contDiff.contDiffAt hp.contDiff.contDiffAt]
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i
    (scale_pos q) (hL.sub hp).diffContOnCl (fun z hz => h z (mem_sphere_iff_norm.mp hz).le)

lemma margin_zero (q k : ℕ) : Tendsto (fun d : ℕ => margin q d k) atTop (𝓝 0) := by
  have h : Tendsto (fun d : ℕ => (14:ℝ) / 2^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simpa [margin] using (h.const_mul (k.factorial : ℝ)).div_const ((scale q)^k)

/-- Any jet whose error fits the prescribed margins gives the same order eventually. -/
theorem separate {L : ℂ → ℂ} (hL : Differentiable ℂ L) {k : ℕ}
    (hk : analyticOrderAt L 1 = (k : ENat)) (q : ℕ) :
    ∀ᶠ d in atTop, ∀ A : ℕ → ℂ,
      (∀ i, ‖iteratedDeriv i L 1 - A i‖ ≤ margin q d i) →
      ∀ m : ℕ, ((m ≤ d ∧ ∀ i < m, ‖A i‖ ≤ margin q d i) ↔ m ≤ k) := by
  obtain ⟨hz, hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (hL.analyticAt 1)).mp hk
  have hs := (margin_zero q k).eventually_lt_const (half_pos (norm_pos_iff.mpr hn))
  filter_upwards [hs, eventually_ge_atTop k] with d hd hb A h m
  constructor
  · rintro ⟨-, ha⟩
    by_contra! hkm
    have he := (norm_le_norm_sub_add (iteratedDeriv k L 1) (A k)).trans
      (add_le_add (h k) (ha k hkm))
    linarith
  · intro hm
    refine ⟨hm.trans hb, ?_⟩
    intro i hi
    simpa only [hz i (hi.trans_le hm), zero_sub, norm_neg] using h i


def succeeds (L : ℂ → ℂ) (k q d : ℕ) (P : Polynomial ℂ) : Prop :=
  (∀ s : ℂ, ‖s - 1‖ ≤ scale q → ‖L s - decoded q P s‖ ≤ 14 / 2^d) ∧
  (∀ i : ℕ, ‖iteratedDeriv i L 1 - iteratedDeriv i (decoded q P) 1‖ ≤ margin q d i) ∧
  ∀ m : ℕ, ((m ≤ d ∧ ∀ i < m,
    ‖iteratedDeriv i (decoded q P) 1‖ ≤ margin q d i) ↔ m ≤ k)


open ExtremalGrid

def row (k q d : ℕ) (L : ℂ → ℂ) (V : ℕ → ℂ) : Prop :=
  ∀ t : ℕ, d + 2*t < width q d → ∀ δ : ℝ, floorNoise q d ≤ δ →
    (∀ y, credible q d t y V δ →
      (∃ P, fit q d t y δ P) ∧
      ∀ P, fit q d t y δ P →
        (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ z : ℂ, ‖z-1‖ ≤ a →
          ‖L (shift q z) - P.eval z‖ ≤ (3 * δ + 2 * tol q d) * amplification (width q d) d a) ∧
        (δ = floorNoise q d → succeeds L k q d P)) ∧
    (∃ y P, credible q d t y V δ ∧ fit q d t y δ P ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
        (3 * δ - 2 * tol q d) * amplification (width q d) d a ≤
          ‖L (shift q (1-(a:ℂ))) - P.eval (1-(a:ℂ))‖) ∧
    ∀ v : ℂ, ∃ y P, credible q d t y V δ ∧ relaxed q d t y δ P ∧ P.eval 1 = v

/-- One row, including both sides of the sharp radius profile. -/
theorem reconstruct (f : ℂ → Nat.Primes → ℂ) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hp : ∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s))
    (hf : ∀ s p (j : ℕ), 11 + 10 * (j : ℝ) ≤ s.re →
      ‖f s p - 1‖ ≤ 4 / ((p : ℕ) : ℝ) ^ (9 + 10 * j)) :
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ENat) ∧
      ∀ q : ℕ, ∀ᶠ n : ℕ in atTop, row k q (Nat.log 2 (n+1)) L (values f q n) := by
  have hfin : analyticOrderAt L 1 ≠ ⊤ := by
    rw [Ne, AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 1 hL.analyticAt]
    obtain ⟨z, hz⟩ := CutEuler.nontrivial_product L f hp hf
    exact fun h => hz (congrFun h z)
  have hk := (Nat.cast_analyticOrderNatAt hfin).symm
  refine ⟨_, hk, ?_⟩
  intro q
  have hi : Tendsto (fun n : ℕ => Nat.log 2 (n+1)) atTop atTop := by
    rw [show (fun n : ℕ => Nat.log 2 (n+1)) = dgr 0 by funext n; simp [dgr]]
    exact to_inf 0
  filter_upwards [bridge f L hL hp hf q, hi.eventually (separate hL hk q),
    hi.eventually (eventually_ge_atTop 1)] with n hn hs hd
  obtain ⟨Q, hQ⟩ := hn
  intro t hb δ hδ
  refine ⟨?_, ?_, failure hQ hδ hb⟩
  swap
  · obtain ⟨y, P, hy, hp', hc⟩ := lower hQ hδ hb
    refine ⟨y, P, hy, hp', ?_⟩
    intro a ha ha'
    rw [← radius_formula (width_gt _ _) a ha]
    exact hc a ha ha'
  intro y hy
  refine ⟨⟨Q, feasible hQ hδ hb hy⟩, ?_⟩
  intro P hP
  have hu := upper hQ hδ hy hP
  refine ⟨?_, ?_⟩
  · intro a ha ha'
    rw [← radius_formula (width_gt _ _) a ha]
    exact hu a ha ha'
  intro eq
  subst δ
  have hval := rescale (L := L) (q := q) (P := P) (d := Nat.log 2 (n+1))
    (fun z hz => (hu 1 zero_le_one le_rfl z hz).trans (outer_noise q _ hd))
  have hjet := derivatives hL hval
  exact ⟨hval, hjet, hs _ hjet⟩

end EulerJet
end

theorem Conjectures.Bsd.SharpEulerRecovery : (by
  classical
  exact
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    let f := fun (s : ℂ) (p : Nat.Primes) =>
      letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
      let P := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
      (P.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹
    Differentiable ℂ L → (∀ s : ℂ, 3 / 2 < s.re → HasProd (f s) (L s)) →
    ∃ k : ℕ, analyticOrderAt L 1 = (k : ENat) ∧
      ∀ q : ℕ, Filter.Eventually (fun n : ℕ =>
        let d := Nat.log 2 (n + 1)
        let M := 2^q * (d + 1)
        let S : ℝ := 1 + 5 * ((q : ℝ) + 1)
        let T := fun z : ℂ => 1 + (S : ℂ) * (z - 1)
        let u := fun i : ℕ => (3 : ℂ) + (i : ℂ) / (M : ℂ)
        let V := fun i : ℕ =>
          ∏ p ∈ (Finset.range (n + 1)).subtype Nat.Prime, f (T (u i)) p
        let h : ℝ := 1 / (80 * (2 : ℝ)^q)^d
        let g : ℝ := 1 / (96 * (2 : ℝ)^q)^d
        let A := fun a : ℝ =>
          ∑ i ∈ Finset.range (d + 1), ∏ j ∈ (Finset.range (d + 1)).erase i,
            ((M : ℝ) * (3 + a) - (d + 1) + j) / |(i : ℝ) - j|
        ∀ t : ℕ, d + 2*t < M → ∀ δ : ℝ, h ≤ δ →
          let good := fun y : ℕ → ℂ =>
            M ≤ ((Finset.range M).filter fun i => ‖y i - V i‖ ≤ δ).card + t
          let count := fun (y : ℕ → ℂ) (P : Polynomial ℂ) =>
            ((Finset.range M).filter fun i => ‖y i - P.eval (u i)‖ ≤ 2 * δ).card
          let fit := fun (y : ℕ → ℂ) (P : Polynomial ℂ) =>
            P.natDegree ≤ d ∧ d + t < count y P
          (∀ y, good y →
            (∃ P, fit y P) ∧
            ∀ P, fit y P →
              (∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ z : ℂ, ‖z - 1‖ ≤ a →
                ‖L (T z) - P.eval z‖ ≤ (3 * δ + 2 * g) * A a) ∧
              (δ = h →
                let D := fun s : ℂ => P.eval (1 + (s - 1) / (S : ℂ))
                let b := fun i : ℕ => (i.factorial : ℝ) * (14 / 2^d) / S^i
                (∀ s : ℂ, ‖s - 1‖ ≤ S → ‖L s - D s‖ ≤ 14 / 2^d) ∧
                (∀ i : ℕ, ‖iteratedDeriv i L 1 - iteratedDeriv i D 1‖ ≤ b i) ∧
                ∀ m : ℕ, ((m ≤ d ∧ ∀ i < m,
                  ‖iteratedDeriv i D 1‖ ≤ b i) ↔ m ≤ k))) ∧
          (∃ y P, good y ∧ fit y P ∧
            ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
              (3 * δ - 2 * g) * A a ≤ ‖L (T (1 - (a : ℂ))) - P.eval (1 - (a : ℂ))‖) ∧
          ∀ v : ℂ, ∃ y, ∃ P : Polynomial ℂ, good y ∧
            (P.natDegree ≤ d ∧ d + t ≤ count y P) ∧ P.eval 1 = v) Filter.atTop) := by
  intro E _ L f hL hp
  exact EulerJet.reconstruct f L hL hp (CutLocal.bound E)
