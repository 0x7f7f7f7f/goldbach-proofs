import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution
import Mathlib.Algebra.Polynomial.Bivariate

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Triple
open Polynomial RTree

/-- Ordinary degree in the variables p_i. Their indices have no effect on
this grading. The open variable stays inside each coefficient. -/
def scale : R →ₐ[ℚ] R[X] := MvPolynomial.aeval fun i => C (p i) * X

def layers : R[X] →+* (R[X])[X] :=
  Bivariate.swap.toRingEquiv.toRingHom.comp (mapRingHom scale.toRingHom)

def part (f : R[X]) (k : ℕ) : R[X] := (layers f).coeff k

variable {f g : R[X]} {i j k n m : ℕ}

theorem scale_var (k : ℕ) : scale (p k) = C (p k) * X := MvPolynomial.aeval_X _ _

theorem scale_one (a : R) : (scale a).eval 1 = a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [scale]
  | add _ _ h k => simp [h,k]
  | mul_X _ i h => rw [map_mul,show scale (MvPolynomial.X i) = _ from scale_var i,eval_mul,h,eval_mul,eval_C,eval_X,mul_one]

@[simp] theorem part_zero (k : ℕ) : part 0 k = 0 := by simp [part]
@[simp] theorem part_add (f g : R[X]) (k : ℕ) : part (f+g) k = part f k + part g k := by
  simp [part]
@[simp] theorem part_sub (f g : R[X]) (k : ℕ) : part (f-g) k = part f k - part g k := by
  simp [part]

theorem part_monomial (i : ℕ) (a : R) (k : ℕ) :
    part (monomial i a) k = C ((scale a).coeff k) * X^i := by
  change (Bivariate.swap ((monomial i a).map scale.toRingHom)).coeff k = _
  rw [map_monomial,Bivariate.swap_monomial,coeff_mul_C,coeff_map]
  rfl

theorem part_coeff (f : R[X]) (k i : ℕ) :
    (part f k).coeff i = (scale (f.coeff i)).coeff k := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [part_add,coeff_add,coeff_add,map_add,coeff_add,hf,hg]
  | monomial n a =>
    rw [part_monomial,← C_mul_X_pow_eq_monomial,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> simp

theorem part_degree (f : R[X]) (k : ℕ) : (part f k).natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro r hr
  rw [part_coeff,coeff_eq_zero_of_natDegree_lt hr,map_zero,coeff_zero]

theorem part_all (h : ∀ k, part f k = 0) : f = 0 := by
  ext i : 2
  have hs : scale (f.coeff i) = 0 := by
    ext k : 2
    rw [← part_coeff,h,coeff_zero,coeff_zero]
  rw [← scale_one (f.coeff i),hs,eval_zero,coeff_zero]

theorem part_coeff_zero (h : f.coeff i = 0) (k : ℕ) : (part f k).coeff i = 0 := by
  rw [part_coeff,h,map_zero,coeff_zero]

theorem part_C (a : R) (k : ℕ) : part (C a) k = C ((scale a).coeff k) := by
  ext i : 2
  rw [part_coeff,coeff_C,coeff_C]
  split <;> simp

theorem grade_close_base (f : R[X]) : (scale (closeP f)).coeff 0 = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,coeff_add,hf,hg,zero_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,closeP_C_mul_X_pow,map_mul,scale_var,← mul_assoc,coeff_mul_X_zero]

theorem grade_close (f : R[X]) (k : ℕ) :
    (scale (closeP f)).coeff (k+1) = closeP (part f k) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add closeP,map_add scale,coeff_add,hf,hg,part_add,map_add closeP]
  | monomial n a =>
    rw [part_monomial,← C_mul_X_pow_eq_monomial,closeP_C_mul_X_pow,
      closeP_C_mul_X_pow,map_mul,scale_var,← mul_assoc,coeff_mul_X,coeff_mul_C]

def packed (f : R[X]) : R[X] := f + C (closeP f)

theorem packed_L (x : RTree) : packed x.L = x.D := by rw [packed,closeP_L,D_eq]
theorem packed_sub (f g : R[X]) : packed (f-g) = packed f - packed g := by
  unfold packed
  rw [map_sub,map_sub]
  abel
theorem packed_add (f g : R[X]) : packed (f+g) = packed f + packed g := by
  unfold packed
  rw [map_add,map_add]
  abel

theorem part_packed_zero (f : R[X]) : part (packed f) 0 = part f 0 := by
  rw [packed,part_add,part_C,grade_close_base,map_zero,add_zero]
theorem part_packed_succ (f : R[X]) (k : ℕ) :
    part (packed f) (k+1) = part f (k+1) + C (closeP (part f k)) := by
  rw [packed,part_add,part_C,grade_close]

theorem base_mul (f g : R[X]) : part (f*g) 0 = part f 0 * part g 0 := by
  simp [part]

theorem base_L (x : RTree) : part x.L 0 = X^x.order := by
  induction x using graft_induction with
  | h =>
    rw [Decoration.L_single,order_node,total_zero,Nat.zero_add,pow_one]
    change (Bivariate.swap ((X : R[X]).map scale.toRingHom)).coeff 0 = _
    rw [map_X,Bivariate.swap_Y,coeff_C_zero]
  | k x y hx hy =>
    rw [L_graftR,base_mul,hx,← packed_L,part_packed_zero,hy,order_graftR,pow_add]

theorem base_D (x : RTree) : part x.D 0 = X^x.order := by
  rw [← packed_L,part_packed_zero,base_L]

/-- All homogeneous components of ordinary degree below n vanish. -/
def AtLeast (f : R[X]) (n : ℕ) : Prop := ∀ k < n, part f k = 0

theorem AtLeast.zero (f : R[X]) : AtLeast f 0 := by intro k h; omega

theorem AtLeast.mono (hf : AtLeast f n) (hm : m ≤ n) : AtLeast f m :=
  fun k hk => hf k (hk.trans_le hm)

theorem AtLeast.next (hf : AtLeast f n) (hn : part f n = 0) : AtLeast f (n+1) := by
  intro k hk
  by_cases e : k = n
  · rwa [e]
  exact hf _ (by omega)

theorem AtLeast.add (hf : AtLeast f n) (hg : AtLeast g n) : AtLeast (f+g) n := by
  intro k hk
  rw [part_add,hf k hk,hg k hk,zero_add]

theorem AtLeast.packed_part (hf : AtLeast f n) : part (packed f) n = part f n := by
  cases n with
  | zero => exact part_packed_zero _
  | succ n => rw [part_packed_succ,hf n (by omega),map_zero,map_zero,add_zero]

theorem AtLeast.pack (hf : AtLeast f n) : AtLeast (packed f) n :=
  fun k hk => (hf.mono hk.le).packed_part.trans (hf k hk)

theorem AtLeast.mul (hf : AtLeast f n) (hg : AtLeast g m) : AtLeast (f*g) (n+m) := by
  intro k hk
  unfold part
  rw [map_mul,coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨r,s⟩ hrs
  have he : r+s = k := Finset.mem_antidiagonal.mp hrs
  change part f r * part g s = 0
  by_cases ht : r < n
  · rw [hf _ ht,zero_mul]
  rw [hg s (by omega),mul_zero]

theorem AtLeast.mul_part (hf : AtLeast f n) (hg : AtLeast g m) :
    part (f*g) (n+m) = part f n * part g m := by
  unfold part
  rw [map_mul,coeff_mul]
  apply Finset.sum_eq_single_of_mem (n,m) (Finset.mem_antidiagonal.mpr rfl)
  rintro ⟨r,s⟩ hrs hn
  have he : r+s = n+m := Finset.mem_antidiagonal.mp hrs
  simp only [ne_eq,Prod.mk.injEq] at hn
  change part f r * part g s = 0
  by_cases ht : r < n
  · rw [hf _ ht,zero_mul]
  rw [hg s (by omega),mul_zero]

theorem AtLeast.left (hf : AtLeast f n) (g : R[X]) : AtLeast (g*f) n :=
  by simpa using (AtLeast.zero g).mul hf

theorem AtLeast.right (hf : AtLeast f n) (g : R[X]) : AtLeast (f*g) n :=
  by simpa using hf.mul (AtLeast.zero g)

theorem AtLeast.first_left (hf : AtLeast f n) (g : R[X]) :
    part (g*f) n = part g 0 * part f n := by simpa using (AtLeast.zero g).mul_part hf

theorem AtLeast.first_right (hf : AtLeast f n) (g : R[X]) :
    part (f*g) n = part f n * part g 0 := by simpa using hf.mul_part (AtLeast.zero g)

theorem base_diff {A B : RTree} (h : A.order = B.order) : AtLeast (A.L - B.L) 1 := by
  apply (AtLeast.zero _).next
  rw [part_sub,base_L,base_L,h,sub_self]

end StanleyRed.Triple
