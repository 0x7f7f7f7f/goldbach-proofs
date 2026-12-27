import Conjectures.Cuts.Refute9d23e16de781e80561548adf.BlockTailBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Finset
open scoped ContDiff

namespace P61.Base
noncomputable section

def gevreyWeight (H : ℝ) (n : ℕ) : ℝ := H ^ n * (n.factorial : ℝ) ^ 2

def gevreyTerm (H : ℝ) (f : ℝ → ℂ) (x : ℝ) (n : ℕ) : ℝ :=
  ‖iteratedDeriv n f x‖ / gevreyWeight H n

structure gevrey (H : ℝ) (f : ℝ → ℂ) (b : ℝ) : Prop where
  pos : 0 < H
  smooth : ContDiff ℝ ∞ f
  bound : ∀ (x : ℝ) (n : ℕ), (∑ i ∈ range (n+1), gevreyTerm H f x i) ≤ b

variable {H H' a b : ℝ} {f g : ℝ → ℂ}

theorem gevreyWeight_pos (hH : 0 < H) (n : ℕ) : 0 < gevreyWeight H n := by
  unfold gevreyWeight
  have : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  positivity

theorem gevreyTerm_nonneg (hH : 0 < H) (f : ℝ → ℂ) (x : ℝ) (n : ℕ) :
    0 ≤ gevreyTerm H f x n :=
  div_nonneg (norm_nonneg _) (gevreyWeight_pos hH n).le

namespace gevrey

theorem norm_le (hf : gevrey H f a) (x : ℝ) : ‖f x‖ ≤ a := by
  simpa [gevreyTerm, gevreyWeight] using hf.bound x 0

theorem nonneg (hf : gevrey H f a) : 0 ≤ a := (norm_nonneg _).trans (hf.norm_le 0)

theorem deriv_le (hf : gevrey H f a) (x : ℝ) (n : ℕ) :
    ‖iteratedDeriv n f x‖ ≤ a * gevreyWeight H n := by
  apply (div_le_iff₀ (gevreyWeight_pos hf.pos n)).mp
  exact (single_le_sum (f := gevreyTerm H f x)
    (fun i _ => gevreyTerm_nonneg hf.pos f x i) (mem_range.mpr (Nat.lt_succ_self n))).trans
    (hf.bound x n)

theorem const (hH : 0 < H) (z : ℂ) : gevrey H (fun _ => z) ‖z‖ := by
  refine ⟨hH, contDiff_const, fun x n => ?_⟩
  rw [sum_range_succ']
  simp [gevreyTerm, gevreyWeight, iteratedDeriv_const]

theorem mono (hf : gevrey H f a) (h : a ≤ b) : gevrey H f b :=
  ⟨hf.pos, hf.smooth, fun x n => (hf.bound x n).trans h⟩

theorem add (hf : gevrey H f a) (hg : gevrey H g b) :
    gevrey H (fun x => f x + g x) (a + b) := by
  refine ⟨hf.pos, hf.smooth.add hg.smooth, fun x n => ?_⟩
  refine le_trans ?_ (add_le_add (hf.bound x n) (hg.bound x n))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_fun_add (hf.smooth.contDiffAt.of_le (by simp))
    (hg.smooth.contDiffAt.of_le (by simp)), ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (gevreyWeight_pos hf.pos i).le

theorem triangle (u v : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (n : ℕ) :
    (∑ k ∈ range n, ∑ i ∈ range (k+1), u i * v (k-i)) ≤
      (∑ i ∈ range n, u i) * ∑ j ∈ range n, v j := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have he (k : ℕ) : (∑ i ∈ range (k+1), u i * v (k-i)) =
        u 0 * v k + ∑ i ∈ range k, u (i+1) * v (k-(i+1)) := by
      rw [sum_range_succ', Nat.sub_zero, add_comm]
    simp_rw [he, sum_add_distrib, ← mul_sum]
    rw [sum_range_succ' (fun k => ∑ i ∈ range k, u (i+1) * v (k-(i+1)))]
    simp only [sum_range_zero, add_zero, Nat.succ_sub_succ_eq_sub]
    rw [sum_range_succ' u, add_comm _ (u 0), add_mul]
    apply add_le_add (le_refl _)
    refine (ih (fun i => u (i+1)) (fun i => hu _)).trans ?_
    exact mul_le_mul_of_nonneg_left (by rw [sum_range_succ v]; exact le_add_of_nonneg_right (hv n))
      (sum_nonneg fun i _ => hu _)

theorem weight_mul (hH : 0 < H) {i k : ℕ} (hi : i ≤ k) :
    (k.choose i : ℝ) * (gevreyWeight H i * gevreyWeight H (k-i)) ≤ gevreyWeight H k := by
  have hchoose : (1 : ℝ) ≤ k.choose i := by exact_mod_cast Nat.choose_pos hi
  have hfac : (k.choose i : ℝ) * i.factorial * (k-i).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have he : (k.choose i : ℝ) ^ 2 * (gevreyWeight H i * gevreyWeight H (k-i)) =
      gevreyWeight H k := by
    unfold gevreyWeight
    rw [← hfac, show H ^ k = H ^ i * H ^ (k-i) by rw [← pow_add, Nat.add_sub_of_le hi]]
    ring
  rw [← he]
  exact mul_le_mul_of_nonneg_right (by nlinarith)
    (mul_pos (gevreyWeight_pos hH _) (gevreyWeight_pos hH _)).le

theorem leibniz_term (hH : 0 < H) (f g : ℝ → ℂ) (x : ℝ) {i k : ℕ} (hi : i ≤ k) :
    ‖(k.choose i : ℂ) * iteratedDeriv i f x * iteratedDeriv (k-i) g x‖ / gevreyWeight H k ≤
      gevreyTerm H f x i * gevreyTerm H g x (k-i) := by
  unfold gevreyTerm
  rw [norm_mul, norm_mul, Complex.norm_natCast, div_mul_div_comm]
  apply (div_le_div_iff₀ (gevreyWeight_pos hH _)
    (mul_pos (gevreyWeight_pos hH _) (gevreyWeight_pos hH _))).mpr
  calc
    _ = ‖iteratedDeriv i f x‖ * ‖iteratedDeriv (k-i) g x‖ *
        ((k.choose i : ℝ) * (gevreyWeight H i * gevreyWeight H (k-i))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_mul hH hi) (by positivity)

theorem mul (hf : gevrey H f a) (hg : gevrey H g b) :
    gevrey H (fun x => f x * g x) (a * b) := by
  refine ⟨hf.pos, hf.smooth.mul hg.smooth, fun x n => ?_⟩
  have hu := gevreyTerm_nonneg hf.pos f x
  have hv := gevreyTerm_nonneg hf.pos g x
  refine le_trans ?_ ((triangle _ _ hu hv (n+1)).trans
    (mul_le_mul (hf.bound x n) (hg.bound x n) (sum_nonneg fun i _ => hv i) hf.nonneg))
  refine sum_le_sum fun k _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_fun_mul (hf.smooth.contDiffAt.of_le (by simp))
    (hg.smooth.contDiffAt.of_le (by simp))]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (gevreyWeight_pos hf.pos k).le).trans ?_
  rw [sum_div]
  exact sum_le_sum fun i hi => leibniz_term hf.pos f g x (Nat.le_of_lt_succ (mem_range.mp hi))

theorem affine (hf : gevrey H f a) (u w : ℝ) (hH' : 0 < H') (hu : |u| * H ≤ H') :
    gevrey H' (fun x => f (u * x + w)) a := by
  have hs : ContDiff ℝ ∞ (fun x => f (x + w)) :=
    hf.smooth.comp (contDiff_id.add contDiff_const)
  refine ⟨hH', hf.smooth.comp (f := fun x => u * x + w) (by fun_prop), fun x n => ?_⟩
  refine le_trans ?_ (hf.bound (u * x + w) n)
  refine sum_le_sum fun i _ => ?_
  unfold gevreyTerm
  rw [iteratedDeriv_comp_const_smul (n := i) (hs.of_le (by simp)) u,
    iteratedDeriv_comp_add_const, norm_smul, norm_pow, Real.norm_eq_abs]
  apply (div_le_div_iff₀ (gevreyWeight_pos hH' _) (gevreyWeight_pos hf.pos _)).mpr
  rw [mul_comm (|u| ^ i), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold gevreyWeight
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (abs_nonneg u) hf.pos.le) hu i)
    (sq_nonneg _)

theorem mono_parameter (hf : gevrey H f a) (h : H ≤ H') : gevrey H' f a := by
  simpa using hf.affine 1 0 (hf.pos.trans_le h) (by simpa using h)

theorem productBounds (B : Base) (hH : 0 < H) : B.ProductBounds (gevrey H) where
  zero := by simpa using const hH 0
  add := fun hf hg => hf.add hg
  scale := fun hf z => hf.mul (const hH z)
  mono := fun hf h => hf.mono h
  one := by simpa using const hH 1
  mul := fun hf hg => hf.mul hg
  step := by
    intro f b hf d
    apply hf.affine (-B.q) ((1 + B.q) * (bit d - 1 / 2)) hH
    rw [abs_neg, abs_of_pos B.q_pos]
    exact mul_le_of_le_one_left hH.le B.q_lt_one.le

end gevrey

theorem BlockKernel.FactorBounds.gevrey_tail_bound {B : Base} {D : B.BlockKernel} {C : ℝ}
    (h : D.FactorBounds (gevrey H) C) (hd : D.Deletes)
    (hr : 4 * C * B.α⁻¹ ≤ 1 / 2) (l : ℕ) (μ : ℝ) :
    gevrey H (fun x => D.tail l x μ - 1) (8 * Real.pi * C * |μ|) :=
  h.tail_bound (gevrey.productBounds B (h.single false).pos) hd hr l μ

end
end P61.Base
