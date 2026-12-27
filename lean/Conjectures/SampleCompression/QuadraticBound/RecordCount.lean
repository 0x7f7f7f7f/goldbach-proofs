import Conjectures.SampleCompression.QuadraticBound.History

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.RecordCount

open Finset Real

variable {A B I : Type*} {n : ℕ}

abbrev Letter (A B : Type*) := Option (A × Option B)
abbrev Word (A B : Type*) (n : ℕ) := Fin n → Letter A B

def used : Letter A B → ℝ
  | none => 0
  | some _ => 1

def early : Letter A B → ℝ
  | some (_, some _) => 1
  | _ => 0

def segments (w : Word A B n) := ∑ j, used (w j)
def skeletons (w : Word A B n) := ∑ j, early (w j)

section Code

variable [Fintype A] [Fintype B] [Fintype I]

private def weight (s u : ℝ) (v : Letter A B) :=
  exp (-(used v * s + early v * u))

private theorem letter_sum {s u : ℝ} (hn : 0 < (n : ℝ))
    (ha : 2 * (n : ℝ) * Fintype.card A ≤ exp s)
    (hb : (Fintype.card B : ℝ) ≤ exp u) :
    (∑ v : Letter A B, weight s u v) ≤ exp (1/(n : ℝ)) := by
  have hu : Fintype.card B * exp (-u) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (exp_pos u)).mpr hb
  have hs : 2 * Fintype.card A * exp (-s) ≤ 1 / (n : ℝ) := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos s) hn]
    linarith only [ha]
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, weight, used, early, zero_mul, one_mul, add_zero,
    neg_zero, exp_zero, neg_add, exp_add, sum_const, card_univ, nsmul_eq_mul]
  apply le_trans _ (add_one_le_exp _)
  have h := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ Fintype.card A * exp (-s) by positivity)
  linarith only [hs, h]

private theorem word_sum {s u : ℝ} (hn : 0 < (n : ℝ))
    (ha : 2 * (n : ℝ) * Fintype.card A ≤ exp s)
    (hb : (Fintype.card B : ℝ) ≤ exp u) :
    (∑ w : Word A B n, ∏ j, weight s u (w j)) ≤ exp 1 := by
  rw [← Fintype.prod_sum (fun _ : Fin n => @weight A B s u)]
  calc
    _ ≤ ∏ _ : Fin n, exp (1/(n : ℝ)) := by
      exact prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (exp_pos _).le)
        (fun _ _ => letter_sum hn ha hb)
    _ = exp 1 := by
      rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul,
        mul_one_div, div_self hn.ne']

theorem cardinal {s u F : ℝ} (hn : 0 < (n : ℝ))
    (ha : 2 * (n : ℝ) * Fintype.card A ≤ exp s)
    (hb : (Fintype.card B : ℝ) ≤ exp u)
    (record : I → Word A B n) (inj : Function.Injective record)
    (pay : ∀ i, segments (record i) * s + skeletons (record i) * u ≤ F) :
    (Fintype.card I : ℝ) ≤ exp (1 + F) := by
  classical
  have h : Fintype.card I * exp (-F) ≤ exp 1 := by
    calc
      _ = ∑ _ : I, exp (-F) := by simp
      _ ≤ ∑ i, ∏ j, weight s u (record i j) := by
        apply sum_le_sum
        intro i _
        unfold weight
        rw [← exp_sum, sum_neg_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
        exact exp_le_exp.mpr (neg_le_neg (pay i))
      _ = ∑ w ∈ univ.image record, ∏ j, weight s u (w j) := by
        rw [sum_image inj.injOn]
      _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => prod_nonneg fun _ _ => (exp_pos _).le)).trans (word_sum hn ha hb)
  rw [exp_neg, ← div_eq_mul_inv] at h
  rw [exp_add]
  exact (div_le_iff₀ (exp_pos F)).mp h

end Code

section Accounting

variable {C d L a k m : ℝ}

inductive Slot (C d L a k m : ℝ) :
    Letter A B → ℝ → ℝ → ℕ → ℝ → Prop where
  | idle : Slot C d L a k m none 0 0 0 0
  | normal (x : A) {t : ℝ} (elapsed : 1 ≤ 2*k*t) :
      Slot C d L a k m (some (x,none)) t 0 0 0
  | transfer (x : A) (y : B) {t g : ℝ} {j : ℕ} (elapsed : 0 ≤ t)
      (gain : a ≤ C*g) (width : (j : ℝ) * (d*L) ≤ 2*a*m) :
      Slot C d L a k m (some (x,some y)) t g j 0
  | last (x : A) (y : Option B) {t : ℝ} (elapsed : 0 ≤ t) :
      Slot C d L a k m (some (x,y)) t 0 0 1

structure Account (C d L a k m : ℝ) (w : Word A B n) where
  clock : ℕ → ℝ
  H : ℕ → ℝ
  added : Fin n → ℕ
  last : Fin n → ℝ
  check : ∀ j : Fin n, Slot C d L a k m (w j)
    (clock (j.val+1) - clock j.val) (H (j.val+1) - H j.val) (added j) (last j)
  time : clock n - clock 0 ≤ 2
  trace : H n - H 0 ≤ C*d*L
  final_slot : ∑ j, last j ≤ 1

private lemma telescope (f : ℕ → ℝ) :
    ∑ j : Fin n, (f (j.val+1) - f j.val) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j)]
  exact sum_range_sub _ _

namespace Account

variable {w : Word A B n} (r : Account C d L a k m w)
include r

theorem skeleton_cost (hc : 0 ≤ C) (ha : 0 < a) :
    skeletons w * a ≤ C^2*d*L + a := by
  have hi (j : Fin n) : early (w j) * a ≤
      C * (r.H (j.val+1) - r.H j.val) + r.last j * a := by
    generalize he : w j = e
    have h := r.check j
    rw [he] at h
    generalize r.H (j.val+1) - r.H j.val = z at h ⊢
    generalize r.last j = b at h ⊢
    generalize r.clock (j.val+1) - r.clock j.val = t at h
    generalize r.added j = q at h
    cases h with
    | last x y ht => cases y <;> simp [early, ha.le]
    | transfer x y ht hg hw => simpa [early] using hg
    | _ => simp [early]
  have h := sum_le_sum (s := univ) (fun j _ => hi j)
  rw [← sum_mul, sum_add_distrib, ← mul_sum, telescope, ← sum_mul] at h
  unfold skeletons
  linarith only [h, mul_le_mul_of_nonneg_left r.trace hc,
    mul_le_mul_of_nonneg_right r.final_slot ha.le]

theorem count (hk : 0 ≤ k) :
    segments w ≤ 4*k + skeletons w + 1 := by
  have hi (j : Fin n) : used (w j) ≤ 2*k * (r.clock (j.val+1) - r.clock j.val)
      + early (w j) + r.last j := by
    have h := r.check j
    generalize w j = e at h ⊢
    generalize r.H (j.val+1) - r.H j.val = z at h
    generalize r.last j = b at h ⊢
    generalize r.clock (j.val+1) - r.clock j.val = t at h ⊢
    generalize r.added j = q at h
    cases h with
    | normal x ht => simpa [early, used] using ht
    | idle => simp [early, used]
    | transfer x y ht hg hw => simp [early, used, mul_nonneg (by positivity : 0 ≤ 2*k) ht]
    | last x y ht =>
      have hn := mul_nonneg (by positivity : 0 ≤ 2*k) ht
      cases y <;> simp [early, used] <;> linarith
  have h := sum_le_sum (s := univ) (fun j _ => hi j)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, telescope] at h
  unfold segments skeletons
  linarith only [h, mul_le_mul_of_nonneg_left r.time hk, r.final_slot]

theorem permanent (hc : 0 ≤ C) (hd : 0 < d) (hl : 0 < L) (hm : 0 ≤ m) :
    ((∑ j, r.added j : ℕ) : ℝ) ≤ 2*C^2*m := by
  have hi (j : Fin n) : (r.added j : ℝ) * (d*L) ≤
      (2*m*C) * (r.H (j.val+1) - r.H j.val) := by
    have h := r.check j
    generalize w j = e at h
    generalize r.H (j.val+1) - r.H j.val = z at h ⊢
    generalize r.last j = b at h
    generalize r.clock (j.val+1) - r.clock j.val = t at h
    generalize r.added j = q at h ⊢
    cases h with
    | transfer x y ht hg hw => linarith only [hw, mul_le_mul_of_nonneg_right hg hm]
    | _ => simp
  have h := sum_le_sum (s := univ) (fun j _ => hi j)
  rw [← sum_mul, ← mul_sum, telescope] at h
  apply le_of_mul_le_mul_right _ (mul_pos hd hl)
  rw [Nat.cast_sum]
  linarith only [h, mul_le_mul_of_nonneg_left r.trace (by positivity : 0 ≤ 2*m*C)]

end Account
end Accounting

end SampleCompression.RecordCount
end
