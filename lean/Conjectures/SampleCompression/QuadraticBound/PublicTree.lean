import Conjectures.SampleCompression.QuadraticBound.FinishSteps

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicTree

open Finset Real RecordCount Finish Finish.Conditional History
open scoped Classical

variable {S A B : Type*} {n : ℕ}

structure Kernel (S A B : Type*) [Fintype A] [Fintype B] where
  prob : S → Letter A B → ℝ
  nonneg : ∀ s a, 0 ≤ prob s a
  total : ∀ s, ∑ a, prob s a = 1
  next : S → Letter A B → S

private theorem split (f : Word A B (n+1) → ℝ) [Fintype A] [Fintype B] :
    ∑ w, f w = ∑ a, ∑ w : Word A B n, f (Fin.cons a w) := by
  let e : Letter A B × Word A B n ≃ Word A B (n+1) := Fin.consEquiv fun _ => Letter A B
  rw [← Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl), Fintype.sum_prod_type]
  rfl

private lemma past_cons (a : Letter A B) (w : Word A B n) (j : Fin n) :
    past (Fin.cons a w) j.succ = Fin.cons a (past w j) := by
  funext i
  cases i using Fin.cases <;> simp [past]

namespace Kernel

variable [Fintype A] [Fintype B] (K : Kernel S A B)

def run (s : S) (w : Word A B n) : ℕ → S
  | 0 => s
  | j+1 => if h : j < n then K.next (run s w j) (w ⟨j,h⟩) else run s w j

@[simp] theorem begin_run (s : S) (w : Word A B n) : K.run s w 0 = s := rfl

theorem advance (s : S) (w : Word A B n) (j : Fin n) :
    K.run s w (j.val+1) = K.next (K.run s w j.val) (w j) := by
  rw [run, dite_eq_left j.isLt]

private lemma at_cons (s : S) (a : Letter A B) (w : Word A B n) (j : ℕ) :
    K.run s (Fin.cons a w) (j+1) = K.run (K.next s a) w j := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run, run.eq_2 K (K.next s a) w]
    by_cases h : j < n
    · rw [dite_eq_left (Nat.succ_lt_succ h), dite_eq_left h, ih]
      exact congrArg _ (Fin.cons_succ (α := fun _ => Letter A B) a w ⟨j,h⟩)
    · rw [dite_eq_right (by omega), dite_eq_right h, ih]

theorem same {u w : Word A B n} (s : S) (j : Fin n) (h : past u j = past w j) :
    K.run s u j.val = K.run s w j.val := by
  suffices ∀ k ≤ j.val, K.run s u k = K.run s w k from this _ le_rfl
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro hk
    have ht : k < n := lt_trans hk j.isLt
    have eq := congrFun h (⟨k,ht⟩ : Fin n)
    have lt : (⟨k,ht⟩ : Fin n) < j := hk
    simp only [past, ite_eq_left lt] at eq
    rw [run, run.eq_2 K s w, dite_eq_left ht, dite_eq_left ht, eq,
      ih (Nat.le_of_succ_le hk)]

def weight (s : S) (w : Word A B n) := ∏ j, K.prob (K.run s w j.val) (w j)

theorem weight_nonneg (s : S) (w : Word A B n) : 0 ≤ K.weight s w :=
  prod_nonneg fun _ _ => K.nonneg _ _

lemma weight_cons (s : S) (a : Letter A B) (w : Word A B n) :
    K.weight s (Fin.cons a w) = K.prob s a * K.weight (K.next s a) w := by
  unfold weight
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, begin_run, Fin.cons_zero, Fin.cons_succ, Fin.val_succ, at_cons]

theorem weight_total (s : S) (n : ℕ) : ∑ w : Word A B n, K.weight s w = 1 := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [split]
    simp only [weight_cons, ← mul_sum, ih, mul_one, K.total]

theorem resample (s : S) (j : Fin n) (f : Word A B n → ℝ)
    (g : S → Letter A B → ℝ) :
    (∑ w, K.weight s w * (f (past w j) * g (K.run s w j.val) (w j))) =
    ∑ w, K.weight s w * (f (past w j) *
      ∑ a, K.prob (K.run s w j.val) a * g (K.run s w j.val) a) := by
  induction n generalizing s with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      have hp (w : Word A B (n+1)) : past w 0 = fun _ => none := by
        funext k; simp [past]
      simp only [hp, Fin.val_zero, begin_run]
      rw [← sum_mul, K.weight_total, one_mul]
      rw [split]
      simp only [weight_cons, Fin.cons_zero, ← sum_mul, ← mul_sum,
        K.weight_total, mul_one]
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    | succ j =>
      rw [split, split]
      simp only [weight_cons, past_cons, Fin.val_succ, at_cons, Fin.cons_succ, mul_assoc,
        ← mul_sum]
      apply sum_congr rfl
      intro a _
      exact congrArg (K.prob s a * ·) (ih (K.next s a) j (fun w => f (Fin.cons a w)))

abbrev Leaf (s : S) (n : ℕ) := {w : Word A B n // 0 < K.weight s w}

variable {K} {s : S}

def p (w : K.Leaf s n) := K.weight s w.val

def state (w : K.Leaf s n) (j : ℕ) := K.run s w.val j

def before (j : Fin n) (w : K.Leaf s n) := past w.val j

lemma positive (w : K.Leaf s n) (j : Fin n) :
    0 < K.prob (state w j.val) (w.val j) := by
  rcases (K.nonneg (state w j.val) (w.val j)).eq_or_lt with he | hp
  · exact False.elim (w.property.ne' (prod_eq_zero (mem_univ j) he.symm))
  exact hp

lemma support_sum (K : Kernel S A B) (s : S) (f : Word A B n → ℝ) :
    (∑ w : K.Leaf s n, p w * f w.val) = ∑ w, K.weight s w * f w := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w => 0 < K.weight s w)
    (fun w => K.weight s w * f w)]
  have z (w : {w : Word A B n // ¬0 < K.weight s w}) :
      K.weight s w.val * f w.val = 0 := by
    rw [le_antisymm (le_of_not_gt w.property) (K.weight_nonneg _ _), zero_mul]
  simp only [z,sum_const_zero,add_zero,p]

lemma p_total (K : Kernel S A B) (s : S) (n : ℕ) :
    ∑ w : K.Leaf s n, p w = 1 := by
  simpa [K.weight_total] using K.support_sum s (fun _ : Word A B n => 1)

lemma prefix_total (j : Fin n) (u : Word A B n)
    (hu : 0 < mass (p (K := K) (s := s)) (before j) u) :
    ∑ w : K.Leaf s n, given p (before j) u w = 1 := by
  unfold given
  have hx := mul_inv_cancel₀ hu.ne'
  unfold mass at hx
  rw [sum_filter, sum_mul] at hx
  simpa only [ite_mul, zero_mul, mass, div_eq_mul_inv, sum_filter] using hx

lemma compare (j : Fin n) (u : Word A B n) (g : S → Letter A B → ℝ)
    (h : ∀ x, ∑ a, K.prob x a * g x a ≤ 0) :
    (∑ w : K.Leaf s n, given p (before j) u w *
      g (state w j.val) (w.val j)) ≤ 0 := by
  let f := fun v : Word A B n => if v = u then (1:ℝ) else 0
  let b := mass (p (K := K) (s := s)) (before j) u
  have hb : 0 ≤ b := sum_nonneg fun w _ => w.property.le
  calc
    _ = (∑ w : K.Leaf s n, p w * (f (past w.val j) *
        g (K.run s w.val j.val) (w.val j))) * b⁻¹ := by
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      simp only [given, before, f, b, state]
      by_cases e : past w.val j = u <;> simp [e] <;> ring
    _ ≤ 0 := by
      rw [K.support_sum s (fun w => f (past w j) * g (K.run s w j.val) (w j)),
        K.resample]
      refine mul_nonpos_of_nonpos_of_nonneg (sum_nonpos fun w _ => ?_) (inv_nonneg.mpr hb)
      exact mul_nonpos_of_nonneg_of_nonpos (K.weight_nonneg _ _)
        (mul_nonpos_of_nonneg_of_nonpos (by unfold f; split <;> norm_num) (h _))

end Kernel

end SampleCompression.PublicTree
end
