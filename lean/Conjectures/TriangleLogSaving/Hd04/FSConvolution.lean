import Conjectures.TriangleLogSaving.Hd04.FSBasic

/-!
The four-dimensional sieve sum with level Y⁴ dominates the fourth power of
the one-dimensional sum with level Y. We insert one prime at a time.
The two terms in which it occurs once and the term in which it occurs twice
all fit in the same smaller level, since we keep only the union of the supports.
-/

open Finset

namespace HD04.FourSieve

theorem H_insert (c : ℝ) (P : Finset ℕ) {p : ℕ} (h : p ∉ P) (hp : 0 < p) (T : ℕ) :
    H c (insert p P) T = H c P T + w c p * H c P (T / p) := by
  unfold H
  simp only [Finset.sum_filter]
  rw [sum_powerset_insert h, Finset.mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun D hD => ?_)
  have hd : p ∉ D := fun hm => h (mem_powerset.mp hD hm)
  rw [prod_insert hd, prod_insert hd, Nat.mul_comm p]
  simp only [Nat.le_div_iff_mul_le hp, mul_ite, mul_zero]

theorem w_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {p : ℕ} (hp : 9 ≤ p) :
    0 ≤ w c p := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  exact div_nonneg hc (by linarith)

theorem H_nonneg {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 9 ≤ p) (T : ℕ) : 0 ≤ H c P T := by
  apply sum_nonneg
  intro D hD
  exact prod_nonneg fun p hp => w_nonneg hc hc' (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem H_one_le {P : Finset ℕ} (hP : ∀ p ∈ P, 9 ≤ p) {T : ℕ} (hT : 1 ≤ T) :
    1 ≤ H 4 P T := by
  unfold H
  have h : (∅ : Finset ℕ) ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T) := by
    simp [hT]
  rw [← Finset.prod_empty (f := w 4)]
  refine single_le_sum (f := fun D : Finset ℕ => ∏ p ∈ D, w 4 p) (fun D hD => ?_) h
  refine prod_nonneg fun p hp => ?_
  exact w_nonneg (by norm_num) le_rfl (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem H_mono {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 4) {P : Finset ℕ}
    (hP : ∀ p ∈ P, 9 ≤ p) {A B : ℕ} (h : A ≤ B) : H c P A ≤ H c P B := by
  refine sum_le_sum_of_subset_of_nonneg (fun D hD => ?_) (fun D hD _ => ?_)
  · obtain ⟨hm,hd⟩ := mem_filter.mp hD
    exact mem_filter.mpr ⟨hm, hd.trans h⟩
  · exact prod_nonneg fun p hp => w_nonneg hc hc' (hP p (mem_powerset.mp (mem_filter.mp hD).1 hp))

theorem w_double {c : ℝ} (hc : c ≤ 2) {p : ℕ} (hp : 9 ≤ p) :
    w c p + w c p + w c p * w c p ≤ w (2*c) p := by
  have h : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0 : ℝ) < p - c := by linarith
  have h₂ : (0 : ℝ) < p - 2*c := by linarith
  unfold w
  apply (le_div_iff₀ h₂).mpr
  field_simp
  nlinarith only [mul_nonneg (sq_nonneg c) (Nat.cast_nonneg (α := ℝ) p)]

theorem H_mul {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 2) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 9 ≤ p) (A B : ℕ) :
    H c P A * H c P B ≤ H (2*c) P (A*B) := by
  induction P using Finset.induction_on generalizing A B with
  | empty =>
    by_cases ha : A = 0
    · simp [H, Finset.sum_filter, ha]
    by_cases hb : B = 0
    · simp [H, Finset.sum_filter, hb]
    simp [H, Finset.sum_filter, Nat.one_le_iff_ne_zero, ha, hb]
  | @insert p P h ih =>
    have hp := hP p (mem_insert_self _ _)
    have hp₀ : 0 < p := by omega
    have hP' : ∀ q ∈ P, 9 ≤ q := fun q hq => hP q (mem_insert_of_mem hq)
    have hj {a b : ℕ} (hab : a*b ≤ A*B/p) :
        H c P a * H c P b ≤ H (2*c) P (A*B/p) :=
      (ih hP' a b).trans (H_mono (by linarith) (by linarith) hP' hab)
    have h₁ : A / p * B ≤ A * B / p := by
      apply (Nat.le_div_iff_mul_le hp₀).mpr
      rw [Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have h₂ : A * (B / p) ≤ A * B / p := by
      apply (Nat.le_div_iff_mul_le hp₀).mpr
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    have h₃ : A / p * (B / p) ≤ A * B / p :=
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans h₁
    have hw := w_nonneg hc (by linarith) hp
    rw [H_insert c P h hp₀ A, H_insert c P h hp₀ B, H_insert (2*c) P h hp₀ (A*B)]
    calc
      _ = H c P A * H c P B +
          (w c p * (H c P (A/p) * H c P B) + w c p * (H c P A * H c P (B/p)) +
            (w c p * w c p) * (H c P (A/p) * H c P (B/p))) := by ring
      _ ≤ H (2*c) P (A*B) + (w c p + w c p + w c p * w c p) * H (2*c) P (A*B/p) := by
        rw [add_mul, add_mul]
        exact add_le_add (ih hP' A B) (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (hj h₁) hw) (mul_le_mul_of_nonneg_left (hj h₂) hw))
          (mul_le_mul_of_nonneg_left (hj h₃) (mul_nonneg hw hw)))
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (w_double hc' hp)
        (H_nonneg (by linarith) (by linarith) hP' _))

theorem H_four (P : Finset ℕ) (hP : ∀ p ∈ P, 9 ≤ p) (Y : ℕ) :
    H 1 P Y ^ 4 ≤ H 4 P (Y ^ 4) := by
  have h₁ := H_mul (c := 1) (by norm_num) (by norm_num) P hP Y Y
  have h₂ := H_mul (c := 2) (by norm_num) (by norm_num) P hP (Y*Y) (Y*Y)
  norm_num only [mul_one, show (2 : ℝ)*2 = 4 by norm_num] at h₁ h₂
  have h₀ := H_nonneg (c := 1) (by norm_num) (by norm_num) hP Y
  rw [show Y ^ 4 = (Y*Y)*(Y*Y) by ring, show H 1 P Y ^ 4 =
    (H 1 P Y * H 1 P Y)^2 by ring]
  exact (pow_le_pow_left₀ (mul_nonneg h₀ h₀) h₁ 2).trans (by rw [sq]; exact h₂)

end HD04.FourSieve
