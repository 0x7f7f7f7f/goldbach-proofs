import Mathlib

namespace GemProbe

open Finset

lemma frequent {J : Type} (F : Finset J) (w : J → ℝ)
    (hw : ∀ x ∈ F, 0 ≤ w x) (ht : (∑ x ∈ F, w x) = 1)
    (m : ℕ) (hm : 0 < m) (A : J → Prop) [DecidablePred A]
    (f : J → Fin (64*m) → Prop) [∀ x i, Decidable (f x i)]
    (hsub : ∀ x ∈ F, ∀ i, f x i → A x)
    (h : ∀ i, 1/32 ≤ ∑ x ∈ F, if f x i then w x else 0) :
    1/64 ≤ ∑ x ∈ F.filter (fun x => A x ∧ m ≤ (Finset.univ.filter (f x)).card), w x := by
  let good := fun x => A x ∧ m ≤ (Finset.univ.filter (f x)).card
  have hlow : (2:ℝ)*m ≤ ∑ x ∈ F, ∑ i, if f x i then w x else 0 := by
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (fun i _ => h i))
    simp
    linarith
  have hu (x : J) (hx : x ∈ F) :
      (∑ i, if f x i then w x else 0) ≤
        (m:ℝ) * w x + (64*(m:ℝ)) * (if good x then w x else 0) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    by_cases hgood : good x
    · rw [ite_eq_left hgood]
      have hcard : ((univ.filter (f x)).card : ℝ) ≤ 64*(m:ℝ) := by
        exact_mod_cast (card_filter_le (s := univ) (f x)).trans
          (by rw [card_univ,Fintype.card_fin])
      exact (mul_le_mul_of_nonneg_right hcard (hw _ hx)).trans
        (le_add_of_nonneg_left (mul_nonneg (by positivity) (hw _ hx)))
    · rw [ite_eq_right hgood,mul_zero,add_zero]
      have hcard : (univ.filter (f x)).card ≤ m := by
        by_contra! hgt
        obtain ⟨i,hi⟩ := card_pos.mp (hm.trans hgt)
        exact hgood ⟨hsub x hx _ (mem_filter.mp hi).2,hgt.le⟩
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (hw _ hx)
  have hsum := hlow.trans (sum_le_sum hu)
  rw [sum_add_distrib,← mul_sum,← mul_sum,ht,mul_one] at hsum
  rw [sum_filter]
  change (1:ℝ)/64 ≤ ∑ x ∈ F, if good x then w x else 0
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 64*m by positivity)
  linarith

end GemProbe
