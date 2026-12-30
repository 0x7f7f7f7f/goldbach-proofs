import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Charge
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Freeze
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Discard

-- We compare the two sums using the head error and toll of allezgavin in S24.
open Finset S24
open scoped Classical
namespace HalfSun

private lemma compare_one {L d u R : ℕ} {A : ℝ} {a b : ℂ} (z : ℂ)
    (hf : ‖a - b‖ ≤ A / (R:ℝ)^4 ∧ ‖b‖ ≤ A ∧ (¬d.Coprime L → a = 0 ∧ b = 0)) :
    ‖a*z - (if u.Coprime d then b*z else 0)‖ ≤
    A / (R:ℝ)^4 * (if d.Coprime L then ‖z‖ else 0) +
      A * (if d.Coprime L ∧ ¬u.Coprime d then ‖z‖ else 0) := by
  by_cases hd : d.Coprime L
  · by_cases hu : u.Coprime d
    · have hn : ¬(d.Coprime L ∧ ¬u.Coprime d) := fun h => h.2 hu
      rw [ite_eq_left hu, ite_eq_left hd, ite_eq_right hn, mul_zero, add_zero, ← sub_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right hf.1 (norm_nonneg _)
    · rw [ite_eq_right hu, ite_eq_left hd,
        ite_eq_left (show d.Coprime L ∧ ¬u.Coprime d from ⟨hd,hu⟩), sub_zero, norm_mul]
      have ha : ‖a‖ ≤ A / (R:ℝ)^4 + A :=
        (norm_le_norm_sub_add a b).trans (add_le_add hf.1 hf.2.1)
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  · obtain ⟨ha,hb⟩ := hf.2.2 hd
    simp [hd,ha,hb]

private lemma compare_cost {S : Finset ℕ} {R : ℕ} (hR : 1 ≤ R) (hS : S ⊆ Icc 1 R)
    {A X : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ X)
    {f g : ℕ → ℝ} (hf : ∀ u ∈ S, f u ≤ X) (hg : (∑ u ∈ S, g u) ≤ X) :
    (∑ u ∈ S, (A / (R:ℝ)^4 * f u + A * g u)) ≤ 2*A*X := by
  have hc : (S.card:ℝ) ≤ (R:ℝ)^4 := by
    have h : S.card ≤ R := by simpa [Nat.card_Icc] using card_le_card hS
    exact_mod_cast h.trans (Nat.le_self_pow (by decide : 4 ≠ 0) R)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have hh : (∑ u ∈ S, f u) ≤ (R:ℝ)^4 * X := by
    refine (sum_le_sum hf).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hX
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  refine (add_le_add (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A / (R:ℝ)^4))
    (mul_le_mul_of_nonneg_left hg hA)).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  ring

theorem compare_short (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P L r R n i j : ℕ) (S : Finset ℕ),
    1 ≤ P → 6*577 ∣ L → 1 ≤ r → r ≤ 4 → 1 ≤ R → S ⊆ Icc 1 R →
    slab P n → (∀ u ∈ S, Nat.Prime u) → (∀ u ∈ S, F0 (u*i) (u*j)*R^4 ≤ 50*P^4) →
    ‖(∑ u ∈ S, headError P L r n (u*i,u*j)) -
      ∑ u ∈ S, short P L r u n i j‖ ≤ C * (P:ℝ)^ε := by
  obtain ⟨A,hA,hf⟩ := freeze
  obtain ⟨D,hD,hd⟩ := discard ε hε
  refine ⟨2*A*D, by positivity, ?_⟩
  intro P L r R n i j S hP hL hr hr' hR hS hn hp hb
  have hu (u : ℕ) (hu : u ∈ S) : F0 (u*i) (u*j) ≤ 50*P^4 :=
    (Nat.le_mul_of_pos_right _ (pow_pos hR 4)).trans (hb u hu)
  obtain ⟨hs,hg⟩ := hd P L n i j S hP hL hn hp hu
  rw [← sum_sub_distrib, mul_assoc (2*A) D]
  refine (norm_sum_le ..).trans (le_trans ?_
    (compare_cost hR hS (zero_le_one.trans hA) (by positivity) hs hg))
  apply sum_le_sum
  intro u hsu
  rw [headError, short, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine (norm_sum_le ..).trans (sum_le_sum fun d hds => ?_)
  exact compare_one _ (hf P L r d n (F0 (u*i) (u*j)) R hP hr hr' hds hn hR (hb u hsu))

end HalfSun
