import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowPair
-- SPDX-License-Identifier: Apache-2.0

/- Frequency selection after one differencing step on the third dual
cube. The same increment is selected on many rows by Parseval. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma popular_weight {ι : Type} [Fintype ι] [Nonempty ι] {D : ℝ} {A : ℕ}
    (P : ℕ → Prop) (i : ℕ → ι) (W : ι → ℝ) (hd : 0 < D)
    (hw : ∑ j, (W j)^2 ≤ 1)
    (hm : 1/D ≤ 𝔼 a ∈ range (2*A), if P a then W (i a) else 0) :
    ∃ j, many A (D^2) (fun a => P a ∧ i a = j) := by
  let Y (j : ι) (a : ℕ) := if P a ∧ i a = j then (1:ℝ) else 0
  let S := range (2*A)
  obtain ⟨j,_,hj⟩ := exists_max_image (univ : Finset ι) (fun j => 𝔼 a ∈ S, Y j a) univ_nonempty
  have hY : 0 ≤ 𝔼 a ∈ S, Y j a := expect_nonneg (by intros; unfold Y; split <;> norm_num)
  have he (a) : (if P a then W (i a) else 0)^2 = ∑ k, (W k)^2 * Y k a := by
    by_cases ha : P a
    · simp [Y,ha]
    · simp [Y,ha]
  have hL : 1/D^2 ≤ 𝔼 a ∈ S, Y j a := by
    rw [← one_pow 2,← div_pow]
    refine ((pow_le_pow_left₀ (by positivity) hm 2).trans (sq_av _ _)).trans ?_
    simp_rw [he]
    have hcomm : (𝔼 a ∈ S, ∑ k, (W k)^2 * Y k a) =
        ∑ k, (W k)^2 * 𝔼 a ∈ S, Y k a := by
      simp only [expect_eq_sum_div_card,← mul_div_assoc,← sum_div]
      rw [sum_comm]; simp only [mul_sum]
    rw [hcomm]
    exact (sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left (hj k hk)
      (sq_nonneg (W k)))).trans (by rw [← sum_mul]; exact mul_le_of_le_one_left hY hw)
  refine ⟨j,hL.trans (expect_le_expect ?_)⟩
  intro a _
  by_cases ha : P a <;> by_cases h : i a = j <;> simp [Y,ha,h]

variable {N : ℕ} [NeZero N]

def frow (f : ZMod N → ℂ) (t : ZMod N) (P : ℕ → Prop) (k : ℕ → ZMod N) (a : ℕ) (x : ZMod N) :=
  star (f (x+a • t)) * wave P k a x

lemma frow_support {A : ℕ} {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : ZMod N) {P : ℕ → Prop} (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (k : ℕ → ZMod N) : boxSupport A (frow f t P k) := by
  have h := wave_support k hp
  exact ⟨fun a x => bound_mul (by rw [norm_star]; exact hf _) (h.1 a x),
    fun a ha x => by simp [frow,h.2 a ha]⟩

lemma row_correlation (f : ZMod N → ℂ) (t : ZMod N) (P : ℕ → Prop) (k : ℕ → ZMod N)
    (a d : ℕ) :
    ‖𝔼 x, OGPLongProof.High.diff (d,0) (frow f t P k) a x‖ =
      if P a ∧ P (a+d) then
        ‖coeff (fun x => star (f x) * f (x + d • t)) (k a - k (a+d))‖ else 0 := by
  by_cases h : P a ∧ P (a+d)
  · rw [ite_eq_left h]
    let u := k a - k (a+d)
    have he : (𝔼 x, (star (f x) * f (x + d • t)) * character u x) =
        (𝔼 x, OGPLongProof.High.diff (d,0) (frow f t P k) a x) * character u (a • t) := by
      rw [← OGPLongProof.High.translate (a • t) (fun x => (star (f x) * f (x + d • t)) * character u x),expect_mul]
      refine expect_congr rfl fun x _ => ?_
      rw [character_add]
      simp only [u,OGPLongProof.High.diff,frow,wave,add_zero,h.1,h.2,ite_true, add_smul,add_assoc,star_mul,star_star,character_sub]
      ring
    rw [coeff,he,norm_mul,character_norm,mul_one]
  · rw [ite_eq_right h]
    push Not at h
    have hz (x : ZMod N) : OGPLongProof.High.diff (d,0) (frow f t P k) a x = 0 := by
      by_cases h₁ : P a
      · simp [OGPLongProof.High.diff,frow,wave,h h₁]
      · simp [OGPLongProof.High.diff,frow,wave,h₁]
    rw [expect_eq_zero (fun x _ => hz x),norm_zero]

end Conjectures.Goldbach.Maynard11over21.Single
