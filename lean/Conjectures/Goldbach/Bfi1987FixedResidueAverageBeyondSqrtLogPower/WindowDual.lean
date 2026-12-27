import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowAverage
-- SPDX-License-Identifier: Apache-2.0

/- The balanced bilinear estimate for the order-three dual. The diagonal
r=B is separated before the bounded multiplicity argument. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical
variable {N : ℕ} [NeZero N]

theorem bi_one {A B s : ℕ} {V : ℕ → ZMod N → ℂ} {β : ℕ → ℂ}
    (hv : ∀ a x, ‖V a x‖ ≤ 1) (hb : ∀ b, ‖β b‖ ≤ 1) : bi A B s V β ≤ 1 := by
  exact meanA_le zero_le_one (fun a _ =>
    av_one fun b _ => bound_mul (hb b) (dual_one (hv a) _ _))

lemma dual_row_estimate {A B H Q : ℕ} {D E : ℝ}
    (hd : 16 ≤ D) (hDE : (8*D^2)^100 ≤ E)
    (hA : E^200 ≤ A) (hB : A ≤ B)
    (hh : 0 < H) (heH : 32*(E^124/(A*B:ℝ))*H ≤ 1) (hQ : ⌊E^31⌋₊ ≤ Q)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1) (r : ℕ) :
    bi A B 2 (fun a => delta (a • stepB N B r) f) (nextB B β r) ≤
      1/D + (if r = B then 1 else 0) + E^4 * rowValue A B (majorEnergy H Q f) r := by
  have hD : 0 < D := by linarith only [hd]
  have hv (a : ℕ) := delta_one hf (a • stepB N B r)
  have h₁ := bi_one (A:=A) (B:=B) (s:=2) hv (nextB_one hβ B r)
  have hr : 0 ≤ rowValue A B (majorEnergy H Q f) r :=
    rowValue_nonneg (majorEnergy_nonneg H Q f)
  by_cases h : r = B
  · rw [ite_eq_left h]
    exact h₁.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity))
  rw [ite_eq_right h,add_zero]
  by_cases hm : 1/D ≤ bi A B 2 (fun a => delta (a • stepB N B r) f) (nextB B β r)
  · have hc := row_to_energy hd hDE hA hB hh heH hQ hf (nextB_one hβ B r) hm
    have hE : 0 < E := lt_of_lt_of_le (by positivity) hDE
    rw [rowValue,ite_eq_right h]
    exact h₁.trans (le_add_of_nonneg_of_le (by positivity) ((div_le_iff₀' (by positivity)).mp hc))
  · exact le_add_of_le_of_nonneg (le_of_not_ge hm) (by positivity)

lemma dual_average_bound {A B H Q K : ℕ} {D E : ℝ}
    (hd : 16 ≤ D) (hDE : (8*D^2)^100 ≤ E)
    (hA : E^200 ≤ A) (ha : 2 ≤ A) (hB : A ≤ B)
    (hN : 4*A*B ≤ N) (hK : DivisorBound A B K)
    (hh : 0 < H) (heH : 32*(E^124/(A*B:ℝ))*H ≤ 1)
    (hQ : ⌊E^31⌋₊ ≤ Q) (hQN : Q*H ≤ N)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {β : ℕ → ℂ} (hβ : ∀ b, ‖β b‖ ≤ 1) :
    (bi A B 3 (fun _ => f) β)^2 ≤
    2 * (1/D + 1/(2*B:ℝ) + E^4 *
      ((K * (N:ℝ) / (4*A*B:ℝ)) * (Q * (((N:ℝ)/H)*‖cube 2 f‖)))) := by
  have hB0 : 0 < B := by omega
  have hS := nonempty_range_iff.mpr (show 2*B ≠ 0 by omega)
  have he : (𝔼 r ∈ range (2*B), if r = B then (1:ℝ) else 0) = 1/(2*B:ℝ) := by
    rw [expect_eq_sum_div_card,card_range]
    simp [show B < 2*B by omega]
  apply (bi_step A B 2 (fun _ => hf) β).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (expect_le_expect (fun r _ => dual_row_estimate hd hDE hA hB hh heH hQ hf hβ r)).trans ?_
  rw [expect_add_distrib,expect_add_distrib,expect_const hS,he,← mul_expect]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (average_offsets ha hN hK _ (majorEnergy_nonneg H Q f)).trans
    (mul_le_mul_of_nonneg_left (majorEnergy_mean hh hQN f) (by positivity))

set_option maxRecDepth 2500 in
lemma choose_energy_window {A B : ℕ} {E : ℝ}
    (hE : 32 ≤ E) (ha : E^200 ≤ A) (hb : 0 < B)
    (hN : 4*A*B ≤ N) :
    ∃ H : ℕ, 0 < H ∧ 32*(E^124/(A*B:ℝ))*H ≤ 1 ∧
      ⌊E^31⌋₊ * H ≤ N ∧ (A*B:ℝ) ≤ E^126*H := by
  have hE0 : 0 < E := by linarith
  have h16 : 16 ≤ E := by linarith
  have ha0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) ha
  have hb1 : (1:ℝ) ≤ B := by exact_mod_cast hb
  let H := ⌊(A*B:ℝ)/E^125⌋₊
  have hl : E^125 ≤ (A*B:ℝ) :=
    (absorb_pow h16 (by decide)).trans (ha.trans (le_mul_of_one_le_right ha0.le hb1))
  have hh : 1 ≤ H := Nat.le_floor ((one_le_div (by positivity)).mpr hl)
  have hm : E^125*H ≤ (A*B:ℝ) := (le_div_iff₀' (by positivity)).mp (Nat.floor_le (by positivity))
  refine ⟨H,hh,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_one (by positivity)]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hE (by positivity : 0 ≤ E^124)).trans_eq
      (by ring : E*E^124=E^125)) (Nat.cast_nonneg H)).trans hm
  · have hq : (⌊E^31⌋₊:ℝ) ≤ E^125 := (Nat.floor_le (by positivity)).trans (absorb_pow h16 (by decide))
    have hle : ⌊E^31⌋₊ * H ≤ A*B := by
      exact_mod_cast (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg H)).trans hm
    exact hle.trans (by nlinarith only [hN])
  · have h₀ := Nat.lt_floor_add_one ((A*B:ℝ)/E^125)
    have hs : (1:ℝ) ≤ H := by exact_mod_cast hh
    have h₁ : (A*B:ℝ)/E^125 ≤ E*H := h₀.le.trans (by
      exact (show (H:ℝ)+1 ≤ 2*H by linarith only [hs]).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hE]) (by positivity)))
    exact ((div_le_iff₀ (by positivity)).mp h₁).trans_eq (by ring)

end Conjectures.Goldbach.Maynard11over21.Single
