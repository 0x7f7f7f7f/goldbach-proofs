import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowSaving
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.WindowNorm
-- SPDX-License-Identifier: Apache-2.0

/- Both the linear and cubic tests for a dyadic product use the same
bilinear mean. A large linear test forces a short denominator. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

def ProductTest (A B : ℕ) (f : ℕ → ℂ) (δ : ℝ) : Prop :=
  ∀ β : ℕ → ℂ, (∀ b, ‖β b‖ ≤ 1) →
    meanA A (fun a => ‖𝔼 b ∈ range B, β b * f (a*b)‖) ≤ δ

variable {N : ℕ} [NeZero N]

set_option maxRecDepth 2500 in
lemma product_dual {A B K : ℕ} {R E : ℝ}
    (hr : 2 ≤ R) (hRE : (8*(8*R^2)^2)^100 ≤ E)
    (hA : E^200 ≤ A) (hB : A ≤ B)
    (hN : 4*A*B ≤ N) (hN' : (N:ℝ) ≤ E*(A*B:ℝ))
    (hK : DivisorBound A B K) (hK' : (K:ℝ) ≤ E)
    {f : ZMod N → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∀ k, ‖coeff f k‖ ≤ 1/E^165) :
    ProductTest A B (fun n => dual 3 f n) (1/R) := by
  have h0 : 1 ≤ R := by linarith
  have h1 : 1 ≤ 8*R^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h0)
  have h2 : 1 ≤ 8*(8*R^2)^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h1)
  have hE : 1 ≤ E := le_trans (one_le_pow₀ h2) hRE
  have hE0 : 0 < E := zero_lt_one.trans_le hE
  have he : 1/E^165 ≤ 1 := one_div_le_one_div_of_le one_pos (one_le_pow₀ hE) |>.trans_eq one_div_one
  have hu := (cube_minor hf hc).trans
    (by rw [sq];exact mul_le_of_le_one_right (by positivity) he : (1/E^165)^2 ≤ 1/E^165)
  intro β hβ
  simpa only [Nat.cast_mul,bi,innerBi] using balanced_dual hr hRE hA hB hN hN' hK hK' hf hβ hu

lemma char_coeff (k j : ZMod N) : coeff (fun x => star (character k x)) j =
    if j = k then 1 else 0 := by
  have h : coeff (fun x => star (character k x)) j = 𝔼 x, character (j-k) x := by
    unfold coeff
    exact expect_congr rfl fun x _ => by rw [character_sub,mul_comm]
  rw [h]
  by_cases he : j = k
  · simp [he,character]
  rw [ite_eq_right he,character_orthogonal (sub_ne_zero.mpr he)]

lemma dual_char (k x : ZMod N) :
    dual 2 (fun y => star (character k y)) x = character k x := by
  rw [dual_two_dft,sum_eq_single k]
  · rw [char_coeff];simp
  · intro j _ h
    rw [char_coeff];simp [h]
  · simp

lemma product_minor {A B : ℕ} {R : ℝ}
    (hr : 2 ≤ R) (hA : (8*R^2)^4 ≤ A) (hB : 16*(8*R^2)^9 ≤ B)
    (k : ZMod N) (hk : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ (8*R^2)^4 →
      ¬ near (q*fraction k) (4*(8*R^2)^8*(8*R^2/B)/A)) :
    ProductTest A B (fun n => character k n) (1/R) := by
  intro β hβ
  have hR : 0 < R := by linarith
  have hd : 16 ≤ 8*R^2 := by nlinarith
  have ha : 0 < A := by exact_mod_cast (show (0:ℝ) < A from lt_of_lt_of_le (by positivity) hA)
  have hb : 0 < B := by exact_mod_cast (show (0:ℝ) < B from lt_of_lt_of_le (by positivity) hB)
  let f := fun x => star (character k x)
  have hf (a : ℕ) (x : ZMod N) : ‖f x‖ ≤ 1 := by simp [f,character_norm]
  by_contra! hc
  have h : 1/R ≤ bi A B 2 (fun _ => f) β := by
    simpa only [bi,innerBi,f,dual_char,Nat.cast_mul] using hc.le
  obtain ⟨P,w,ψ,hp,hm,hc',hw⟩ := large_window_test ha hb hR hf hβ h
  have hw' (a : ℕ) (hpa : P a) :
      near (a*fraction k + -ψ) (8*R^2/B) := by
    have hwa : w a = k := by
      by_contra hne
      have hz := hc' a hpa
      simp only [f,char_coeff,hne,ite_false,norm_zero] at hz
      exact (not_le_of_gt (by positivity)) hz
    simpa only [hwa,sub_eq_add_neg] using hw a hpa
  have he : 16*(8*R^2)^8*(8*R^2/B) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_assoc,← pow_succ]
    exact hB
  obtain ⟨q,hq,hq',hwq⟩ := linear_return hd hA (by positivity) he hm
    (fun a hpa => (hp a hpa).2) hw'
  exact hk q hq hq' hwq

end Conjectures.Goldbach.Maynard11over21.Single
