import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.StraightReturn
-- SPDX-License-Identifier: Apache-2.0

/- A two-degree recurrence test. The leading coefficient is recovered by
taking differences at every short stride, then applying near_return. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset OGPLongProof.High
open scoped BigOperators Classical

lemma absorb_const {D c : ℝ} (hd : 16 ≤ D) {m n : ℕ} (hc : c ≤ 256)
    (hm : m+2 ≤ n) : c*D^m ≤ D^n := by
  have h0 : 1 ≤ D := by linarith
  calc
    _ ≤ D^2 * D^m := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = D^(m+2) := by rw [mul_comm,pow_add]
    _ ≤ _ := pow_le_pow_right₀ h0 hm

lemma absorb_pow {D : ℝ} (hd : 16 ≤ D) {m n : ℕ} (hm : m ≤ n) : D^m ≤ D^n :=
  pow_le_pow_right₀ (by linarith) hm

lemma quadratic_first {D u v b e : ℝ} {A : ℕ} {P : ℕ → Prop} (hd : 16 ≤ D)
    (hA : D^100 ≤ A) (he : 0 ≤ e) (het : D^100*e ≤ 1)
    (hm : many A D P) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (h : ∀ a, P a → near (u * a^2 + v * a + b) e) :
    ∃ r : ℕ, 0 < r ∧ (r:ℝ) ≤ D^22 ∧ near (r*u) (16*D^72*e/(A:ℝ)^2) := by
  have hD : 0 < D := by linarith
  have ha : (1:ℝ) ≤ A := (one_le_pow₀ (by linarith : 1 ≤ D)).trans hA
  have ha0 : (0:ℝ) < A := by linarith
  have main : ∀ j : ℕ, 1 ≤ j → D^20*j ≤ A →
      ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ D^20 ∧ near (k * (j * (2*u))) (8*D^32*e/A) := by
    intro j hj hjA
    have hd4 : 16 ≤ D^4 := hd.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hj' := (mul_le_mul_of_nonneg_right
      (absorb_pow hd (by decide : 4 ≤ 20)) (Nat.cast_nonneg j)).trans hjA
    obtain ⟨k,hk,hkD,hp'⟩ := many_stride hm hd hp j hj hj'
    have hδ (a : ℕ) (hw : P a ∧ P (a+k*j)) :
        near (a * (2 * (k:ℝ) * j * u) + (u * (k*j:ℝ)^2 + v*(k*j:ℝ))) (2*e) := by
      convert (h _ hw.2).sub (h _ hw.1) using 1 <;> push_cast <;> ring
    have h₁ : (D^4)^4 ≤ A := by rw [← pow_mul]; exact (absorb_pow hd (by decide)).trans hA
    have h₂ : 16*(D^4)^8*(2*e) ≤ 1 := by
      rw [show 16*(D^4)^8*(2*e) = 32*D^32*e by ring]
      exact (mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide : 32+2 ≤ 100)) he).trans het
    obtain ⟨q,hq,hqD,hqu⟩ := linear_return hd4 h₁ (by positivity) h₂ hp' (fun a h => hp a h.1) hδ
    refine ⟨q*k,by positivity,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqD hkD (by positivity) (by positivity)).trans_eq (by ring)
    · convert hqu using 1 <;> push_cast <;> ring
  have h₁ : D^20 ≤ A := (absorb_pow hd (by decide)).trans hA
  have h₂ : 8*(D^20)^2*(8*D^32*e/A) ≤ 1 := by
    rw [show 8*(D^20)^2*(8*D^32*e/A) = 64*D^72*e/A by ring,div_le_one ha0]
    exact (mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide : 72+2 ≤ 100)) he).trans (het.trans ha)
  obtain ⟨q,hq,hqD,hu⟩ := near_return (one_le_pow₀ (by linarith)) h₁ (by positivity) h₂ main
  refine ⟨2*q,by positivity,?_,?_⟩
  · push_cast
    exact (mul_le_mul_of_nonneg_left hqD (by norm_num : (0:ℝ) ≤ 2)).trans
      (absorb_const hd (by norm_num) (by decide))
  · convert hu using 1 <;> push_cast <;> ring

lemma quadratic_return {D u v b e : ℝ} {A : ℕ} {P : ℕ → Prop} (hd : 16 ≤ D)
    (hA : D^100 ≤ A) (he : 0 ≤ e) (het : D^100*e ≤ 1)
    (hm : many A D P) (hp : ∀ a, P a → A ≤ a ∧ a < 2*A)
    (h : ∀ a, P a → near (u * a^2 + v * a + b) e) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ D^26 ∧
      near (q*u) (D^86*e/(A:ℝ)^2) ∧ near (q*v) (D^86*e/A) := by
  have hD : 0 < D := by linarith
  have ha0 : (0:ℝ) < A := lt_of_lt_of_le (by positivity) hA
  obtain ⟨r,hr,hrD,hru⟩ := quadratic_first hd hA he het hm hp h
  have hv : ∀ a, P a → near (a*(r*v) + r*b) (D^75*e) := by
    intro a hw
    have h2 := (near_mul_nat (h a hw) r).sub (near_mul_nat hru (a^2))
    rw [Nat.cast_pow] at h2
    rw [show (a:ℝ)*(r*v)+r*b = r*(u*a^2+v*a+b) - a^2*((r:ℝ)*u) by ring]
    apply h2.mono
    have ha : (a:ℝ) ≤ 2*A := by exact_mod_cast (hp a hw).2.le
    calc
      _ ≤ D^72*e + (2*(A:ℝ))^2 * (16*D^72*e/(A:ℝ)^2) := by
        have hr72 := hrD.trans (absorb_pow hd (by decide : 22 ≤ 72))
        gcongr
      _ = 65*D^72*e := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide)) he
  have ht : 16*D^8*(D^75*e) ≤ 1 := by
    rw [show 16*D^8*(D^75*e)=16*D^83*e by ring]
    exact (mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide : 83+2 ≤ 100)) he).trans het
  obtain ⟨s,hs,hsD,hsv⟩ := linear_return hd ((absorb_pow hd (by decide)).trans hA) (by positivity) ht hm hp hv
  refine ⟨s*r,by positivity,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact (mul_le_mul hsD hrD (by positivity) (by positivity)).trans_eq (by ring)
  · rw [Nat.cast_mul,mul_assoc]
    apply (near_mul_nat hru s).mono
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (calc
      _ ≤ D^4 * (16*D^72*e) := mul_le_mul_of_nonneg_right hsD (by positivity)
      _ = 16*D^76*e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (absorb_const hd (by norm_num) (by decide)) he) (by positivity)
  · rw [Nat.cast_mul,mul_assoc]
    apply hsv.mono
    rw [show 4*D^8*(D^75*e)=4*D^83*e by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (absorb_const hd (by norm_num) (by decide)) he) (by positivity)

end Conjectures.Goldbach.Maynard11over21.Single
