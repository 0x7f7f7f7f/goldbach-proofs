import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Budget

open Finset S24
open scoped Classical
namespace HalfSun

private lemma first_term {W R Y D e : ℝ} (hw : 100 ≤ W) (hr : 0 ≤ R) (hd : 0 ≤ D)
    (hde : D ≤ e) :
    Real.sqrt (R^2 * Y^4 / W^26) * Real.sqrt (D * e + W * e^2) ≤
      e * Y^2 * R / W^12 := by
  have hw0 : 0 < W := by linarith
  have he := hd.trans hde
  have hc : D * e + W * e^2 ≤ W^2 * e^2 := by
    calc
      _ ≤ e * e + W * e^2 := by gcongr
      _ = (1 + W) * e^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  rw [← Real.sqrt_mul (by positivity),Real.sqrt_le_iff]
  refine ⟨by positivity,(mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq ?_⟩
  field_simp

private lemma scale_gap {P R Y D W e : ℝ}
    (hw : 100 ≤ W) (hr : 1 ≤ R) (hp : 0 ≤ P) (hd : 0 ≤ D)
    (hback : P ≤ 2*R^2*Y) (hrev : Y^2 ≤ 2*D*R^5)
    (hg : W^100 ≤ R) (he : P^2*R^20 ≤ e) :
    W^27 * P^6 ≤ e * Y^2 * D := by
  have hw0 : 1 ≤ W := by linarith
  have hr0 : 0 ≤ R := by linarith
  have hc : 32 * W^27 ≤ R^7 := by
    calc
      _ ≤ W * W^27 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = W^28 := (pow_succ' W 27).symm
      _ ≤ W^100 := pow_le_pow_right₀ hw0 (by decide)
      _ ≤ R := hg
      _ ≤ R^7 := le_self_pow₀ hr (by decide)
  calc
    _ = W^27 * P^2 * P^4 := by ring
    _ ≤ W^27 * P^2 * (2*R^2*Y)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hback 4) (by positivity)
    _ = (16*W^27*P^2*R^8*Y^2) * Y^2 := by ring
    _ ≤ (16*W^27*P^2*R^8*Y^2) * (2*D*R^5) :=
      mul_le_mul_of_nonneg_left hrev (by positivity)
    _ = (32*W^27) * (P^2 * R^13 * Y^2 * D) := by ring
    _ ≤ R^7 * (P^2 * R^13 * Y^2 * D) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (P^2 * R^20) * Y^2 * D := by ring
    _ ≤ _ := by gcongr

private lemma ranges {P Y : ℕ} {W : ℝ} (hw : 100 ≤ W) (hy : Y ≤ P) :
    (Qmax P:ℝ)*Y^2 + (Y:ℝ)^4 ≤ W^2 * (P:ℝ)^2 * (Y:ℝ)^2 ∧
      (top P:ℝ) + (Qmax P:ℝ)^2 ≤ W^4 * (P:ℝ)^4 := by
  have hw2 := pow_le_pow_left₀ (by norm_num) hw 2
  have hw4 := pow_le_pow_left₀ (by norm_num) hw 4
  unfold Qmax top
  push_cast
  constructor
  · calc
      _ = (1024*(P:ℝ)^2 + (Y:ℝ)^2) * (Y:ℝ)^2 := by ring
      _ ≤ (1024*(P:ℝ)^2 + (P:ℝ)^2) * (Y:ℝ)^2 := by gcongr
      _ = 1025 * (P:ℝ)^2 * (Y:ℝ)^2 := by ring
      _ ≤ _ := by gcongr; linarith
  · calc
      _ = (1024+1024^2) * (P:ℝ)^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma last_term {W R Y D e P A H : ℝ} (hw : 0 < W) (hr : 0 ≤ R)
    (hd : 0 < D) (he : 0 ≤ e) (ha : 0 ≤ A) (hh : 0 ≤ H)
    (hA : A ≤ W^2*P^2*Y^2) (hH : H ≤ W^4*P^4)
    (hc : W^27 * P^6 ≤ e * Y^2 * D) :
    Real.sqrt (R^2 * (W * A)) * Real.sqrt (H * e / D) ≤ e * Y^2 * R / W^10 := by
  rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (R^2 * (W * (W^2*P^2*Y^2))) * (W^4*P^4 * e / D) := by gcongr
    _ = W^27 * P^6 * (R^2 * Y^2 * e / (W^20 * D)) := by field_simp
    _ ≤ e * Y^2 * D * (R^2 * Y^2 * e / (W^20 * D)) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

private lemma join_terms {W X H A B : ℝ} (hw : 100 ≤ W) (hh : H ≤ W)
    (hx : 0 ≤ X) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : A ≤ X / W^12) (hv : B ≤ X / W^10) :
    H * (A+B) ≤ X / W^8 := by
  have hw0 : 1 ≤ W := by linarith
  have hm : A ≤ X / W^10 := hu.trans (div_le_div_of_nonneg_left hx (by positivity)
    (pow_le_pow_right₀ hw0 (by decide)))
  calc
    _ ≤ W * (X / W^10 + X / W^10) := mul_le_mul hh (add_le_add hm hv) (by positivity)
      (by positivity)
    _ = 2 * (X / W^9) := by field_simp; ring
    _ ≤ W * (X / W^9) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

theorem two_terms {P R Y D t : ℕ} {W : ℝ} (b : Budget t P W)
    (s : Scale t P R Y D W) (ht : 1 ≤ t) {e : ℝ}
    (he : (P:ℝ)^2 * (R:ℝ)^20 ≤ e) :
    (1 + Real.log (Qmax P)) * (
      Real.sqrt ((R:ℝ)^2 * (Y:ℝ)^4 / W^26) *
        Real.sqrt ((D:ℝ)*e + W*e^2) +
      Real.sqrt ((R:ℝ)^2 * (W * ((Qmax P:ℝ)*Y^2+(Y:ℝ)^4))) *
        Real.sqrt ((((top P:ℝ) + (Qmax P:ℝ)^2) * e) / D)) ≤
    e * (Y:ℝ)^2 * R / W^8 := by
  have hW := b.big
  have hw : 1 ≤ W := by linarith
  have hr : (1:ℝ) ≤ R := by exact_mod_cast s.rp
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D from s.dp)
  have he0 : 0 ≤ e := le_trans (by positivity) he
  have hdY : D ≤ Y^2 := (Nat.le_mul_of_pos_right _ (pow_pos (show 0 < R from s.rp) 5)).trans s.cut
  have hde : (D:ℝ) ≤ e := by
    refine le_trans ?_ he
    calc
      _ ≤ (P:ℝ)^2 := by exact_mod_cast hdY.trans (Nat.pow_le_pow_left s.yu 2)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)
  have hg : W^100 ≤ (R:ℝ) := (pow_le_pow_right₀ hw (show 100 ≤ 100*t by omega)).trans s.gain
  have hc := scale_gap hW hr (Nat.cast_nonneg P) hd.le (Y := (Y:ℝ))
    (by exact_mod_cast s.back) (by exact_mod_cast s.rev) hg he
  obtain ⟨hA,hH⟩ := ranges hW s.yu
  exact join_terms hW b.harm (by positivity) (by positivity) (by positivity)
    (first_term hW (by positivity) hd.le hde)
    (last_term (by positivity) (by positivity) hd he0 (by positivity) (by positivity) hA hH hc)

end HalfSun
