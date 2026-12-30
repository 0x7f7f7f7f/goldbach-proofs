import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Trunc
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Euler
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Local
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Expand
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.LBounds
import Conjectures.SunTwentyFour.ManyShortHeadsWithPrescribedRoot.Energy

open Finset
namespace Heads

private lemma absL {b : ℕ} (hb : 1 ≤ b) : |L b| ≤ 1 := by
  obtain ⟨hl, hu⟩ := L_bounds hb
  rwa [abs_of_nonneg (by linarith : 0 ≤ L b)]

private lemma close (a r T B Z q s : ℕ) (ht : T ≤ B) (hq : 1 ≤ q) (hb : q ≤ B)
    (hz : q ≤ Z) : ‖residual (poly a r) T B Z q s‖ ≤ 6 := by
  let P := poly a r
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have bp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B from hq.trans hb)
  have he : residual P T B Z q s = (χ q : ℂ) / (q:ℂ) *
      ((L (B/q):ℂ) * (waves P T q s - (T:ℂ) * mode P q s) +
        ((L (B/q) - L B : ℝ) : ℂ) * T * mode P q s) := by
    rw [residual, ite_eq_left (small_dvd hq hz)]
    push_cast
    ring
  rw [he, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
  calc
    _ ≤ 1 / (q:ℝ) * (1 * (2*q) + (4*q/B) * B * 1) := by
      have hT : (T:ℝ) ≤ B := by exact_mod_cast ht
      have ha := abs_χ q
      have hl := absL (show 1 ≤ B/q from Nat.div_pos hb hq)
      have hw := waves_approx P (root_poly a r) T q s hq
      have herr := L_error (hq.trans hb) hq hb
      have hm := mode_le P q s
      gcongr
    _ = 6 := by field_simp; ring

private lemma crude (P : ℕ → ℕ) (T B Z q s : ℕ) (hq : 1 ≤ q) (hb : q ≤ B) :
    ‖residual P T B Z q s‖^2 ≤
      2 * (‖waves P T q s‖^2 / (q:ℝ)^2 + ((T:ℝ)/q)^2 * (‖waves P q q s‖^2 / (q:ℝ)^2)) := by
  have h : ‖residual P T B Z q s‖ ≤
      ‖waves P T q s‖ / q + ((T:ℝ)/q) * (‖waves P q q s‖ / q) := by
    rw [residual]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
        Nat.abs_cast, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_left (by positivity)
        ((mul_le_of_le_one_left (abs_nonneg _) (abs_χ q)).trans (absL (Nat.div_pos hb hq)))
    · split
      · rw [norm_mul, mode, norm_div, Complex.norm_natCast, Complex.norm_real,
          Real.norm_eq_abs, abs_div, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [mul_assoc]
        exact mul_le_of_le_one_right (by positivity)
          ((mul_le_of_le_one_left (abs_nonneg _) (absL (hq.trans hb))).trans (abs_χ q))
      · rw [norm_zero]
        positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [← div_pow, ← div_pow, ← mul_pow]
  nlinarith [sq_nonneg (‖waves P T q s‖ / q - ((T:ℝ)/q) * (‖waves P q q s‖ / q))]


private lemma energyDiv (a r U T q : ℕ) (hu : 1 ≤ U) (hut : U ≤ T) (h : U^10 < q) :
    (∑ s ∈ fr q, ‖waves (poly a r) T q s‖^2 / (q:ℝ)^2) ≤
      2000000000000 * (T:ℝ)^2 / (U * (q:ℝ)) := by
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have up : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U from hu)
  have ht : (T:ℝ) ≤ (T:ℝ)^2 / U := by
    rw [le_div_iff₀ up, sq]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hut) (by positivity)
  rw [← sum_div]
  calc
    _ ≤ 1000000000000 * (q : ℝ) * ((T:ℝ)^2 / U + T) / q^2 :=
      div_le_div_of_nonneg_right (energy a r U T q hu h) (by positivity)
    _ ≤ 1000000000000 * (q : ℝ) * ((T:ℝ)^2 / U + (T:ℝ)^2 / U) / q^2 := by gcongr
    _ = _ := by field_simp; ring

private lemma eachQ (a r U Z T B q : ℕ) (hu : 1 ≤ U) (hz : Z = U^10)
    (ht : Z^4 ≤ T) (hb : T ≤ B) (hq : 1 ≤ q) (hqb : q ≤ B) :
    ∑ s ∈ fr q, ‖residual (poly a r) T B Z q s‖^2 ≤
      10000000000000 * (T:ℝ)^2 / (U * (q:ℝ)) := by
  have uz : U ≤ Z := by rw [hz]; exact Nat.le_self_pow (by decide) _
  have zp : 1 ≤ Z := hu.trans uz
  have zt : Z ≤ T := (Nat.le_self_pow (by decide) Z).trans ht
  have up : 0 < (U:ℝ) := by exact_mod_cast (show 0 < U from hu)
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  by_cases h : q ≤ Z
  · have hc : (fr q).card ≤ q := by
      exact (card_le_card (show fr q ⊆ Icc 1 q from filter_subset _ _)).trans (by simp [Nat.card_Icc])
    have hm : q^2 * U ≤ T^2 := calc
      _ ≤ Z^2 * Z := by gcongr
      _ = Z^3 := by ring
      _ ≤ Z^4 := Nat.pow_le_pow_right zp (by decide)
      _ ≤ T^2 := ht.trans (Nat.le_self_pow (by decide) T)
    calc
      _ ≤ ∑ _s ∈ fr q, (6:ℝ)^2 := sum_le_sum fun s _ =>
        pow_le_pow_left₀ (norm_nonneg _) (close a r T B Z q s hb hq hqb h) _
      _ ≤ (q:ℝ) * 6^2 := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ (by positivity)]
        have hm' : (q:ℝ)^2 * U ≤ (T:ℝ)^2 := by exact_mod_cast hm
        linarith [sq_nonneg (T:ℝ)]
  · have hqz := lt_of_not_ge h
    have hh : U^10 < q := hz ▸ hqz
    refine (sum_le_sum (s := fr q) fun s _ => crude (poly a r) T B Z q s hq hqb).trans ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (energyDiv a r U T q hu (uz.trans zt) hh)
      (mul_le_mul_of_nonneg_left (energyDiv a r U q q hu (uz.trans hqz.le) hh)
        (sq_nonneg _))) (by positivity)).trans ?_
    field_simp
    nlinarith [sq_nonneg (T:ℝ)]


theorem residual_sq (a r X H U Z T B : ℕ) (hu : 1 ≤ U) (hz : Z = U^10)
    (ht : Z^4 ≤ T) (hb : T ≤ B) (hx : B^2 ≤ X) (hh : 1 + Real.log X ≤ (H:ℝ)) :
    ∑ q ∈ Icc 1 B, ∑ s ∈ fr q, ‖residual (poly a r) T B Z q s‖^2 ≤
        10000000000000 * (T:ℝ)^2 * H / U := by
  have zp : 1 ≤ Z := by rw [hz]; exact Nat.one_le_pow _ _ hu
  have bp : 1 ≤ B := (Nat.one_le_pow 4 Z zp).trans (ht.trans hb)
  have bx : B ≤ X := (Nat.le_self_pow (by decide) B).trans hx
  have harm : (∑ q ∈ Icc 1 B, (q:ℝ)⁻¹) ≤ (H:ℝ) := by
    have he := harmonic_le_one_add_log B
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at he
    simp only [Rat.cast_inv, Rat.cast_natCast] at he
    exact he.trans ((add_le_add_right
      (Real.log_le_log (by exact_mod_cast (show 0 < B from bp))
        (by exact_mod_cast bx : (B:ℝ) ≤ X)) 1).trans hh)
  calc
    _ ≤ ∑ q ∈ Icc 1 B, 10000000000000 * (T:ℝ)^2 / U * (q:ℝ)⁻¹ := by
      refine sum_le_sum fun q hq => ?_
      refine (eachQ a r U Z T B q hu hz ht hb (mem_Icc.mp hq).1 (mem_Icc.mp hq).2).trans_eq ?_
      ring
    _ ≤ 10000000000000 * (T:ℝ)^2 / U * H := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left harm (by positivity)
    _ = _ := by ring

end Heads
