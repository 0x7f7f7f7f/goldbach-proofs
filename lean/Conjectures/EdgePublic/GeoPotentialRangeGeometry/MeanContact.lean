import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Contacts
import Conjectures.EdgePublic.GeoPotentialRangeGeometry.ClipBounds

/-!
From contact within unit distance to the complete weighted packet estimate.
The flat tail of each packet loses no factor in the number of frequencies.
The same weighted mass bound pays for both nearby and distant sites.
-/

noncomputable section

open Finset Filter Topology MeasureTheory

namespace PotentialRange

def LocalContact (d : ℕ) (s l u : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ P : ℕ → Scene d s l u, Crash P → ∀ R : ℝ, 1 ≤ R →
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ, ∀ᶠ n in atTop, ∀ i : Fin (P n).N,
      chord (P n).o ((P n).x i) < 2 → ‖(P n).z i‖ ≤ R+1 →
      (∫ z in frBall d R, if ‖z-(P n).z i‖ ≤ 1 then
        (P n).clip M z * Contact.packet J (z-(P n).z i) else 0) ≤ C

namespace ContactGlobal

open Contact

variable {d : ℕ} {s l u M R C : ℝ}

private theorem clip_le (hM : 0 < M) (P : Scene d s l u) (z : Flat d) :
    P.clip M z ≤ M := max_le hM.le (min_le_left _ _)

private theorem env_integrable (hM : 0 < M) (P : Scene d s l u) (j : ℕ) (a : Flat d) :
    IntegrableOn (fun z => P.clip M z * frEnv j (z-a)) (frBall d R) := by
  have hf : Measurable (P.clip M) := measurable_const.max (measurable_const.min P.measurableW)
  have hg : Measurable (fun z => frEnv j (z-a)) := by
    unfold frEnv
    fun_prop
  have hc : IntegrableOn (fun _ : Flat d => M * ((2:ℝ)^j)^d) (frBall d R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine Integrable.mono' hc (hf.mul hg).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hfn : 0 ≤ P.clip M z := le_max_left _ _
  have hgn : 0 ≤ frEnv j (z-a) := by unfold frEnv; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hfn hgn)]
  refine mul_le_mul (clip_le hM P z) ?_ hgn hM.le
  exact div_le_self (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

private theorem packet_integrable (hM : 0 < M) (P : Scene d s l u) (J : ℕ) (a : Flat d) :
    IntegrableOn (fun z => P.clip M z * packet J (z-a)) (frBall d R) := by
  simp only [packet, Finset.mul_sum]
  exact integrable_finsetSum (range J) (f := fun j z => P.clip M z * frEnv j (z-a))
    fun j _ => env_integrable hM P j a

private theorem split_avg (hM : 0 < M) (R : ℝ) (P : Scene d s l u) (j : ℕ) :
    (∫ z in frBall d R, P.clip M z * P.avg (frEnv j) z) =
      ∑ i, P.m i * ∫ z in frBall d R, P.clip M z * frEnv j (z-P.z i) := by
  have he : (fun z => P.clip M z * P.avg (frEnv j) z) =
      (fun z => ∑ i, P.m i * (P.clip M z * frEnv j (z-P.z i))) := by
    funext z
    rw [Scene.avg, Finset.mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, integral_finsetSum univ
    (f := fun i z => P.m i * (P.clip M z * frEnv j (z-P.z i)))
    (fun i _ => (env_integrable hM P j (P.z i)).const_mul (P.m i))]
  simp only [integral_const_mul]

private theorem repack (hM : 0 < M) (R : ℝ) (P : Scene d s l u) (J : ℕ) :
    (∑ j ∈ range J, ∫ z in frBall d R, P.clip M z * P.avg (frEnv j) z) =
      ∑ i, P.m i * ∫ z in frBall d R, P.clip M z * packet J (z-P.z i) := by
  simp only [split_avg hM]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← integral_finsetSum (range J)
    (f := fun j z => P.clip M z * frEnv j (z-P.z i))
    (fun j _ => env_integrable hM P j (P.z i))]
  simp only [packet, Finset.mul_sum]

private theorem weight_zero (a : Flat d) :
    frWeight 0 a = ((1+‖a‖)^(2*d))⁻¹ := by
  rw [frWeight, add_zero, show -2*(d:ℝ) = -((↑(2*d : ℕ)):ℝ) by push_cast; ring,
    Real.rpow_neg (by positivity), Real.rpow_natCast]

private theorem triangle {z : Flat d} (hz : z ∈ frBall d R) (a : Flat d) :
    ‖a‖ ≤ R + ‖z-a‖ := by
  have h := norm_sub_le z (z-a)
  rw [sub_sub_cancel] at h
  rw [frBall, Metric.mem_closedBall, dist_zero_right] at hz
  exact h.trans (add_le_add_left hz _)

private theorem packet_tail (hd : 2 ≤ d) (J : ℕ) {v : Flat d} (hv : 1 < ‖v‖) :
    packet J v * (1+‖v‖)^(2*d) ≤ 2 := by
  have hn := packet_nn J v
  refine le_trans ?_ (packet_decay hd J (zero_lt_one.trans hv))
  exact mul_le_mul (le_mul_of_one_le_right hn (one_le_pow₀ hv.le))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg v)) (by omega))
    (by positivity) (by positivity)

private theorem tail_point (hd : 2 ≤ d) (hM : 0 < M) (hR : 1 ≤ R)
    (P : Scene d s l u) (J : ℕ) (a : Flat d) {z : Flat d} (hz : z ∈ frBall d R)
    (ht : 1 < ‖z-a‖) :
    P.clip M z * packet J (z-a) ≤ 2*M*(1+R)^(2*d) * frWeight 0 a := by
  have hr := zero_lt_one.trans_le hR
  have ht' : 1+‖a‖ ≤ (1+R)*(1+‖z-a‖) := by
    nlinarith only [triangle hz a, mul_nonneg hr.le (norm_nonneg (z-a))]
  have hn := packet_nn J (z-a)
  rw [weight_zero, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc
    _ ≤ M * packet J (z-a) * ((1+R)*(1+‖z-a‖))^(2*d) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (clip_le hM P z) hn)
        (pow_le_pow_left₀ (by positivity) ht' _) (by positivity) (by positivity)
    _ = M * (1+R)^(2*d) * (packet J (z-a) * (1+‖z-a‖)^(2*d)) := by
      rw [mul_pow]
      ring
    _ ≤ M * (1+R)^(2*d) * 2 :=
      mul_le_mul_of_nonneg_left (packet_tail hd J ht) (by positivity)
    _ = _ := by ring

private theorem split_integral {f : Flat d → ℝ} (hf : IntegrableOn f (frBall d R))
    (a : Flat d) {B : ℝ} (hB : 0 ≤ B) (h : ∀ z ∈ frBall d R, 1 < ‖z-a‖ → f z ≤ B) :
    (∫ z in frBall d R, f z) ≤
      (∫ z in frBall d R, if ‖z-a‖ ≤ 1 then f z else 0) + volume.real (frBall d R) * B := by
  have hs : MeasurableSet {z | ‖z-a‖ ≤ 1} := (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  have hn : IntegrableOn (fun z => if ‖z-a‖ ≤ 1 then f z else 0) (frBall d R) := by
    have hi : (fun z => if ‖z-a‖ ≤ 1 then f z else 0) = {z | ‖z-a‖ ≤ 1}.indicator f := by
      funext z
      by_cases hz : ‖z-a‖ ≤ 1 <;> simp [Set.indicator, hz]
    rw [hi]
    exact hf.indicator hs
  have hc : IntegrableOn (fun _ : Flat d => B) (frBall d R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have he := setIntegral_mono_on hf (hn.add hc) measurableSet_closedBall (by
    intro z hz
    change f z ≤ (if ‖z-a‖ ≤ 1 then f z else 0) + B
    split
    · exact le_add_of_nonneg_right hB
    · rename_i ht
      rw [zero_add]
      exact h z hz (lt_of_not_ge ht))
  simp only [Pi.add_apply] at he
  rw [integral_add hn hc, setIntegral_const, smul_eq_mul] at he
  exact he

private theorem near_bound (hR : 1 ≤ R) (hC : 0 < C) (f : Flat d → ℝ) (a : Flat d)
    (h : ‖a‖ ≤ R+1 → (∫ z in frBall d R, if ‖z-a‖ ≤ 1 then f z else 0) ≤ C) :
    (∫ z in frBall d R, if ‖z-a‖ ≤ 1 then f z else 0) ≤
      C * (2+R)^(2*d) * frWeight 0 a := by
  have hr := zero_lt_one.trans_le hR
  rw [weight_zero]
  by_cases ha : ‖a‖ ≤ R+1
  · refine (h ha).trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC.le
  · have he : (∫ z in frBall d R, if ‖z-a‖ ≤ 1 then f z else 0) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro z hz
      exact ite_eq_right fun ht => ha ((triangle hz a).trans (add_le_add_right ht _))
    rw [he]
    positivity

private def price (d : ℕ) (M R C : ℝ) :=
  C * (2+R)^(2*d) + volume.real (frBall d R) * (2*M*(1+R)^(2*d))

private theorem price_nn (d : ℕ) (hM : 0 < M) (hR : 1 ≤ R) (hC : 0 < C) :
    0 ≤ price d M R C := by
  have hr := zero_lt_one.trans_le hR
  unfold price
  positivity

private theorem site_bound (hd : 2 ≤ d) (hM : 0 < M) (hR : 1 ≤ R) (hC : 0 < C)
    (P : Scene d s l u) (J : ℕ) (a : Flat d) (h : ‖a‖ ≤ R+1 →
      (∫ z in frBall d R, if ‖z-a‖ ≤ 1 then P.clip M z * packet J (z-a) else 0) ≤ C) :
    (∫ z in frBall d R, P.clip M z * packet J (z-a)) ≤ price d M R C * frWeight 0 a := by
  have hr := zero_lt_one.trans_le hR
  have hB : 0 ≤ 2*M*(1+R)^(2*d) * frWeight 0 a := by rw [weight_zero]; positivity
  refine (split_integral (packet_integrable hM P J a) a hB
    (fun _ hz ht => tail_point hd hM hR P J a hz ht)).trans ?_
  rw [price, add_mul, mul_assoc (volume.real _)]
  exact add_le_add_left (near_bound hR hC (fun z => P.clip M z * packet J (z-a)) a h) _

private theorem weighted_site (hd : 2 ≤ d) (hsd : s < (d:ℝ))
    (hM : 0 < M) (hR : 1 ≤ R) (hC : 0 < C) (P : Scene d s l u) (J : ℕ) (i : Fin P.N)
    (h : chord P.o (P.x i) < 2 → ‖P.z i‖ ≤ R+1 →
      (∫ z in frBall d R, if ‖z-P.z i‖ ≤ 1 then P.clip M z * packet J (z-P.z i) else 0) ≤ C) :
    P.m i * (∫ z in frBall d R, P.clip M z * packet J (z-P.z i)) ≤
      price d M R C / P.K *
        (if chord P.o (P.x i) < 2 then frWeight 0 (P.z i) * (bias P.h (P.z i))^d else 0) := by
  by_cases hi : chord P.o (P.x i) < 2
  · simp only [Scene.m, ite_eq_left hi]
    have hk : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
    have hb := bias_positive P.h (P.z i)
    have hp := Real.rpow_le_rpow_of_exponent_le (bias_one_le P.h (P.z i)) hsd.le
    rw [Real.rpow_natCast] at hp
    have he : 0 ≤ price d M R C * frWeight 0 (P.z i) :=
      mul_nonneg (price_nn d hM hR hC) (by rw [weight_zero]; positivity)
    refine (mul_le_mul_of_nonneg_left (site_bound hd hM hR hC P J (P.z i) (h hi))
      (div_nonneg (Real.rpow_nonneg hb.le s) hk.le)).trans ?_
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hk.le) he).trans_eq ?_
    ring
  · simp [Scene.m, hi]

end ContactGlobal

open ContactGlobal in
theorem mean_contact_of_local {d : ℕ} {s l u : ℝ} (hd : 2 ≤ d) (hsd : s < (d:ℝ))
    (hu : 0 < u) (hlocal : LocalContact d s l u) : MeanContact d s l u := by
  intro M hM P crash R hR
  obtain ⟨C, hC, hnear⟩ := hlocal M hM P crash R hR
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨B, _, hmass⟩ := bias_mass (s := s) (l := l) hd' hu
  refine ⟨price d M R C * B, fun J => ?_⟩
  filter_upwards [hnear J] with n hn
  have hk : 0 < (P n).K := zero_lt_one.trans_le (P n).hc.2.2.1
  rw [repack hM R (P n) J]
  refine (sum_le_sum (fun i _ => weighted_site hd hsd hM hR hC (P n) J i (hn i))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (hmass (P n))
    (div_nonneg (price_nn d hM hR hC) hk.le)).trans_eq ?_
  field_simp

end PotentialRange

end
