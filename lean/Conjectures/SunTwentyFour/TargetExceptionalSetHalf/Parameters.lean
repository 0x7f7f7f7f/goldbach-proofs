import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Budget

open Finset S24
open scoped Classical
namespace HalfSun
open Filter

private lemma div_cover {n b : ℕ} (hb : 0 < b) (hn : b ≤ n) :
    n ≤ 2*(n/b)*b := by
  have hp : 1 ≤ n/b := (Nat.le_div_iff_mul_le hb).mpr (by simpa)
  have ht := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (n/b))
  exact ht.le.trans (Nat.mul_le_mul_right b (by omega))

private lemma complete_scale {t P R : ℕ} {W : ℝ} (hr : 1 ≤ R)
    (hu : R^5 ≤ P) (ht : P^4 ≤ R^t) (hw : W^(100*t) ≤ (R:ℝ)) :
    ∃ Y D : ℕ, Scale t P R Y D W ∧ R ≤ Y := by
  let Y := P / R^2
  let D := Y^2 / R^5
  have hp : 0 < R := hr
  have hru : R ≤ P := (Nat.le_self_pow (by decide : 5 ≠ 0) R).trans hu
  have hy : R^3 ≤ Y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < R^2)).mpr
    rw [← pow_add]
    exact hu
  have hry : R ≤ Y := (Nat.le_self_pow (by decide : 3 ≠ 0) R).trans hy
  have hyu : Y ≤ P := Nat.div_le_self ..
  have hY : R^5 ≤ Y^2 := by
    calc
      _ ≤ R^(3*2) := Nat.pow_le_pow_right hp (by decide)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hy _
  have hdu : D ≤ P^2 := (Nat.div_le_self ..).trans (Nat.pow_le_pow_left hyu _)
  refine ⟨Y,D,⟨hr,hru,hr.trans hry,hyu,?_,?_,?_,Nat.div_mul_le_self ..,
    div_cover (by positivity) hY,Nat.mul_div_le ..,?_,hw⟩,hry⟩
  · exact (Nat.le_div_iff_mul_le (by positivity : 0 < R^5)).mpr (by simpa)
  · exact hdu.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024))
  · calc
      _ ≤ (P^2)^2 := Nat.pow_le_pow_left hdu _
      _ ≤ _ := by rw [← pow_mul]; exact ht
  · have h2 := (Nat.pow_le_pow_right hp (by decide : 2 ≤ 5)).trans hu
    exact (div_cover (by positivity) h2).trans_eq (by unfold Y; ring)

private lemma floor_scale {P : ℕ} (hP : 1 ≤ P) {γ : ℝ} (hg : γ ≤ 1/40)
    (hl : 2 ≤ (P:ℝ)^(γ/2)) (t : ℕ) (ht : 10/γ < (t:ℝ)) (hγ : 0 < γ) :
    let R := ⌊(P:ℝ)^γ⌋₊
    (P:ℝ)^(γ/2) ≤ (R:ℝ) ∧ R^5 ≤ P ∧ P^4 ≤ R^t := by
  let R := ⌊(P:ℝ)^γ⌋₊
  have hp : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hu : (R:ℝ) ≤ (P:ℝ)^γ := Nat.floor_le (by positivity)
  have hf : (P:ℝ)^(γ/2) ≤ (R:ℝ) := by
    have hs : ((P:ℝ)^(γ/2))^2 = (P:ℝ)^γ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num
    have h := Nat.lt_floor_add_one ((P:ℝ)^γ)
    change (P:ℝ)^γ < (R:ℝ)+1 at h
    nlinarith only [hl,h,hs]
  refine ⟨hf,?_,?_⟩
  · have he : (R:ℝ)^5 ≤ P := by
      refine (pow_le_pow_left₀ (by positivity) hu 5).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity)]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
        (show γ*((5:ℕ):ℝ) ≤ 1 by push_cast; linarith)
    exact_mod_cast he
  · have he : (P:ℝ)^4 ≤ (R:ℝ)^t := by
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hf t)
      rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hp
      push_cast
      linarith only [(div_lt_iff₀ hγ).mp ht]
    exact_mod_cast he

theorem parameters (δ : ℝ) (hδ : 0 < δ) :
    ∃ (t : ℕ) (η : ℝ), 1 ≤ t ∧ 0 < η ∧
      ∀ A : ℕ, ∀ᶠ P : ℕ in atTop, ∃ R Y D : ℕ,
        Scale t P R Y D ((P:ℝ)^η) ∧ A ≤ R ∧ A ≤ Y ∧
        (R:ℝ)^20 ≤ (P:ℝ)^δ := by
  let γ := min (δ/40) (1/40)
  have hγ : 0 < γ := lt_min (by positivity) (by norm_num)
  obtain ⟨t,ht⟩ := exists_nat_gt (10/γ)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  have ht0 : 0 < t := by exact_mod_cast ht'
  let η := γ / (200*(t:ℝ))
  refine ⟨t,η,ht0,by unfold η; positivity,fun A => ?_⟩
  have hb : Tendsto (fun n : ℕ => (n:ℝ)^(γ/2)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < γ/2 by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,hb.eventually (eventually_ge_atTop 2),
      hb.eventually (eventually_ge_atTop (A:ℝ))] with P hp h2 ha
  let R := ⌊(P:ℝ)^γ⌋₊
  obtain ⟨hl,hu,hpow⟩ := floor_scale hp (min_le_right (δ/40) (1/40)) h2 t ht hγ
  have hR : 1 ≤ R := by
    have hr : (1:ℝ) ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) (h2.trans hl)
    exact_mod_cast hr
  have haR : A ≤ R := by exact_mod_cast ha.trans hl
  have hw : ((P:ℝ)^η)^(100*t) ≤ (R:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    have he : η*((100*t:ℕ):ℝ) = γ/2 := by
      unfold η
      push_cast
      field_simp
      ring
    rw [he]
    exact hl
  obtain ⟨Y,D,hs,hry⟩ := complete_scale hR hu hpow hw
  refine ⟨R,Y,D,hs,haR,haR.trans hry,?_⟩
  have hr : (R:ℝ) ≤ (P:ℝ)^γ := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hr 20).trans ?_
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp)
  push_cast
  linarith only [show γ ≤ δ/40 from min_le_left .., hδ]

end HalfSun
