import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Budget
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Low
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.High
import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Raw

-- Uses allezgavin's logarithmic and scale estimates from Sun24ExceptionalSet11Part16
-- and roadtoagi's radical sum from Sun24TargetFourierDropAndRadical.
open Finset S24
open scoped Classical
namespace HalfSun
open Filter

private theorem two_costs {η : ℝ} (hη : 0 < η) {C : ℝ} (_hC : 0 < C) :
    ∀ᶠ P : ℕ in atTop, ∀ x y : ℕ, x ≤ P^6 → y ≤ P^6 →
      C * (x:ℝ)^(η/20) * (y:ℝ)^(η/20) ≤ (P:ℝ)^η := by
  have ht := (tendsto_rpow_atTop (show 0 < η - 12*(η/20) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop C)] with P hP hc
  intro x y hx hy
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have he : 0 < η/20 := by positivity
  change C ≤ (P:ℝ)^(η - 12*(η/20)) at hc
  calc
    _ ≤ (P:ℝ)^(η - 12*(η/20)) * ((P:ℝ)^6)^(η/20) * ((P:ℝ)^6)^(η/20) :=
      mul_le_mul (mul_le_mul hc
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) he.le)
        (by positivity) (by positivity))
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hy) he.le)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast_mul hp.le,←Real.rpow_add hp,←Real.rpow_add hp]
      congr 1
      push_cast
      ring

private theorem one_cost {η : ℝ} (hη : 0 < η) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ P : ℕ in atTop, ∀ x : ℕ, x ≤ P^6 → C * (x:ℝ)^(η/20) ≤ (P:ℝ)^η := by
  filter_upwards [eventually_ge_atTop 1,two_costs hη hC] with P hP hc
  exact fun x hx => by simpa using hc x 1 hx (one_le_pow₀ hP)

end HalfSun

open Finset S24
open scoped Classical
namespace HalfSun
open Filter
theorem costs (t : ℕ) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ P : ℕ in atTop, Budget t P ((P:ℝ)^η) := by
  have hε : 0 < η/20 := by positivity
  obtain ⟨R,hR,hr⟩ := Conjectures.Oeis.Sun24TargetFourierDropAndRadical.2.2 (η/20) hε
  obtain ⟨A,hA,ha⟩ := reps_sq t (η/20) hε
  obtain ⟨B,hB,hb⟩ := low (η/20) hε
  obtain ⟨C,hC,hc⟩ := high (η/20) hε
  obtain ⟨F,hF,hf⟩ := raw_bound (η/20) hε
  obtain ⟨G,hG,hg⟩ := signal_energy (η/20) hε
  have ht := (tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1024,ht.eventually (eventually_ge_atTop 100),
    one_cost hη (lamp_pos hε),one_cost hη hR,one_cost hη hA,one_cost hη hB,
    one_cost hη hC,two_costs hη hF,one_cost hη hG] with P hP hbig hl hR' hA' hB' hC' hF' hG'
  have hp : 1 ≤ P := by omega
  have hpt : P ≤ P^6 := Nat.le_self_pow (by decide) _
  have htop : top P ≤ P^6 := by
    calc
      1024 * P^4 ≤ P^2 * P^4 := Nat.mul_le_mul_right _ (hP.trans (Nat.le_self_pow (by decide) P))
      _ = _ := by rw [←pow_add]
  have hQ : Qmax P ≤ P^6 :=
    (Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_right hp (by decide : 2 ≤ 4))).trans htop
  refine ⟨hbig,(log_price hp hε).trans (hl P hpt),?_,?_,?_,?_,?_,?_⟩
  · intro D hd hd'
    have h := hr D hd
    change (∑ q ∈ Icc 1 D, 1 / (xvRad q:ℝ)) ≤ R * (D:ℝ)^(η/20) at h
    exact h.trans (hR' D (hd'.trans hQ))
  · intro r hr₁ hr₂ S hs
    exact (ha r hr₁ S hs).trans
      (mul_le_mul_of_nonneg_right (hA' r (hr₂.trans hpt)) (by positivity))
  · intro q L Y a b inst hq hy hL hd hcop hs K hk w hw
    refine (hb q L Y a b hy hL hd hcop hs K hk w hw).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hB' q (hq.trans hQ)) (by positivity))
      (sq_nonneg _)) (sq_nonneg _)
  · intro q Y inst hq hy hcop hs Z hz e
    refine (hc q Y hy hcop hs Z hz e).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hC' q (hq.trans hQ)) (by positivity)) (mass_nn e)
  · intro Q L Y Z hq hq' hd hy hy' hz
    exact (hf Q L Y Z hq hd hy hz).trans
      (mul_le_mul_of_nonneg_right (hF' Q Y (hq'.trans hQ) (hy'.trans hpt)) (by positivity))
  · intro D E a he hu
    exact (hg (top P) D E a (top_pos hp) he hu).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hG' _ htop) (sq_nonneg _)))

end HalfSun
