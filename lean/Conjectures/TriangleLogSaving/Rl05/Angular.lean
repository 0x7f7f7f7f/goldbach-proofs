import Conjectures.TriangleLogSaving.Rl05.AngularAverage
import Conjectures.TriangleLogSaving.Rl05.AngularRows

noncomputable section
namespace Twist.RL
open Osc Real MeasureTheory
open PrimeRows (X coord)

variable {D : Device} {b : Base} {K n : ℕ} {P : Arc D} {g h : Many.Grid K}
  {S U : Many.Spec K}

lemma Arc.contrast_bound (hd : Sized D b K) (hp : P.Calibrated b) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) (s v : ℝ) :
    P.loss b (mThree D b h s v) - (P.loss b (mTwo D b g) + 2*b.w (-600009)) ≤
      ∫ t in P.a..P.a+2*π, contrast D b g h s v t := by
  have ht := regular_two hd hc hl hr
  have hu := regular_three hd hc hl hr s v
  unfold contrast
  rw [intervalIntegral.integral_sub ((actual_ct ht D K).intervalIntegrable ..)
    ((actual_ct hu D K).intervalIntegrable ..)]
  linarith only [(abs_le.mp (estimate hd hp ht)).1,(abs_le.mp (estimate hd hp hu)).2]

lemma Arc.contrast_gain (hd : Sized D b K) (hp : P.Calibrated b) (hc : Coupled g h n)
    (hl : Many.Ready g b) (hr : Many.Ready h b) (s : ℝ) :
    b.w (-600015) ≤ (2*π)⁻¹ * ∫ v, (∫ t in P.a..P.a+2*π, contrast D b g h s v t) ∂unitLaw := by
  have ht := P.loss_ct b h s
  have hu : Continuous fun v => ∫ t in P.a..P.a+2*π, contrast D b g h s v t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (contrast_ct hd hc hl hr s) _ _
  have he := integral_mono ((unit_int ht).sub (integrable_const _)) (unit_int hu)
    (fun v => contrast_bound hd hp hc hl hr s v)
  simp only [Pi.sub_apply] at he
  rw [integral_sub (unit_int ht) (integrable_const _),integral_const,probReal_univ,one_smul] at he
  have hs := strict hp hc hr s
  have hπ : 2*π ≤ b.w 1 := (show 2*π ≤ 8 by linarith [pi_lt_four]).trans (hd.num (by norm_num))
  have hz := b.mul_le hπ (le_refl (b.w (-600015))) (b.nn _) (k := -600009) (by decide)
  have hh := b.mul_le (hd.num (show (3:ℝ) ≤ 10^80 by norm_num)) (le_refl (b.w (-600009)))
    (b.nn _) (k := -600007) (by decide)
  rw [le_inv_mul_iff₀ (by positivity : 0 < 2*π)]
  linarith only [hz,hh,hs,he]

lemma angular_ct (hd : Sized D b K) (hc : Coupled S.g U.g n)
    (hl : Many.Ready S.g b) (hr : Many.Ready U.g b) (he : S.c = U.c)
    (hs : S.d = drive D b) (hu : U.d = drive D b) (j : ℝ) :
    Continuous fun x => shape (energy (S.rehold x) b j) 1 -
      shape (energy (U.rehold x) b j) 1 := by
  simp_rw [contrast_eq hd hc hl hr he hs hu j]
  exact coord_pair_ct D K _ (contrast_ct hd hc hl hr _)

lemma angular (D : Device) :
    ∃ B : ℝ, ∀ {K n : ℕ} {b : Base} {S U : Many.Spec K},
      B ≤ b.x → Sized D b K → Coupled S.g U.g n →
      Many.Ready S.g b → Many.Ready U.g b → S.c=U.c →
      S.d=drive D b → U.d=drive D b → ∀ j : ℝ,
      b.w (-600015) ≤ ∫ x, shape (energy (S.rehold x) b j) 1 -
        shape (energy (U.rehold x) b j) 1 ∂law K := by
  obtain ⟨P⟩ := hasArc D
  obtain ⟨B,hB⟩ := P.prepare
  refine ⟨B,?_⟩
  intro K n b S U hb hd hc hl hr he hs hu j
  have hk : 3 ≤ K := (by decide : 3 ≤ 4).trans hd.big
  simp_rw [contrast_eq hd hc hl hr he hs hu j]
  rw [angular_pair_average D (S.arg j) P.a hk (contrast_ct hd hc hl hr _)
    (contrast_per hd hc hl hr _)]
  exact Arc.contrast_gain hd (hB b hb) hc hl hr _

end Twist.RL
end
