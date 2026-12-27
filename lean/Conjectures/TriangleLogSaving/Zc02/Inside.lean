import Conjectures.TriangleLogSaving.Zc02.Energy

/- Adapts lingfengalg's Pc04.MontgomeryUpper, verified commit 5b1d2341db.
   The new estimates retain both leading constants in the pair sum. -/
open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Topology ArithmeticFunction.vonMangoldt

noncomputable section
namespace ZDen

private lemma integral_inv_one_add_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + s) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => -1 / (1 + t)) ((1 : ℝ) / (1 + x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + x ≠ 0 := by linarith [hx.1]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + t) 1 x := by
      simpa using (hasDerivAt_id' x).const_add (1 : ℝ)
    have h := (hasDerivAt_const x (-1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + t) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + t) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.1])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show -1 / (1 + T) - -1 / (1 + (0 : ℝ)) = 1 - 1 / (1 + T) by ring]

private lemma integral_inv_one_add_sub_sq_Icc {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in Icc (0 : ℝ) T, (1 : ℝ) / (1 + (T - s)) ^ 2) ≤ 1 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => 1 / (1 + (T - t))) ((1 : ℝ) / (1 + (T - x)) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le hT] at hx
    have hne : (1 : ℝ) + (T - x) ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt (fun t : ℝ => (1 : ℝ) + (T - t)) (-1) x := by
      have h1 : HasDerivAt (fun t : ℝ => T - t) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub T
      simpa using h1.const_add (1 : ℝ)
    have h := (hasDerivAt_const x (1 : ℝ)).div hd hne
    convert h using 1
    field_simp [hne]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) volume 0 T := by
    have hc : ContinuousOn (fun t : ℝ => (1 : ℝ) / (1 + (T - t)) ^ 2) (Set.uIcc (0 : ℝ) T) :=
      continuousOn_const.div
        ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2) fun t ht => by
        rw [Set.uIcc_of_le hT] at ht
        change (1 + (T - t)) ^ 2 ≠ 0
        exact pow_ne_zero 2 (by linarith [ht.2])
    exact hc.intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : (0 : ℝ) < 1 + T := by linarith
  have hnn : 0 ≤ (1 : ℝ) / (1 + T) := by positivity
  linarith [show 1 / (1 + (T - T)) - 1 / (1 + (T - (0 : ℝ))) = 1 - 1 / (1 + T) by ring]


def primeWeight (L : ℝ) := 101/100 + 200 * Real.exp (-2*L)
def zeroWeight (L : ℝ) := 101/100 * Real.exp (-4*L) + 1/100 * Real.exp (-2*L)

private theorem squareBudget {x p t u d v : ℝ} (L : ℝ) (hx : 0 ≤ x)
    (h : x ≤ p + Real.exp (-2*L)*t + (u+d+v)) :
    x^2 ≤ primeWeight L*p^2 + zeroWeight L*t^2 + 1000*(u^2 + d^2 + v^2) := by
  have h₁ := pow_le_pow_left₀ hx h 2
  let a := Real.exp (-2*L)
  have h₂ : 0 ≤ a * (200*p-101/100*t)^2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have h₃ := sq_nonneg (p+a*t-100*(u+d+v))
  have h₄ : (u+d+v)^2 ≤ 3*(u^2+d^2+v^2) := by
    nlinarith only [sq_nonneg (u-d),sq_nonneg (u-v),sq_nonneg (d-v)]
  have ha : Real.exp (-4*L) = a^2 := by
    unfold a
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold primeWeight zeroWeight
  rw [ha]
  change x^2 ≤ (101 / 100 + 200*a)*p^2 + (101 / 100*a^2 + 1 / 100*a)*t^2 + _
  change x^2 ≤ (p+a*t+(u+d+v))^2 at h₁
  linarith only [h₁,h₂,h₃,h₄, sq_nonneg u,sq_nonneg d,sq_nonneg v,mul_nonneg (show 0 ≤ a from (Real.exp_pos _).le) (sq_nonneg t)]

theorem inside (Z : ZetaZeroEnumeration) {Cout D L T : ℝ}
    (hT : 2 ≤ T) (hP : IntegrableOn (fun s : ℝ => ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) (Icc 0 T))
    (hpt : ∀ s ∈ Icc (0 : ℝ) T,
      ‖S_in Z L T s‖ ≤ ‖∑' n, dirTerm L s n‖ + Real.exp (-2 * L) * Real.log T +
       (24 * Real.exp (L / 2) / (1 + s ^ 2) + D +
          Cout * (Real.log (T + 3) / (1 + s) +
            Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T))) :
    (∫ s in Icc (0 : ℝ) T, ‖S_in Z L T s‖ ^ 2) ≤
      primeWeight L * (∫ s in Icc (0 : ℝ) T, ‖∑' n : ℕ, dirTerm L s n‖ ^ 2) +
      T * (zeroWeight L * (Real.log T)^2) +
      1000 * (24 ^ 2 * Real.pi * Real.exp L + T*D^2 +
        9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2) := by
  have hTpos : 0 < T := by linarith
  have hlogT_ge : 1 ≤ Real.log (T + 3) := by
    have h3 : (3 : ℝ) ≤ T + 3 := by linarith
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0:ℝ)<3) h3]
  have hS_int_Icc : IntegrableOn (fun s : ℝ => ‖S_in Z L T s‖ ^ 2) (Icc 0 T) :=
    (energy Z L T).1.integrableOn
  let fPole : ℝ → ℝ := fun s => (24 * Real.exp (L / 2) / (1 + s ^ 2)) ^ 2
  let fOut : ℝ → ℝ := fun s =>
    (Cout * (Real.log (T + 3) / (1 + s) +
      Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T)) ^ 2
  have hint_Pole : IntegrableOn fPole (Icc 0 T) := by
    have hc : Continuous fPole := by
      unfold fPole
      refine (continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun s => by change (1 : ℝ) + s ^ 2 ≠ 0; positivity)).pow 2
    exact hc.integrableOn_Icc
  have hint_Out : IntegrableOn fOut (Icc 0 T) := by
    have hc : ContinuousOn fOut (Icc 0 T) := by
      unfold fOut
      refine (continuousOn_const.mul ((continuousOn_const.div
        (continuousOn_const.add continuousOn_id) (fun s hs => by change 1 + s ≠ 0; linarith [hs.1])).add
        (continuousOn_const.div
          (continuousOn_const.add (continuousOn_const.sub continuousOn_id))
          (fun s hs => by change 1 + (T - s) ≠ 0; linarith [hs.2])) |>.add continuousOn_const)).pow 2
    exact hc.integrableOn_compact isCompact_Icc
  have hbd_Pole : (∫ s in Icc (0 : ℝ) T, fPole s) ≤ 24 ^ 2 * Real.pi * Real.exp L := by
    have hdom : Integrable (fun s : ℝ => (24 ^ 2 * Real.exp L) * ((1 : ℝ) / (1 + s ^ 2) ^ 2)) := by
      have h1 : Integrable (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2) ^ 2) := by
        have hc : Continuous (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2) ^ 2) :=
          continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
            (fun s => by change ((1 : ℝ) + s ^ 2) ^ 2 ≠ 0; positivity)
        have hi0 : Integrable (fun s : ℝ => (1 : ℝ) / (1 + s ^ 2)) := by
          simpa [one_div] using integrable_inv_one_add_sq
        refine hi0.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun s => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [sq_nonneg s]
      exact h1.const_mul _
    have hfeq : ∀ s : ℝ, fPole s = (24 ^ 2 * Real.exp L) * ((1 : ℝ) / (1 + s ^ 2) ^ 2) := by
      intro s
      unfold fPole
      have hexp : (Real.exp (L / 2)) ^ 2 = Real.exp L := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [div_pow, mul_pow, hexp]
      ring
    calc
      (∫ s in Icc (0 : ℝ) T, fPole s)
        ≤ ∫ s : ℝ, fPole s :=
          setIntegral_le_integral (by simpa only [← hfeq] using hdom)
            (Filter.Eventually.of_forall fun s => sq_nonneg _)
      _ = (24 ^ 2 * Real.exp L) * ∫ s : ℝ, (1 : ℝ) / (1 + s ^ 2) ^ 2 := by
          simp_rw [hfeq]; rw [integral_const_mul]
      _ = (24 ^ 2 * Real.exp L) * (Real.pi / 2) := by rw [integral_inv_one_add_sq_sq]
      _ ≤ 24 ^ 2 * Real.pi * Real.exp L := by nlinarith [Real.pi_pos, Real.exp_pos L]
  have hbd_Out : (∫ s in Icc (0 : ℝ) T, fOut s) ≤ 9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2 := by
    let g1 : ℝ → ℝ := fun s => (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + s) ^ 2)
    let g2 : ℝ → ℝ := fun s => (Real.log (T + 3)) ^ 2 * ((1 : ℝ) / (1 + (T - s)) ^ 2)
    let g3 : ℝ → ℝ := fun _ => (1 : ℝ) / T
    have hg1 : IntegrableOn g1 (Icc 0 T) := by
      have hc : ContinuousOn g1 (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.div
          ((continuousOn_const.add continuousOn_id).pow 2)
          (fun s hs => by change (1 + s) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.1])))
      exact hc.integrableOn_compact isCompact_Icc
    have hg2 : IntegrableOn g2 (Icc 0 T) := by
      have hc : ContinuousOn g2 (Icc 0 T) :=
        continuousOn_const.mul (continuousOn_const.div
          ((continuousOn_const.add (continuousOn_const.sub continuousOn_id)).pow 2)
          (fun s hs => by change (1 + (T - s)) ^ 2 ≠ 0; exact pow_ne_zero 2 (by linarith [hs.2])))
      exact hc.integrableOn_compact isCompact_Icc
    have hg3 : IntegrableOn g3 (Icc 0 T) :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hg12 : IntegrableOn (fun s => g1 s + g2 s) (Icc 0 T) := hg1.add hg2
    have hle_out : ∀ s ∈ Icc (0 : ℝ) T, fOut s ≤ (3 * Cout ^ 2) * (g1 s + g2 s + g3 s) := by
      intro s _
      dsimp only [fOut, g1, g2, g3]
      set a := Real.log (T + 3) / (1 + s)
      set b := Real.log (T + 3) / (1 + (T - s))
      set c := 1 / Real.sqrt T
      have h3 : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have hc2 : c ^ 2 = 1 / T := by
        dsimp only [c]; rw [div_pow, one_pow, Real.sq_sqrt hTpos.le]
      have ha2 : a ^ 2 = (Real.log (T + 3)) ^ 2 * (1 / (1 + s) ^ 2) := by
        dsimp only [a]; rw [div_pow]; ring
      have hb2 : b ^ 2 = (Real.log (T + 3)) ^ 2 * (1 / (1 + (T - s)) ^ 2) := by
        dsimp only [b]; rw [div_pow]; ring
      rw [mul_pow, ← ha2, ← hb2, ← hc2]
      nlinarith [sq_nonneg Cout]
    have hi1 : (∫ s in Icc (0 : ℝ) T, g1 s) ≤ (Real.log (T + 3)) ^ 2 := by
      dsimp only [g1]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_inv_one_add_sq_Icc hTpos.le) (sq_nonneg _)).trans_eq
        (mul_one _)
    have hi2 : (∫ s in Icc (0 : ℝ) T, g2 s) ≤ (Real.log (T + 3)) ^ 2 := by
      dsimp only [g2]; rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (integral_inv_one_add_sub_sq_Icc hTpos.le) (sq_nonneg _)).trans_eq
        (mul_one _)
    have hi3 : (∫ s in Icc (0 : ℝ) T, g3 s) = 1 := by
      dsimp only [g3]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ T - 0)]
      field_simp [hTpos.ne']
      ring
    calc
      (∫ s in Icc (0 : ℝ) T, fOut s)
        ≤ ∫ s in Icc (0 : ℝ) T, (3 * Cout ^ 2) * (g1 s + g2 s + g3 s) :=
          setIntegral_mono_on hint_Out ((hg12.add hg3).const_mul _) measurableSet_Icc hle_out
      _ = (3 * Cout ^ 2) * ((∫ s in Icc (0 : ℝ) T, g1 s) + (∫ s in Icc (0 : ℝ) T, g2 s) +
            (∫ s in Icc (0 : ℝ) T, g3 s)) := by
          rw [integral_const_mul,
              integral_add (f := fun s => g1 s + g2 s) (g := g3) hg12 hg3,
              integral_add (f := g1) (g := g2) hg1 hg2]
      _ ≤ (3 * Cout ^ 2) * ((Real.log (T + 3)) ^ 2 + (Real.log (T + 3)) ^ 2 + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
      _ ≤ 9 * Cout ^ 2 * (Real.log (T + 3)) ^ 2 := by
          have h1le : (1 : ℝ) ≤ (Real.log (T + 3)) ^ 2 := by nlinarith
          nlinarith [sq_nonneg Cout]

  let f (s : ℝ) := ‖∑' n : ℕ, dirTerm L s n‖ ^ 2
  let a := zeroWeight L*(Real.log T)^2
  have hd : IntegrableOn (fun _ => D^2) (Icc (0:ℝ) T) := integrableOn_const (by simp [Real.volume_Icc])
  have ha : IntegrableOn (fun _ => a) (Icc (0:ℝ) T) := integrableOn_const (by simp [Real.volume_Icc])
  have hf : IntegrableOn (fun s => primeWeight L*f s) (Icc 0 T) := hP.const_mul _
  have hpd : IntegrableOn (fun s => fPole s + D^2) (Icc 0 T) := hint_Pole.add hd
  have hd' : IntegrableOn (fun s => fPole s + D^2 + fOut s) (Icc 0 T) := (hint_Pole.add hd).add hint_Out
  have hi : IntegrableOn (fun s => primeWeight L*f s + a + 1000*(fPole s + D^2 + fOut s)) (Icc 0 T) :=
    (hf.add ha).add (hd'.const_mul _)
  have hc (x : ℝ) : (∫ _ in Icc (0:ℝ) T, x) = T*x := by
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith), sub_zero]
  refine (setIntegral_mono_on hS_int_Icc hi measurableSet_Icc
    (fun s hs => squareBudget L (norm_nonneg _) (hpt s hs))).trans ?_
  rw [integral_add (f:=fun s => primeWeight L*f s + a)
        (g:=fun s => 1000*(fPole s + D^2 + fOut s)) (hf.add ha) (hd'.const_mul _),
      integral_add (f:=fun s => primeWeight L*f s) (g:=fun _ => a) hf ha,
      integral_const_mul, integral_const_mul (1000:ℝ), hc,
      integral_add (f:=fun s => fPole s + D^2) (g:=fOut) hpd hint_Out,
      integral_add (f:=fPole) (g:=fun _ => D^2) hint_Pole hd, hc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hbd_Pole le_rfl) hbd_Out) (by norm_num))

end ZDen
