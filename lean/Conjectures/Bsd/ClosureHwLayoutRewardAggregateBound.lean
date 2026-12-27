import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests
import Conjectures.Bsd.ClosureDotPort02.AssemblyLayout




open OAI.NumberTheory.RankCircuits.Assembly
open MeasureTheory

-- Adapted from Conjectures.Bsd.ClosureHwStripRewardBound.
private theorem stripStepBound : ∀ (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (q q' : OAI.NumberTheory.RankCircuits.Assembly.Strip) (d : OAI.NumberTheory.RankCircuits.Assembly.Recipe) (χ : Conjectures.Bsd.SeedTests.Window.Color) (p : Conjectures.Bsd.SeedTests.Window.PPIdx), |q.reward q' d R χ p| ≤ Conjectures.Bsd.SeedTests.Window.weight p * (30 * q.m * q'.m * q.b * q'.b * q.ℓ) := by
  intro S θ R q q' d χ p
  have hexp3 : ∀ t : ℝ, t ≤ 1 → Real.exp t ≤ 3 := by
    intro t ht
    exact (Real.exp_le_exp.mpr ht).trans (by linarith only [Real.exp_one_lt_d9])
  have hbpos : ∀ r : Strip, 0 < r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hCleb : ∀ r : Strip, r.C ≤ r.b := by
    intro r
    linarith only [r.bank, r.clip]
  have hf : ∀ (r : Strip) (x : ℝ), x ∈ r.band → 0 < r.f x ∧ r.f x ≤ r.m := by
    intro r x hx
    have hx1 : r.x < x := hx.1
    have he : Real.exp (r.x - x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith only [hx1])
    constructor
    · unfold Strip.f
      exact mul_pos r.weight (Real.exp_pos _)
    · unfold Strip.f
      calc r.m * Real.exp (r.x - x) ≤ r.m * 1 :=
            mul_le_mul_of_nonneg_left he r.weight.le
        _ = r.m := mul_one _
  have hbankclip : ∀ (r : Strip) (x : ℝ), x ∈ r.band →
      0 < r.bankAt x ∧ r.bankAt x ≤ 3 * r.b ∧
        0 < r.clipAt x ∧ r.clipAt x ≤ 3 * r.b := by
    intro r x hx
    have hx1 : r.x < x := hx.1
    have hx2 : x ≤ r.x + r.ℓ := hx.2
    have he : Real.exp ((x - r.x) / 2) ≤ 3 :=
      hexp3 _ (by linarith only [hx2, r.short])
    have hepos : 0 < Real.exp ((x - r.x) / 2) := Real.exp_pos _
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Strip.bankAt
      exact mul_pos (hbpos r) hepos
    · unfold Strip.bankAt
      calc r.b * Real.exp ((x - r.x) / 2) ≤ r.b * 3 :=
            mul_le_mul_of_nonneg_left he (hbpos r).le
        _ = 3 * r.b := by ring
    · unfold Strip.clipAt
      exact mul_pos r.clip hepos
    · unfold Strip.clipAt
      calc r.C * Real.exp ((x - r.x) / 2) ≤ r.b * 3 :=
            mul_le_mul (hCleb r) he hepos.le (hbpos r).le
        _ = 3 * r.b := by ring
  have hclipabs : ∀ a u : ℝ,
      |Conjectures.Bsd.SeedTests.Window.clip a u| ≤ |a| := by
    intro a u
    have h := abs_abs_sub_abs_le_abs_sub (a + u) (u - a)
    have h2 : |(a + u) - (u - a)| = 2 * |a| := by
      rw [show (a + u) - (u - a) = 2 * a by ring, abs_mul]
      norm_num
    unfold Conjectures.Bsd.SeedTests.Window.clip
    rw [abs_div, show |a - u| = |u - a| by rw [abs_sub_comm]]
    norm_num only [abs_two]
    linarith only [h, h2]
  have hhue : |q.σ * q'.σ *
      Conjectures.Bsd.SeedTests.Window.hue χ p| = 1 := by
    have hσ : |q.σ| = 1 := by
      cases q.sign with
      | inl h => rw [h]; norm_num
      | inr h => rw [h]; norm_num
    have hσ' : |q'.σ| = 1 := by
      cases q'.sign with
      | inl h => rw [h]; norm_num
      | inr h => rw [h]; norm_num
    have hh : |Conjectures.Bsd.SeedTests.Window.hue χ p| = 1 := by
      unfold Conjectures.Bsd.SeedTests.Window.hue
      split <;> simp
    rw [abs_mul, abs_mul, hσ, hσ', hh]
    norm_num
  have hpay : ∀ z : Conjectures.Bsd.SeedTests.Window.RailPoint,
      z.1 ∈ q.meet q' p →
      |q.pay q' d (q.σ * q'.σ *
          Conjectures.Bsd.SeedTests.Window.hue χ p)
        z.1 (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) z.2.1
        (Conjectures.Bsd.SeedTests.Window.rot
          (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1| ≤
        30 * q.m * q'.m * q.b * q'.b := by
    intro z hz
    have hx : z.1 ∈ q.band := hz.1
    have hy : z.1 + Conjectures.Bsd.SeedTests.Window.shift p ∈ q'.band := hz.2
    obtain ⟨hfx, hfxle⟩ := hf q z.1 hx
    obtain ⟨hfy, hfyle⟩ := hf q' _ hy
    obtain ⟨hbx, hbxle, hcx, hcxle⟩ := hbankclip q z.1 hx
    obtain ⟨hby, hbyle, hcy, hcyle⟩ := hbankclip q' _ hy
    have hc1 : |Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1) z.2.1| ≤
        3 * q.b :=
      (hclipabs _ _).trans (by rw [abs_of_pos hcx]; exact hcxle)
    have hc2 : |Conjectures.Bsd.SeedTests.Window.clip
        (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p))
        (Conjectures.Bsd.SeedTests.Window.rot
          (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1| ≤
        3 * q'.b :=
      (hclipabs _ _).trans (by rw [abs_of_pos hcy]; exact hcyle)
    have hc3 : |Conjectures.Bsd.SeedTests.Window.clip
        (q.clipAt z.1 / d.η) z.2.1| ≤ 3 * q.b / d.η :=
      (hclipabs _ _).trans (by
        rw [abs_div, abs_of_pos hcx, abs_of_pos d.jitter]
        exact div_le_div_of_nonneg_right hcxle d.jitter.le)
    have hc4 : |Conjectures.Bsd.SeedTests.Window.clip
        (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)
        (Conjectures.Bsd.SeedTests.Window.rot
          (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1| ≤
        3 * q'.b / d.η :=
      (hclipabs _ _).trans (by
        rw [abs_div, abs_of_pos hcy, abs_of_pos d.jitter]
        exact div_le_div_of_nonneg_right hcyle d.jitter.le)
    have hbankprod : |q.bankAt z.1 *
        q'.bankAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p)| ≤
        9 * q.b * q'.b := by
      rw [abs_mul, abs_of_pos hbx, abs_of_pos hby]
      calc q.bankAt z.1 *
            q'.bankAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p)
          ≤ (3 * q.b) * (3 * q'.b) :=
            mul_le_mul hbxle hbyle hby.le (mul_nonneg (by norm_num) (hbpos q).le)
        _ = 9 * q.b * q'.b := by ring
    have hclipprod : |q.σ * q'.σ *
        Conjectures.Bsd.SeedTests.Window.hue χ p *
        (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1) z.2.1 *
          Conjectures.Bsd.SeedTests.Window.clip
            (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p))
            (Conjectures.Bsd.SeedTests.Window.rot
              (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1)| ≤
        9 * q.b * q'.b := by
      rw [abs_mul, hhue, one_mul, abs_mul]
      calc |Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1) z.2.1| *
            |Conjectures.Bsd.SeedTests.Window.clip
              (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p))
              (Conjectures.Bsd.SeedTests.Window.rot
                (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1|
          ≤ (3 * q.b) * (3 * q'.b) :=
            mul_le_mul hc1 hc2 (abs_nonneg _) (mul_nonneg (by norm_num) (hbpos q).le)
        _ = 9 * q.b * q'.b := by ring
    have hetaprod : |d.η ^ 2 / 3 *
        (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1 / d.η) z.2.1 *
          Conjectures.Bsd.SeedTests.Window.clip
            (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)
            (Conjectures.Bsd.SeedTests.Window.rot
              (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1)| ≤
        3 * q.b * q'.b := by
      rw [abs_mul, abs_mul]
      have hη : |d.η ^ 2 / 3| = d.η ^ 2 / 3 := by
        apply abs_of_nonneg
        positivity
      rw [hη]
      calc d.η ^ 2 / 3 *
            (|Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1 / d.η) z.2.1| *
              |Conjectures.Bsd.SeedTests.Window.clip
                (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)
                (Conjectures.Bsd.SeedTests.Window.rot
                  (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1|)
          ≤ d.η ^ 2 / 3 * ((3 * q.b / d.η) * (3 * q'.b / d.η)) := by
            apply mul_le_mul_of_nonneg_left _
              (div_nonneg (sq_nonneg _) (by norm_num))
            exact mul_le_mul hc3 hc4 (abs_nonneg _)
              (div_nonneg (mul_nonneg (by norm_num) (hbpos q).le) d.jitter.le)
        _ = 3 * q.b * q'.b := by
            have hηne : d.η ≠ 0 := ne_of_gt d.jitter
            field_simp
    have hbrack : |q.bankAt z.1 *
          q'.bankAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) +
        q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p *
          (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1) z.2.1 *
            Conjectures.Bsd.SeedTests.Window.clip
              (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p))
              (Conjectures.Bsd.SeedTests.Window.rot
                (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1) +
        d.η ^ 2 / 3 *
          (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1 / d.η) z.2.1 *
            Conjectures.Bsd.SeedTests.Window.clip
              (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)
              (Conjectures.Bsd.SeedTests.Window.rot
                (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1)| ≤
        30 * q.b * q'.b := by
      have hsum := (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans
          (add_le_add hbankprod hclipprod)) hetaprod)
      have hbb : 0 ≤ q.b * q'.b :=
        mul_nonneg (hbpos q).le (hbpos q').le
      linarith only [hsum, hbb]
    unfold Strip.pay
    rw [abs_mul, abs_mul, abs_of_pos hfx, abs_of_pos hfy]
    calc q.f z.1 *
          q'.f (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) *
          |q.bankAt z.1 *
              q'.bankAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) +
            q.σ * q'.σ * Conjectures.Bsd.SeedTests.Window.hue χ p *
              (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1) z.2.1 *
                Conjectures.Bsd.SeedTests.Window.clip
                  (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p))
                  (Conjectures.Bsd.SeedTests.Window.rot
                    (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1) +
            d.η ^ 2 / 3 *
              (Conjectures.Bsd.SeedTests.Window.clip (q.clipAt z.1 / d.η) z.2.1 *
                Conjectures.Bsd.SeedTests.Window.clip
                  (q'.clipAt (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) / d.η)
                  (Conjectures.Bsd.SeedTests.Window.rot
                    (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1)|
        ≤ (q.m * q'.m) * (30 * q.b * q'.b) := by
          apply mul_le_mul _ hbrack (abs_nonneg _)
            (mul_nonneg q.weight.le q'.weight.le)
          exact mul_le_mul hfxle hfyle hfy.le q.weight.le
      _ = 30 * q.m * q'.m * q.b * q'.b := by ring
  have hweight : 0 < Conjectures.Bsd.SeedTests.Window.weight p := by
    unfold Conjectures.Bsd.SeedTests.Window.weight
    exact mul_pos (Conjectures.Bsd.SeedTests.Window.logp_pos p.1)
      (Real.exp_pos _)
  have hA : 0 ≤ 30 * q.m * q'.m * q.b * q'.b :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      q.weight.le) q'.weight.le) (hbpos q).le) (hbpos q').le
  by_cases hp : p.1 ∈ S
  · have hmeetmeas : MeasurableSet (q.meet q' p) := by
      have heq : q.meet q' p = q.band ∩
          (fun x => x + Conjectures.Bsd.SeedTests.Window.shift p) ⁻¹' q'.band := by
        ext x
        simp [Strip.meet]
      rw [heq]
      exact measurableSet_Ioc.inter
        (measurableSet_Ioc.preimage (measurable_add_const _))
    have hμeq : R.strip p.1 (q.meet q' p) =
        (R.rail p.1 hp).strip (q.meet q' p) := by
      unfold Conjectures.Bsd.SeedTests.Window.Tracks.strip
      rw [dif_pos hp]
    have hμuniv : R.strip p.1 (q.meet q' p) Set.univ =
        MeasureTheory.volume (q.meet q' p) := by
      rw [hμeq]
      unfold Conjectures.Bsd.SeedTests.Window.Rail.strip
      rw [Measure.restrict_apply_univ]
      exact (measurePreserving_fst.comp
        (R.rail p.1 hp).marginal).measure_preimage
        hmeetmeas.nullMeasurableSet
    have hμle : R.strip p.1 (q.meet q' p) Set.univ ≤
        ENNReal.ofReal q.ℓ := by
      rw [hμuniv]
      calc MeasureTheory.volume (q.meet q' p) ≤
            MeasureTheory.volume q.band :=
            measure_mono (fun x hx => hx.1)
        _ = ENNReal.ofReal q.ℓ := by
            unfold Strip.band
            rw [Real.volume_Ioc]
            congr 1
            ring
    have hfinite : IsFiniteMeasure (R.strip p.1 (q.meet q' p)) :=
      ⟨lt_of_le_of_lt hμle ENNReal.ofReal_lt_top⟩
    have hae : ∀ᵐ z ∂(R.strip p.1 (q.meet q' p)),
        ‖q.pay q' d (q.σ * q'.σ *
            Conjectures.Bsd.SeedTests.Window.hue χ p)
          z.1 (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) z.2.1
          (Conjectures.Bsd.SeedTests.Window.rot
            (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1‖ ≤
          30 * q.m * q'.m * q.b * q'.b := by
      rw [hμeq]
      unfold Conjectures.Bsd.SeedTests.Window.Rail.strip
      filter_upwards [ae_restrict_mem
        (hmeetmeas.preimage measurable_fst)] with z hz
      rw [Real.norm_eq_abs]
      exact hpay z hz
    have hint := norm_integral_le_of_norm_le
      (μ := R.strip p.1 (q.meet q' p))
      (g := fun _ => 30 * q.m * q'.m * q.b * q'.b)
      (integrable_const _) hae
    rw [Real.norm_eq_abs, integral_const] at hint
    simp only [smul_eq_mul] at hint
    have htoReal : (R.strip p.1 (q.meet q' p) Set.univ).toReal ≤ q.ℓ := by
      calc (R.strip p.1 (q.meet q' p) Set.univ).toReal ≤
            (ENNReal.ofReal q.ℓ).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hμle
        _ = q.ℓ := ENNReal.toReal_ofReal q.pos.le
    have hintbound : |∫ z, q.pay q' d (q.σ * q'.σ *
          Conjectures.Bsd.SeedTests.Window.hue χ p)
        z.1 (z.1 + Conjectures.Bsd.SeedTests.Window.shift p) z.2.1
        (Conjectures.Bsd.SeedTests.Window.rot
          (Conjectures.Bsd.SeedTests.Window.ppAngle θ p) z.2).1
        ∂R.strip p.1 (q.meet q' p)| ≤
        30 * q.m * q'.m * q.b * q'.b * q.ℓ := by
      refine hint.trans ?_
      have hreal : (R.strip p.1 (q.meet q' p)).real Set.univ ≤ q.ℓ :=
        htoReal
      calc (R.strip p.1 (q.meet q' p)).real Set.univ *
            (30 * q.m * q'.m * q.b * q'.b)
          ≤ q.ℓ * (30 * q.m * q'.m * q.b * q'.b) :=
            mul_le_mul_of_nonneg_right hreal hA
        _ = 30 * q.m * q'.m * q.b * q'.b * q.ℓ := by ring
    unfold Strip.reward
    rw [abs_mul, abs_of_pos hweight]
    exact (mul_le_mul_of_nonneg_left hintbound hweight.le).trans_eq (by ring)
  · unfold Strip.reward
    have hzero : R.strip p.1 (q.meet q' p) = 0 := by
      unfold Conjectures.Bsd.SeedTests.Window.Tracks.strip
      rw [dif_neg hp]
    rw [hzero]
    simp only [integral_zero_measure, mul_zero, abs_zero]
    exact mul_nonneg hweight.le (mul_nonneg hA q.pos.le)

open Conjectures.Bsd.SeedTests.Window

theorem Conjectures.Bsd.ClosureHwLayoutRewardAggregateBound : (∀ {I E : Type} [Fintype I] [Fintype E] (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (R : Conjectures.Bsd.SeedTests.Window.Tracks S θ) (L : OAI.NumberTheory.RankCircuits.Assembly.Layout I E) (χ : Conjectures.Bsd.SeedTests.Window.Color), (∀ p : Conjectures.Bsd.SeedTests.Window.PPIdx, Conjectures.Bsd.SeedTests.Window.weight p ≤ 4 / 5) ∧ (∑ a, Conjectures.Bsd.SeedTests.Window.weight (L.step a).q ≤ 4 / 5 * Fintype.card E) ∧ |L.reward R χ| ≤ ∑ a, 24 * (L.slot (L.step a).low).m * (L.slot (L.step a).high).m * (L.slot (L.step a).low).b * (L.slot (L.step a).high).b * (L.slot (L.step a).low).ℓ) := by
  intro I E _ _ S θ R L χ
  have w (p : PPIdx) : weight p ≤ 4 / 5 := by
    have h₁ : (5:ℝ)/2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h₂ : logp p.1 / 2 ≤ Real.exp (shift p / 2 - 1) := by
      linarith [logp_le_shift p, Real.add_one_le_exp (shift p / 2 - 1)]
    have h := mul_le_mul h₁ h₂ (half_pos (logp_pos p.1)).le (Real.exp_pos _).le
    rw [← Real.exp_add, show 1 + (shift p / 2 - 1) = shift p / 2 by ring] at h
    unfold weight
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [h]
  refine ⟨w,?_,?_⟩
  · calc
      _ ≤ ∑ _a : E, (4:ℝ)/5 := Finset.sum_le_sum fun a _ => w (L.step a).q
      _ = _ := by simp [mul_comm]
  unfold Layout.reward
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  let q := L.slot (L.step a).low
  let r := L.slot (L.step a).high
  have hb (t : Strip) : 0 < t.b := by linarith only [t.bank, t.clip]
  have hp : 0 ≤ 30 * q.m * r.m * q.b * r.b * q.ℓ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      q.weight.le) r.weight.le) (hb q).le) (hb r).le) q.pos.le
  exact (stripStepBound S θ R q r L.d χ (L.step a).q).trans
    ((mul_le_mul_of_nonneg_right (w (L.step a).q) hp).trans_eq (by dsimp [q,r]; ring))
