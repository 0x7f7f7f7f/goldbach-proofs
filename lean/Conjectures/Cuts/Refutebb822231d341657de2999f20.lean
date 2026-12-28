import Conjectures.Cuts.Refutebb822231d341657de2999f20.Analytic
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Axis
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Bound
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Bridge
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Compact
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Continuity
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Core
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Decay
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Gauss

theorem Conjectures.Cuts.Refutebb822231d341657de2999f20 : ¬ (open scoped Classical in
open MeasureTheory in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let vanish := fun f => ∀ s, zero s →
  0 < analyticOrderNatAt riemannZeta s ∧
  ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ Integrable f ∧ (∫ x : ℝ, f x) = 1
let attainable := fun b : ℝ => ∃ f : ℝ → ℝ,
  (∀ l : ℕ, ContDiff ℝ l f) ∧ prob f ∧ (∀ x, x < 0 → f x = 0) ∧ vanish f ∧
  ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
   ∀ x : ℝ, 0 ≤ x → f x ≤ C * Real.exp (-a * Real.exp (b*x))
attainable 1) := by
  intro hex
  obtain ⟨f, hd, hp, hs, hv, K, a, hk, ha, hb⟩ := hex
  obtain ⟨hn, _, hm⟩ := hp
  have hc := (hd 0).continuous
  have hbound : ∀ x : ℝ, |f x| ≤ K * Real.exp (-a * Real.exp x) := by
    intro x
    rcases lt_or_ge x 0 with hx | hx
    · rw [hs x hx, abs_zero]
      positivity
    simpa only [abs_of_nonneg (hn x), one_mul] using hb x hx
  obtain ⟨B, hB, hval⟩ := OneSide.decay_bound hk ha hs hbound
  obtain ⟨hg, hh⟩ := OneSide.mobius f hc hs K a hk ha hbound
  have hready : OneSide.Ready f := ⟨hc, ⟨B, hB, hval⟩, hv⟩
  have hline : GridStability.line (5/4) := by norm_num [GridStability.line]
  have hpos := OneSide.positivity_trans hc hn hm (OneSide.weight_integrable hc hB hval hline)
  let w := GridStability.Mobius.W f
  let v := GridStability.Mobius.W (fun x => f (-x))
  have hw : Continuous w := OneSide.undens (w := w) hg.1
  have hu : Continuous v := OneSide.undens (w := v) hh.1
  have hflip : ∀ x : ℝ, |f (-x)| ≤ B * Real.exp (-|x|) :=
    fun x => by simpa only [abs_neg] using hval (-x)
  obtain ⟨he, hne⟩ := OneSide.reflect_nonzero hready hpos hw hu
    (OneSide.axis_cont hw (OneSide.good_int hg)) (OneSide.axis_cont hu hh.2.2)
    (fun _ h => ⟨OneSide.series_weight_integrable (f := f) hw hB hval h,
       OneSide.series_transform hc hB hval h⟩)
    (fun _ h => ⟨OneSide.series_weight_integrable (f := fun x => f (-x)) hu hB hflip h,
       OneSide.series_transform (f := fun x => f (-x)) (hc.comp continuous_neg) hB hflip h⟩)
  apply hne
  apply OneSide.axis_null
  exact OneSide.contradiction_core (OneSide.gauss_flip he) (OneSide.analytic_cos hg)
    (OneSide.gauss_cos hg) (OneSide.compact_cos hh)
