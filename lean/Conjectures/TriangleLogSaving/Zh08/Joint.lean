import Conjectures.TriangleLogSaving.Zh08.Defs
import Conjectures.TriangleLogSaving.Zh02

-- Torus normalization and periodic lift from ZH02 by zhengzangw.
open MeasureTheory Filter
noncomputable section
namespace MoveEight

local instance jointVolume : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance jointHaar : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance jointProb : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma shift_energy {d : ℕ} (F : UnitAddTorus (Fin d) → ℂ) (hF : MemLp F 2)
    (a : ℝ → UnitAddTorus (Fin d)) (ha : Continuous a) (r : ℝ) :
    IntegrableOn (fun u => ∫ x, ‖F (x + a u) - F x‖ ^ 2) (Set.Icc 0 r) := by
  have hm := hF.aestronglyMeasurable
  let G := hm.mk F
  have hG : Measurable G := hm.stronglyMeasurable_mk.measurable
  have hmeas : StronglyMeasurable (fun u => ∫ x, ‖F (x + a u) - F x‖ ^ 2) := by
    have heq (u : ℝ) : (∫ x, ‖F (x + a u) - F x‖ ^ 2) = ∫ x, ‖G (x + a u) - G x‖ ^ 2 := by
      apply integral_congr_ae
      have ht : ∀ᵐ x, F (x + a u) = G (x + a u) :=
        (measurePreserving_add_right volume (a u)).quasiMeasurePreserving.ae
          (p := fun y => F y = G y) hm.ae_eq_mk
      filter_upwards [ht, hm.ae_eq_mk] with x hx hy
      rw [hx, hy]
    simp_rw [heq]
    apply StronglyMeasurable.integral_prod_right
    apply Measurable.stronglyMeasurable
    exact ((hG.comp (measurable_snd.add (ha.measurable.comp measurable_fst))).sub
      (hG.comp measurable_snd)).norm.pow_const 2
  have hi : Integrable (fun x => ‖F x‖ ^ 2) :=
    hF.integrable_norm_pow (p := 2) (by decide)
  refine (integrableOn_const (C := 4 * ∫ x, ‖F x‖ ^ 2) (s := Set.Icc 0 r)
    (μ := volume) (hs := isCompact_Icc.measure_ne_top)).mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hj : Integrable (fun x => ‖F (x + a u)‖ ^ 2) :=
    (hF.comp_measurePreserving (measurePreserving_add_right volume (a u))).integrable_norm_pow
      (p := 2) (by decide)
  calc
    _ ≤ ∫ x, 2 * (‖F (x + a u)‖ ^ 2 + ‖F x‖ ^ 2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        ((hj.add hi).const_mul 2)
      refine Eventually.of_forall fun x => ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
        (by simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖F (x + a u)‖ - ‖F x‖)])
    _ = _ := by
      rw [integral_const_mul, integral_add hj hi,
        integral_add_right_eq_self (fun x => ‖F x‖ ^ 2) (a u)]
      ring

theorem joint {d : ℕ} (f : (Fin d → ℝ) → ℝ) (hf : good f) (p : Fin d) (r : ℝ) :
    IntegrableOn (cost f p) (Set.Icc 0 r) := by
  let F := fun x => (f x : ℂ)
  have hm : MemLp F 2 (volume.restrict (Set.Icc 0 1)) := by
    apply hf.1.mono (Complex.continuous_ofReal.comp_aestronglyMeasurable
      hf.1.aestronglyMeasurable)
    exact Eventually.of_forall fun x => by simp
  have eq (x : Fin d → ℝ) : ZH02.lift F (fun i => x i) = (f x : ℂ) :=
    ZH02.lift_eq (f := F) (fun y n => by simp [F, hf.2]) x
  let a : ℝ → UnitAddTorus (Fin d) := fun u i => if i = p then ↑u else 0
  have ha : Continuous a := by
    apply continuous_pi
    intro i
    by_cases hi : i = p
    · simp only [a, ite_eq_left hi]
      exact AddCircle.continuous_mk' 1
    · simp only [a, ite_eq_right hi]
      exact continuous_const
  have shift (x : Fin d → ℝ) (u : ℝ) :
      (fun i => (x i : UnitAddCircle)) + a u =
      fun i => ((Function.update x p (x p + u)) i : UnitAddCircle) := by
    ext i
    by_cases hi : i = p
    · subst i
      simp [a, QuotientAddGroup.mk_add]
    · simp [a, hi]
  have hcost : cost f p = fun u => ∫ x, ‖ZH02.lift F (x + a u) - ZH02.lift F x‖ ^ 2 := by
    funext u
    rw [ZH02.cube]
    simp only [shift, eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, cost, B, diff]
  rw [hcost]
  exact shift_energy _ (ZH02.lift_mem hm) a ha r

end MoveEight
