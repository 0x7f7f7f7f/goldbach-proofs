import Conjectures.TriangleLogSaving.Rv01.CLogFourth
import Conjectures.TriangleLogSaving.Rv01.SupportWindow

noncomputable section
namespace TriangleRv01.Low
open Osc MeasureTheory
open PrimeRows (X μ)
open TriangleRv03 (W D)
variable {c : Case} {B : ℝ} {j : ℕ}

lemma law_eq (K : ℕ) : law K = μ K := cube_eq

namespace Setup
variable (e : Setup c)
def observed (j : ℕ) (y : X c.K) := c.score j (c.wave e.q e.twist e.α y)
def heightAt (j : ℕ) (y : X c.K) :=
  ∫ z in c.sheetAt j, |Real.log ‖c.wave e.q e.twist e.α y z‖|

lemma height_mom (s : Support.Screen c j B) (hr : c.Regular) (hj : j < c.K) :
    Mom (law c.K) 4 (e.heightAt j) (c.H^5) := by
  obtain ⟨hc,_,_,hb⟩ := hr j hj e.q e.adjacent e.twist e.α e.range
  have hl : 100 ≤ c.H := e.legal.time.log
  let F := c.wave e.q e.twist e.α
  let ν := volume.restrict (c.sheetAt j)
  haveI : IsFiniteMeasure ν := ⟨by simp [ν,s.compact.measure_lt_top]⟩
  have hF : AEStronglyMeasurable
      (Function.uncurry (fun y z => |Real.log ‖F y z‖|)) ((law c.K).prod ν) :=
    ((continuous_abs.measurable.comp Real.measurable_log).comp_aemeasurable
      (joint_aesm s.compact hc).norm.aemeasurable).aestronglyMeasurable
  have hh := Mom.weighted_pos (μ := law c.K) (ν := ν) (n := 4)
    (F := fun y z => |Real.log ‖F y z‖|) (A := c.H^4) (B := fun _ => 1)
    (by decide) (by positivity) (fun _ => zero_lt_one) (integrable_const _) hF
  apply Mom.weak (A := c.H^4 * ∫ _z, (1:ℝ) ∂ν) (hh ?_)
  · rw [integral_const,smul_eq_mul,mul_one,pow_succ c.H 4]
    exact mul_le_mul_of_nonneg_left (s.vol.trans hl) (by positivity)
  filter_upwards [ae_restrict_mem s.compact.measurableSet] with z hz
  obtain ⟨_,hlow,hi,hup⟩ := hb z hz
  rw [← law_eq] at hlow hi hup
  rw [mul_one]
  exact fourth hl (Support.model_ct c e.q e.twist (c.scaleAt e.α) z) hi hlow hup

lemma observed_mom (s : Support.Screen c j B) (hr : c.Regular) (hj : j < c.K) :
    Mom (μ c.K) 2 (e.observed j) (c.H^21) := by
  rw [← law_eq]
  let F := c.wave e.q e.twist e.α
  let f := fun y => W c.K c.t c.E c.L j (F y)
  let g := fun y => D c.K c.t c.E c.L j (F y)
  obtain ⟨hc,ha,hz,_⟩ := hr j hj e.q e.adjacent e.twist e.α e.range
  obtain ⟨hf,hg⟩ := s.law.meas F hc ha hz
  have hb : ∀ y, ‖f y‖ + ‖g y‖ ≤ B * e.heightAt j y := by
    intro y
    rw [Real.norm_eq_abs]
    exact s.law.single _ (ha y) (hz y)
  have hm := (e.height_mom s hr hj).const_mul B
  rw [Real.norm_eq_abs,abs_of_nonneg s.nonneg] at hm
  have hn := hm.weak (show B * c.H^5 ≤ c.H^10 by
    rw [show (10:ℕ) = 5+5 from rfl,pow_add]
    exact mul_le_mul_of_nonneg_right s.le (by have := e.legal.time.hp; unfold Case.H; positivity))
  have hu : Mom (law c.K) 4 f (c.H^10) := hn.via hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (le_add_of_nonneg_right (norm_nonneg _)).trans
      ((hb y).trans (le_abs_self _)))
  have hv : Mom (law c.K) 4 g (c.H^10) := hn.via hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (le_add_of_nonneg_left (norm_nonneg _)).trans
      ((hb y).trans (le_abs_self _)))
  have ht := (hu.times_norm (p:=2) hu).sub (hv.smaller (by decide : 1 ≤ 2) (by decide))
  have he : c.H^10*c.H^10+c.H^10 ≤ c.H^21 := by
    have h : 100 ≤ c.H := e.legal.time.log
    rw [← pow_add,pow_succ c.H 20]
    have hl : c.H^10 ≤ c.H^20 := pow_le_pow_right₀ (by linarith) (by decide)
    change c.H^20+c.H^10 ≤ c.H^20 * c.H
    exact (add_le_add le_rfl hl).trans ((mul_two _).symm.le.trans
      (mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)))
  change Mom (law c.K) 2 (fun y => ‖f y‖^2 - g y) _
  simp only [sq]
  exact ht.weak he

end Setup
end TriangleRv01.Low
