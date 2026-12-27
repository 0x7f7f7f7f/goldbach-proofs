import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.Cells

-- SPDX-License-Identifier: Apache-2.0

/-!
# Uniform volumes of thin strips in the polar chart

The volume of a strip is bounded by a constant times its width. The
constant is independent of the centre in the compact logarithmic box.
-/
noncomputable section
open MeasureTheory Real
namespace Quartic7.Semi

theorem rect_measure (a b : ℝ) : volume.real (rect a b) = (max (b-a) 0)^4 := by
  rw [measureReal_def,rect,volume_pi_pi,ENNReal.toReal_prod]
  simp [Real.volume_Ico,ENNReal.toReal_ofReal']

theorem fourth_sub {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3) :
    b^4-a^4 ≤ (b-a)*108 := by
  rw [show b^4-a^4 = (b-a)*((b+a)*(b^2+a^2)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab)
  have h₀ : 0 ≤ b := ha.trans hab
  calc
    _ ≤ ((3:ℝ)+3)*(3^2+3^2) := by gcongr <;> linarith
    _ = _ := by norm_num

theorem strips {a b c d : ℝ} (h₁ : -1 ≤ a) (h₂ : d ≤ 2) (h₃ : a ≤ b) (h₄ : c ≤ d) :
    volume.real (rect a d) - volume.real (rect b c) ≤ ((b-a)+(d-c))*108 := by
  rw [rect_measure,rect_measure]
  have hh : max (c-b) 0 ≤ max (d-a) 0 := max_le_max (by linarith) le_rfl
  have hu : max (d-a) 0 ≤ 3 := max_le (by linarith) (by norm_num)
  refine (fourth_sub (le_max_right _ _) hh hu).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 108)
  rw [sub_le_iff_le_add]
  exact max_le (by linarith only [le_max_left (c-b) 0])
    (by linarith only [le_max_right (c-b) 0,h₃,h₄])

def penalty (v : Space) : ℝ := 108 * (weight v * exp 12) / covol
lemma penalty_pos {v : Space} (hv : solid v) : 0 < penalty v := by
  unfold penalty
  have := weight_pos hv
  have := covol_pos
  positivity

lemma chart_strip {a b c d : ℝ} {v u : Space} (hv : solid v) (hu : u ∈ square 0 1)
    (h₁ : -1 ≤ a) (h₂ : d ≤ 2) (h₃ : a ≤ b) (h₄ : c ≤ d) :
    vol (chart (chart v u) '' rect a d) - vol (chart (chart v u) '' rect b c) ≤
      ((b-a)+(d-c)) * penalty v := by
  let w := chart v u
  have hw : solid w := solid_chart hv _
  have hm := rect_mono h₃ h₄
  have ha : ∀ s ∈ rect a d, principal s :=
    fun _ => rect_principal (by linarith) (by linarith)
  have hb : ∀ s ∈ rect b c, principal s := fun s h => ha s (hm h)
  let g := weight ∘ chart w
  have hg : IntegrableOn g (rect a d) :=
    integrable_rect (weight_cont.comp (chart_cont w)) _ _
  let B := weight v * exp 12
  have hB : 0 ≤ B := mul_nonneg (weight_nonneg v) (exp_pos _).le
  have hgB : ∀ s ∈ rect a d, g s ≤ B := by
    intro s hs
    change weight (chart (chart v u) s) ≤ weight v * exp 12
    rw [weight_chart,weight_chart,mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg _)
    apply exp_le_exp.mpr
    have hru : rate u ≤ 4 := by
      unfold rate
      have he : ∀ i, u i ≤ 1 := hu.2
      linarith only [he 0,he 1,he 2]
    linarith only [hru,(rate_bounds hs).2,h₂]
  have hA := rect_measurable a d
  have hD := rect_measurable b c
  have hs := (Set.sdiff_subset : rect a d \ rect b c ⊆ rect a d)
  have h' := setIntegral_mono_on (hg.mono_set hs)
    ((integrable_rect (continuous_const (y:=B)) a d).mono_set hs) (hA.diff hD)
    (fun s h => hgB s h.1)
  rw [setIntegral_sdiff hD hg hm,setIntegral_const,smul_eq_mul,
    measureReal_sdiff hm hD (measure_ne_top_of_subset (rect_sub a d)
      (square_compact a d).measure_lt_top.ne)] at h'
  change vol (chart w '' _) - vol (chart w '' _) ≤ _
  rw [vol,vol,← sub_div,chart_volume hw hA ha,chart_volume hw hD hb]
  refine (div_le_div_of_nonneg_right
    (h'.trans (mul_le_mul_of_nonneg_right (strips h₁ h₂ h₃ h₄) hB)) covol_pos.le).trans_eq ?_
  unfold penalty B
  ring

end Quartic7.Semi
