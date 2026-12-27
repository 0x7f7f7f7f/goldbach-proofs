import Conjectures.TriangleLogSaving.Tg02.Windows

/-! Two-sided energy estimates, keeping all positive and negative ordinates in the tail. -/


noncomputable section
open Real Finset
namespace TG02

variable {T b C : ℝ} {V U : Finset ℝ}

lemma energy_nonneg (rh : RiemannHypothesis) (H : Large T) (hV : Win T V) :
    0 ≤ energy T V := by
  refine sum_nonneg fun v hv => mul_nonneg (w_nonneg _) ?_
  have hr := (row_formula rh H.pos H.lp (win_pos H hV hv)).2
  exact hasSum_le (fun u => entry_nonneg H v u) hasSum_zero hr

theorem lower (rh : RiemannHypothesis) (H : Large T) (hV : Win T V) (U : Finset ℝ)
    (hK : ∀ d : ℝ, |d| ≤ T^(-b) → min b 1 / 2 * log T ≤ K T d) :
    (min b 1 / 2 * log T) * pairs V U (T^(-b)) ≤ energy T V := by
  unfold pairs energy
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (w_nonneg _)
  rw [mass, mul_sum]
  have hr := (row_formula rh H.pos H.lp (win_pos H hV hv)).2
  refine le_trans ?_ (sum_le_hasSum (neighbors U v (T^(-b))) (fun u _ => entry_nonneg H v u) hr)
  refine sum_le_sum fun u hu => ?_
  obtain ⟨he, hd⟩ := mem_filter.mp hu
  rw [entry, ite_eq_right (mem_erase.mp he).1, mul_comm]
  exact mul_le_mul_of_nonneg_left (hK _ (by rwa [abs_sub_comm])) (w_nonneg _)

private def part (S : Finset ℝ) (u : ℝ) := if u ∈ S then w u else 0

private lemma part_sum (S : Finset ℝ) : HasSum (part S) (mass S) := by
  have h : HasSum (part S) (∑ u ∈ S, part S u) :=
    hasSum_sum_of_ne_finset_zero fun u hu => ite_eq_right hu
  rwa [show (∑ u ∈ S, part S u) = mass S from sum_congr rfl (fun u hu => ite_eq_left hu)] at h

private lemma part_nn (S : Finset ℝ) (u : ℝ) : 0 ≤ part S u := by
  unfold part
  split
  · exact w_nonneg _
  · exact le_rfl

private lemma entry_le (H : Large T) (hV : Win T V) (hU : Near T U)
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : 1/log T ≤ b^2/2)
    {v : ℝ} (hv : v ∈ V) (u : ℝ) :
    entry T v u ≤ log T * part (neighbors U v (T^(-b))) u +
      b * log T * part (neighbors U v (1/log T)) u +
      part (neighbors U v b) u + b * tail v u := by
  have ht := H.pos
  have hL := H.lp
  have hp := w_nonneg u
  have h₁ := mul_nonneg hL.le (part_nn (neighbors U v (T^(-b))) u)
  have h₂ := mul_nonneg (mul_nonneg hb.le hL.le) (part_nn (neighbors U v (1/log T)) u)
  have h₃ := part_nn (neighbors U v b) u
  have h₄ : 0 ≤ b * tail v u := by unfold tail; positivity
  unfold entry
  split
  · exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄
  next he =>
    by_cases hu : w u = 0
    · rw [hu, zero_mul]
      exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄
    have mem := fun {D : ℝ} => @mem_of_close T V U hV hU v u D hv hu he
    by_cases hd : |v-u| ≤ 1/log T
    · by_cases hs : |v-u| ≤ T^(-b)
      · have hn := mem hs (rpow_le_one_of_one_le_of_nonpos (by linarith [H.big]) (by linarith))
        have h : w u * K T (v-u) ≤ log T * part (neighbors U v (T^(-b))) u := by
          rw [part, ite_eq_left hn, mul_comm]
          exact mul_le_mul_of_nonneg_right (K_close H hd) hp
        linarith only [h, h₂, h₃, h₄]
      · have hn := mem hd ((div_le_one hL).mpr (by linarith [H.logs]))
        have h : w u * K T (v-u) ≤ b*log T * part (neighbors U v (1/log T)) u := by
          rw [part, ite_eq_left hn, mul_comm]
          exact mul_le_mul_of_nonneg_right (K_medium H hd (lt_of_not_ge hs)) hp
        linarith only [h, h₁, h₃, h₄]
    · by_cases hg : |v-u| ≤ b
      · have h : w u * K T (v-u) ≤ part (neighbors U v b) u := by
          rw [part, ite_eq_left (mem hg hb1)]
          exact mul_le_of_le_one_right hp (K_outside H (lt_of_not_ge hd))
        linarith only [h, h₁, h₂, h₄]
      · have h : w u * K T (v-u) ≤ b * tail v u := by
          rw [tail, mul_left_comm b]
          exact mul_le_mul_of_nonneg_left (K_far H hb hb1 hl (lt_of_not_ge hg)) hp
        linarith only [h, h₁, h₂, h₃]

private lemma row_le (rh : RiemannHypothesis) (H : Large T) (hV : Win T V)
    (hU : Near T U) (hB : Bounds C T V U)
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : 1/log T ≤ b^2/2) {v : ℝ} (hv : v ∈ V) :
    row T v ≤ log T * mass (neighbors U v (T^(-b))) +
      b * log T * mass (neighbors U v (1/log T)) +
      mass (neighbors U v b) + b * (C * log T) := by
  obtain ⟨s, hs, hs'⟩ := hB.far v hv
  have h := ((((part_sum (neighbors U v (T^(-b)))).mul_left (log T)).add
      ((part_sum (neighbors U v (1/log T))).mul_left (b * log T))).add
      (part_sum (neighbors U v b))).add (hs.mul_left b)
  exact (hasSum_le (entry_le H hV hU hb hb1 hl hv)
    (row_formula rh H.pos H.lp (win_pos H hV hv)).2 h).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs' hb.le))

private lemma energy_le (rh : RiemannHypothesis) (H : Large T) (hV : Win T V)
    (hU : Near T U) (hB : Bounds C T V U)
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : 1/log T ≤ b^2/2) :
    energy T V ≤ log T * pairs V U (T^(-b)) + b * log T * pairs V U (1/log T) +
      pairs V U b + b * (C * log T) * mass V := by
  unfold energy pairs
  rw [show mass V = ∑ v ∈ V, w v from rfl]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun v hv => ?_
  exact (mul_le_mul_of_nonneg_left (row_le rh H hV hU hB hb hb1 hl hv)
    (w_nonneg v)).trans_eq (by ring)

theorem upper (rh : RiemannHypothesis) (H : Large T) (hV : Win T V)
    (hU : Near T U) (hB : Bounds C T V U) (hc : 0 < C)
    (hb : 0 < b) (hb1 : b ≤ 1) (hl : 1/log T ≤ b^2/2) :
    energy T V ≤ log T * pairs V U (T^(-b)) + b * (4*C+C^2) * T * log T^2 := by
  have ht := H.pos
  have hL := H.lp
  have h₁ := hB.count (1/log T) (by positivity) ((div_le_one hL).mpr (by linarith [H.logs]))
  rw [show (1/log T)*log T = 1 by field_simp] at h₁
  have h₂ := hB.count b hb.le hb1
  have h₃ : 1 ≤ b*log T := (div_le_iff₀ hL).mp (hl.trans (by nlinarith))
  have h₄ : pairs V U b ≤ C * (2*(b*log T)) * (T*log T) :=
    h₂.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [h₃]) hc.le) (by positivity))
  refine (energy_le rh H hV hU hB hb hb1 hl).trans ?_
  have ha := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b * log T by positivity)
  have hd := mul_le_mul_of_nonneg_left hB.size (show 0 ≤ b * (C * log T) by positivity)
  linarith only [ha, h₄, hd]

end TG02
