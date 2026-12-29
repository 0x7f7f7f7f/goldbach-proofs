import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.Line

-- SPDX-License-Identifier: Apache-2.0
/- Integrating an orbit of intervals over one period. The two corrections
at the ends of the period are translates of a compactly supported function. -/
namespace TilingPlane.Row
open Set MeasureTheory
open scoped Classical
noncomputable section

def spill (a b p : ℝ) : ℝ :=
  max (p+b) 0 - max (p+a) 0 - (b-a) * (mark (0 ≤ p) : ℝ)

lemma spill_zero {a b p : ℝ} (hp : |a| + |b| < |p|) : spill a b p = 0 := by
  have h₁ := abs_le.mp (le_refl |a|)
  have h₂ := abs_le.mp (le_refl |b|)
  unfold spill
  by_cases h : 0 ≤ p
  · rw [abs_of_nonneg h] at hp
    rw [max_eq_left (by linarith),max_eq_left (by linarith),mark_yes h]
    push_cast
    ring
  rw [abs_of_neg (lt_of_not_ge h)] at hp
  rw [max_eq_right (by linarith),max_eq_right (by linarith),mark_no h]
  simp

lemma truncated_length (a b s : ℝ) (hab : a ≤ b) (hs : 0 ≤ s) :
    max (min s b - max 0 a) 0 =
      (max b 0 - max a 0) - (max (b-s) 0 - max (a-s) 0) := by
  by_cases h : b ≤ 0
  · rw [min_eq_right (h.trans hs), max_eq_left (hab.trans h),
      max_eq_right (by linarith), max_eq_right h, max_eq_right (hab.trans h),
      max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  by_cases k : s ≤ a
  · rw [min_eq_left (k.trans hab), max_eq_right (hs.trans k), max_eq_right (by linarith),
      max_eq_left (hs.trans (k.trans hab)), max_eq_left (hs.trans k),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  have he : max 0 a ≤ min s b := max_le (le_min hs (le_of_not_ge h))
    (le_min (le_of_not_ge k) hab)
  rw [max_eq_left (sub_nonneg.mpr he),max_comm 0, max_eq_left (le_of_not_ge h),
    max_eq_right (show a-s ≤ 0 by linarith)]
  rcases le_total s b with e | e
  · rw [min_eq_left e, max_eq_left (sub_nonneg.mpr e)]
    ring
  rw [min_eq_right e, max_eq_right (sub_nonpos.mpr e)]
  ring

lemma length_formula {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (p : ℝ) :
    max (min s (p+b) - max 0 (p+a)) 0 = spill a b p - spill a b (p-s) +
      (b-a) * (mark (p ∈ Ico 0 s) : ℝ) := by
  rw [truncated_length _ _ _ (by linarith) hs]
  have he : mark (p ∈ Ico 0 s) = mark (0 ≤ p) - mark (0 ≤ p-s) := by
    have ht : 0 ≤ p-s ↔ s ≤ p := sub_nonneg
    rw [ht]
    rcases hs.eq_or_lt with h | h
    · subst s
      simp [mark]
    exact mark_seg h p
  unfold spill
  rw [he,Int.cast_sub, show p-s+b = p+b-s by ring, show p-s+a = p+a-s by ring]
  ring

variable {A : Type} (F : Row A)

lemma seg_mass (i : A) {a b s : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) :
    (∫ x in Ico 0 s, ((F.wt i * mark (x - F.site i ∈ Ico a b) : ℤ) : ℝ)) =
      ((F.wt i : ℝ) * spill a b (F.site i) - (F.wt i : ℝ) * spill a b (F.site i-s)) +
      ((F.wt i * mark (F.site i ∈ Ico 0 s) : ℤ) : ℝ) * (b-a) := by
  simp_rw [F.seg_real]
  rw [setIntegral_indicator measurableSet_Ico, Ico_inter_Ico, setIntegral_const,
    Real.volume_real_Ico, smul_eq_mul, length_formula hab hs, Int.cast_mul]
  ring

lemma spill_sum (a b s C : ℝ) (h : |a| + |b| + |s| ≤ C) :
    (∑ i ∈ F.slice C, (F.wt i : ℝ) * spill a b (F.site i-s)) =
      ∑ᶠ i, (F.wt i : ℝ) * spill a b (F.site i-s) := by
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change (F.wt i : ℝ) * spill a b (F.site i-s) ≠ 0 at hi
  rw [Finset.mem_coe, F.mem_slice]
  constructor
  · intro he
    exact hi (by simp [he])
  by_contra! he
  have ht := abs_add_le (F.site i-s) s
  rw [sub_add_cancel] at ht
  exact hi (by rw [spill_zero (by linarith), mul_zero])

theorem period_mass {s : ℝ} (hp : F.repeats s) (hs : 0 < s) {a b : ℝ} (hab : a < b) :
    (∫ x in Ico 0 s, (F.load a b x : ℝ)) = (F.count s : ℝ) * (b-a) := by
  let C := |a| + |b| + |s|
  have h₁ := abs_le.mp (le_refl |a|)
  have h₂ := abs_le.mp (le_refl |b|)
  have h₃ := abs_le.mp (le_refl |s|)
  have hov (x : ℝ) (hx : x ∈ Ico 0 s) := F.load_part a b C x
    (by unfold C; linarith [hx.1]) (by unfold C; linarith [hx.2])
  have hv : EqOn (fun x => (F.load a b x : ℝ)) (fun x => ∑ i ∈ F.slice C,
      ((F.wt i * mark (x - F.site i ∈ Ico a b) : ℤ) : ℝ)) (Ico 0 s) := by
    intro x hx
    simp only [hov x hx, Int.cast_sum]
  rw [setIntegral_congr_fun measurableSet_Ico hv, integral_finsetSum _
    (fun i _ => F.seg_integrable i a b s)]
  simp only [fun i => F.seg_mass i hab.le hs.le, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [F.count_part s C (by unfold C; linarith) (by unfold C; linarith),
    Int.cast_sum, Finset.sum_mul, add_eq_right, sub_eq_zero]
  have h := F.spill_sum a b 0 C (by unfold C; rw [abs_zero]; linarith)
  simp only [sub_zero] at h
  rw [h,F.spill_sum a b s C le_rfl]
  obtain ⟨e,he,hk⟩ := hp
  rw [← finsum_comp_equiv e]
  simp only [he,hk]

end
end TilingPlane.Row
