import Conjectures.EdgePublic.HcBreakpointRanksAndVariationOfH.Steps

noncomputable section
namespace HcRanks

open Set MeasureTheory

variable (p : ℕ) [Fact p.Prime] {h r : ℕ}
  (a : Fin h → Fin r → ℤ) (x : Fin h → ℝ) (A : Finset (Fin h)) {δ ε : ℝ}

theorem in_band (hA : ∀ i ∈ A, 0 < x i) (hpδ : 1 + δ ≤ p) (hs : separated p x δ)
    (hε : 0 < ε) (he : ε < δ) (t : T p x) {w : ℝ} (hw : w ∈ band p x ε t) :
    M p a (k p (Y x A ε) w) = M p a (k p x t.val) + rank p a x A t := by
  rw [move p x A hA hpδ hs hε he t hw, rank_increment]

theorem band_integral (hA : ∀ i ∈ A, 0 < x i) (hpδ : 1 + δ ≤ p) (hs : separated p x δ)
    (hε : 0 < ε) (he : ε < δ) (t : T p x) :
    g p * (∫ w in band p x ε t, F p a (Y x A ε) w - F p a x w) =
      ε * weight p a x A t := by
  have hdiff : EqOn (fun w => F p a (Y x A ε) w - F p a x w)
      (fun _ => (rank p a x A t : ℝ)) (band p x ε t) := by
    intro w hw
    simp only [F, in_band p a x A hA hpδ hs hε he t hw, stationary p x hs he t hw,
      Nat.cast_add, add_sub_cancel_left]
  have hl : 0 ≤ (1+ε)*t.val - t.val :=
    sub_nonneg.mpr (le_mul_of_one_le_left t.property.1.le (by linarith))
  rw [band, setIntegral_congr_fun measurableSet_Ico hdiff, setIntegral_const,
    Real.volume_real_Ico, max_eq_left hl, smul_eq_mul, weight]
  ring

theorem sum_bands (hA : ∀ i ∈ A, 0 < x i) (hpδ : 1 + δ ≤ p) (hs : separated p x δ)
    (hε : 0 < ε) (he : ε < δ) :
    HasSum (fun t : T p x => ε * weight p a x A t) (H p a (Y x A ε) - H p a x) := by
  have := count_T p x
  let s := ⋃ t, band p x ε t
  let f := fun w => F p a (Y x A ε) w - F p a x w
  have hi : IntegrableOn f (Ioi 0) := (F_int p a (Y x A ε)).sub (F_int p a x)
  have hm : ∀ t, MeasurableSet (band p x ε t) := fun _ => measurableSet_Ico
  have hsub : s ⊆ Ioi (0 : ℝ) := by
    intro w hw
    obtain ⟨t, ht⟩ := mem_iUnion.mp hw
    exact t.property.1.trans_le ht.1
  have hz : (∫ w in Ioi 0 \ s, f w) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => ?_
    unfold f F
    rw [outside p x A hA hε hw.1 hw.2, sub_self]
  rw [setIntegral_sdiff (MeasurableSet.iUnion hm) hi hsub, sub_eq_zero] at hz
  have heq : H p a (Y x A ε) - H p a x = g p * ∫ w in s, f w := by
    rw [H_eq, H_eq, ← mul_sub, ← integral_sub (F_int p a (Y x A ε)) (F_int p a x),
      ← hz]
    rfl
  have hsum := (hasSum_integral_iUnion hm (disjoint_bands p x hs he)
    (hi.mono_set hsub)).mul_left (g p)
  have hc : (fun t : T p x => ε * weight p a x A t) =
      fun t => g p * ∫ w in band p x ε t, f w := by
    funext t
    exact (band_integral p a x A hA hpδ hs hε he t).symm
  rw [heq, hc]
  exact hsum

theorem abs_weight (hA : ∀ i ∈ A, 0 < x i) (hδ : 0 < δ)
    (hpδ : 1 + δ ≤ p) (hs : separated p x δ) :
    Summable (fun t : T p x => |weight p a x A t|) := by
  have hp := half_pos hδ
  have hsum := sum_bands p a x A hA hpδ hs hp (half_lt_self hδ)
  have hw : Summable (weight p a x A) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] using
      (hsum.mul_left (δ/2)⁻¹).summable
  exact hw.abs

theorem variation (hA : ∀ i ∈ A, 0 < x i) (hpδ : 1 + δ ≤ p) (hs : separated p x δ)
    (hε : 0 < ε) (he : ε < δ) :
    H p a (Y x A ε) - H p a x = ε * ∑' t : T p x, weight p a x A t := by
  rw [← (sum_bands p a x A hA hpδ hs hε he).tsum_eq, tsum_mul_left]

end HcRanks
