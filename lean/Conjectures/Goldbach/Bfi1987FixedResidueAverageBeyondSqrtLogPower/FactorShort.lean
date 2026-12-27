import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.FactorBand
-- SPDX-License-Identifier: Apache-2.0

/- Partial summation and the short factor bound. -/
noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset
open scoped BigOperators Classical

def variation (w : ℕ → ℂ) (l h : ℕ) : ℝ :=
  ‖w h‖ + ∑ m ∈ Ico l h, ‖w m - w (m+1)‖

lemma by_parts {l h : ℕ} (hl : l ≤ h) (w f : ℕ → ℂ) :
    (∑ n ∈ Icc l h, w n * f n) =
    w h * (∑ n ∈ Icc l h, f n) + ∑ m ∈ Ico l h, (w m - w (m+1)) * ∑ n ∈ Icc l m, f n := by
  induction h, hl using Nat.le_induction with
  | base => simp
  | succ h hl ih =>
    have he : Icc l (h+1) = insert (h+1) (Icc l h) := by
      ext n; simp only [mem_Icc,mem_insert];omega
    rw [he,sum_insert (by simp),sum_insert (by simp),ih,sum_Ico_succ_top hl]
    ring

lemma by_parts_bound {l h : ℕ} {w f : ℕ → ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hf : ∀ m ∈ Icc l h, ‖∑ n ∈ Icc l m, f n‖ ≤ D) :
    ‖∑ n ∈ Icc l h, w n * f n‖ ≤ variation w l h * D := by
  by_cases hh : l ≤ h
  · rw [by_parts hh,variation,add_mul,sum_mul]
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ ((norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_))
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hf h (mem_Icc.mpr ⟨hh,le_rfl⟩)) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hf i (Ico_subset_Icc_self hi)) (norm_nonneg _)
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty,norm_zero]
    unfold variation
    positivity

lemma variation_incr {l h : ℕ} (hl : l ≤ h) {w : ℕ → ℝ}
    (hp : 0 ≤ w l) (hm : MonotoneOn w (Set.Icc l h)) :
    variation (fun i => (w i:ℂ)) l h ≤ 2*w h := by
  have hh : 0 ≤ w h := hp.trans (hm (Set.left_mem_Icc.mpr hl) (Set.right_mem_Icc.mpr hl) hl)
  rw [variation,Complex.norm_of_nonneg hh]
  have he : (∑ i ∈ Ico l h, ‖(w i:ℂ) - w (i+1)‖) = w h - w l := by
    rw [← sum_Ico_sub w hl]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hi' := hm (show i ∈ Set.Icc l h from ⟨h₁,h₂.le⟩)
      (show i+1 ∈ Set.Icc l h from ⟨by omega,by omega⟩) (by omega)
    rw [norm_sub_rev,← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hi')]
  rw [he];linarith

lemma variation_decr {l h : ℕ} (hl : l ≤ h) {w : ℕ → ℝ}
    (hp : 0 ≤ w h) (hm : AntitoneOn w (Set.Icc l h)) :
    variation (fun i => (w i:ℂ)) l h = w l := by
  rw [variation,Complex.norm_of_nonneg hp]
  have he : (∑ i ∈ Ico l h, ‖(w i:ℂ) - w (i+1)‖) = w l - w h := by
    rw [← neg_sub (w h),← sum_Ico_sub w hl,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    have hi' := hm (show i ∈ Set.Icc l h from ⟨h₁,h₂.le⟩)
      (show i+1 ∈ Set.Icc l h from ⟨by omega,by omega⟩) (by omega)
    rw [← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr hi'),neg_sub]
  rw [he];ring

lemma section_rows {L U : ℕ} (hl : 0 < L) (α β g : ℕ → ℂ) :
    (∑ n ∈ Icc L U, conv α β n * g n) =
      ∑ a ∈ Icc 1 U, α a * ∑ b ∈ Icc (lower L a) (U/a), β b * g (a*b) := by
  rw [section_conv _ _ _ _ hl,sectionBox,sum_filter,sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter,mul_sum]
  have ha' := (mem_Icc.mp ha).1
  have he : (Icc 1 U).filter (fun b => a*b ∈ Icc L U) = Icc (lower L a) (U/a) := by
    ext b
    have hlo : 0 < lower L a := Nat.succ_pos _
    have hu := Nat.div_le_self U a
    simp only [mem_filter,mem_Icc,← mem_row ha' hl,mem_Ico]
    omega
  rw [he]
  exact sum_congr rfl fun _ _ => mul_assoc .. 

lemma StripTest.typeI {L U T : ℕ} {g α β : ℕ → ℂ} {ε W V : ℝ}
    (hs : StripTest U T g ε) (ht : 0 < T) (hW : 0 < W) (hV : 0 < V)
    (hα : ∀ a : ℕ, 1 ≤ a → a ≤ U → ‖α a‖ ≤ W)
    (hβ : ∀ l h : ℕ, 1 ≤ l → l ≤ h → h ≤ U → variation β l h ≤ V)
    (hc : ∀ a : ℕ, T^2 < a → a ≤ U → α a = 0) (hl : 0 < L) :
    ‖∑ n ∈ Icc L U, conv α β n * g n‖ ≤ W * V * (ε*U) := by
  have he := hs.nonneg
  rw [section_rows hl]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Icc 1 U, if a ≤ T^2 then W*(V*(ε*U/T^2)) else 0 := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨ha,hu⟩ := mem_Icc.mp ha
      split
      next h =>
        by_cases hv : lower L a ≤ U/a
        · rw [norm_mul]
          apply mul_le_mul (hα _ ha hu) _ (norm_nonneg _) hW.le
          refine (by_parts_bound (by positivity : 0 ≤ ε*U/(T:ℝ)^2) (fun m hm =>
            hs.small a ha h _ m ((mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)))).trans ?_
          exact mul_le_mul_of_nonneg_right (hβ _ _ (Nat.succ_pos _) hv (Nat.div_le_self _ _)) (by positivity)
        · rw [Icc_eq_empty_of_lt (by omega),sum_empty,mul_zero,norm_zero]
          positivity
      next h => simp [hc a (by omega) hu]
    _ ≤ ∑ _a ∈ Icc 1 (T^2), W*(V*(ε*U/T^2)) := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun a h =>
        mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩) (fun _ _ _ => by positivity)
    _ = _ := by
      simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_pow]
      field_simp

end Conjectures.Goldbach.Maynard11over21.Single
