import Conjectures.TriangleLogSaving.Er04.Core
import Conjectures.TriangleLogSaving.Er04.Prime

/-!
The extra prime and prime-square conditions each give a short interval on
the logarithmic scale. The prime interval estimate also controls these
intervals after removing the logarithmic weights.
-/

namespace ER4
open Finset Filter

theorem tags_weight {T : ℕ} (ht : 0 < (T : ℝ)) (hl : 1 ≤ Real.log T) :
    (∑ x ∈ tags T, wt x) ≤ 109 := by
  have hnot : ((1, 1) : Tag) ∉ pairs T := by
    intro h
    exact lt_irrefl 1 (mem_filter.mp h).2.2.2.1
  rw [tags, sum_insert hnot, show wt (1, 1) = 1 by norm_num [wt]]
  linarith [pairs_bounded ht hl]

private theorem short_interval (S : Finset ℕ) (a α : ℝ) (ha : 0 < a) (hα : 1 ≤ α * a)
    (hs : ∀ p ∈ S, p.Prime ∧ a ≤ Real.log p ∧ Real.log p ≤ (1 + α) * a) :
    (∑ p ∈ S, 1 / (p : ℝ)) ≤ 6 * α := by
  apply le_of_mul_le_mul_right _ ha
  calc
    _ ≤ ∑ p ∈ S, Real.log p / (p : ℝ) := by
      rw [sum_mul]
      refine sum_le_sum fun p hp => ?_
      rw [div_mul_eq_mul_div, one_mul]
      exact div_le_div_of_nonneg_right (hs p hp).2.1 (Nat.cast_nonneg _)
    _ ≤ 3 * (1 + (1 + α) * a - a) := er4_log_sum S a _ (by linarith) hs
    _ ≤ _ := by linarith

private theorem extras_weight {T : ℕ} (ht : 0 < (T : ℝ)) (hl : 1 ≤ Real.log T)
    (α : ℝ) (hbig : 2 ≤ α * Real.log T) :
    (∑ p ∈ extras T α, 1 / (p : ℝ)) ≤ 12 * α := by
  let P := fun p : ℕ => T < p ∧ (p : ℝ) ≤ (T : ℝ) ^ (1 + α)
  have h1 : (∑ p ∈ (extras T α).filter P, 1 / (p : ℝ)) ≤ 6 * α := by
    refine short_interval _ (Real.log T) α (by linarith) (by linarith) ?_
    intro p hp
    obtain ⟨hm, hlo, hup⟩ := mem_filter.mp hp
    have hpr := (mem_filter.mp hm).2.1
    have hp' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    refine ⟨hpr, Real.log_le_log ht (by exact_mod_cast hlo.le), ?_⟩
    simpa only [Real.log_rpow ht] using Real.log_le_log hp' hup
  have h2 : (∑ p ∈ (extras T α).filter (fun p => ¬ P p), 1 / (p : ℝ)) ≤ 6 * α := by
    refine short_interval _ (Real.log T / 2) α (by linarith) (by linarith) ?_
    intro p hp
    obtain ⟨hm, hnot⟩ := mem_filter.mp hp
    obtain ⟨hpr, hor⟩ := (mem_filter.mp hm).2
    obtain ⟨hlo, hup⟩ := hor.resolve_left hnot
    have hp' : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlow := Real.log_le_log ht (show (T : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hlo.le)
    have hupp := Real.log_le_log (pow_pos hp' 2) hup
    rw [Real.log_pow] at hlow hupp
    rw [Real.log_rpow ht] at hupp
    norm_num at hlow hupp
    exact ⟨hpr, by linarith, by linarith⟩
  rw [← sum_filter_add_sum_filter_not (extras T α) P]
  linarith

private theorem events_weight (T : ℕ) (α : ℝ) :
    (∑ z ∈ events T α, wt z.1 / (z.2 : ℝ)) =
      (∑ x ∈ band T α, wt x) +
        (∑ x ∈ tags T, wt x) * (∑ p ∈ extras T α, 1 / (p : ℝ)) := by
  have hd : Disjoint (band T α ×ˢ ({1} : Finset ℕ)) (tags T ×ˢ extras T α) := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    have h1 := mem_singleton.mp (mem_product.mp hz).2
    have h2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp hz').2).1).1
    omega
  rw [events, sum_union hd, sum_product, sum_product, sum_mul_sum]
  simp [div_eq_mul_inv]

theorem events_small (d : ℝ) (hd : 0 < d) :
    ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ∀ᶠ T : ℕ in atTop, (∑ z ∈ events T α, wt z.1 / (z.2 : ℝ)) ≤ d := by
  let δ := min (1 / 2 : ℝ) (d / 1488)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδd : δ ≤ d / 1488 := min_le_right _ _
  have hα : 0 < δ * δ := mul_pos hδ hδ
  have hαδ : δ * δ ≤ δ := mul_le_of_le_one_right hδ.le hδ1.le
  refine ⟨δ * δ, hα, hαδ.trans_lt hδ1, ?_⟩
  have hlog : Tendsto (fun T : ℕ => Real.log T) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlog.eventually (eventually_ge_atTop 1),
    hlog.eventually (eventually_ge_atTop (2 / (δ * δ)))] with T hT hl hlarge
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hbig : 2 ≤ δ * δ * Real.log T := by
    rw [mul_comm]
    exact (div_le_iff₀ hα).mp hlarge
  have hfirst : 1 ≤ δ * Real.log T := by
    linarith [mul_le_mul_of_nonneg_right hαδ (show 0 ≤ Real.log T by linarith)]
  have hband : (∑ x ∈ band T (δ * δ), wt x) ≤ 180 * δ :=
    pairs_thin ht hl δ hδ hfirst (by linarith)
  have hprod := mul_le_mul (tags_weight ht hl) (extras_weight ht hl (δ * δ) hbig)
    (sum_nonneg fun _ _ => by positivity) (by norm_num)
  rw [events_weight]
  linarith

end ER4
