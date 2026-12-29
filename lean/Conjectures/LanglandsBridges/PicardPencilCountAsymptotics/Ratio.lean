import Conjectures.LanglandsBridges.PicardPencilCountAsymptotics.Defs

noncomputable section
namespace Pic
open Filter Topology

private theorem coef_pos {g : ℕ} (hg : 1 < g) (m : ℕ) : 0 < coef g m := by
  have h2 : (2:ℝ)^2 ≤ 2^g := pow_le_pow_right₀ (by norm_num) hg
  have h1 : |(-1:ℝ)^g| = 1 := by rw [abs_pow]; norm_num
  obtain ⟨hl, hu⟩ := abs_le.mp h1.le
  unfold coef
  apply div_pos _ (by positivity)
  split <;> linarith

private theorem quotient_eq (a b c d e : ℝ) (hc : c * (b / e) ≠ 0) :
    a / d / (c * (b / e)) - 1 = (a / d - c * (b / e)) / (c * (b / e)) := by
  rw [sub_div, div_self hc]

theorem ratio (p g : ℕ) (hg : 1 < g) {w : ℕ → ℝ}
    (h : tends (sumW w g) (fun n => coef g n * fact p g) (deg p g)) :
    Tendsto (fun m : ℕ =>
      sumW w g m / (coef g m * (p.factorial:ℝ)^g * (m:ℝ)^(deg p g) /
        ((deg p g).factorial:ℝ))) atTop (𝓝 1) := by

  unfold tends at h
  have hf : 0 < fact p g := by unfold fact; positivity
  have ht (k : ℕ) : Tendsto (fun m : ℕ =>
      (sumW w g m / (m:ℝ)^(deg p g) - coef g m * fact p g) /
        (coef g k * fact p g) + 1) atTop (𝓝 1) := by
    simpa only [zero_div, zero_add] using (h.div_const (coef g k * fact p g)).add_const 1
  rw [tendsto_def]
  intro s hs
  refine mem_of_superset (inter_mem ((ht 0) hs) ((ht 1) hs)) ?_
  intro m hm
  obtain ⟨k, hk, hc⟩ : ∃ k : ℕ, (k = 0 ∨ k = 1) ∧ coef g m = coef g k := by
    by_cases hd : 3 ∣ m
    · exact ⟨0, Or.inl rfl, by simp [coef, hd]⟩
    · exact ⟨1, Or.inr rfl, by simp [coef, hd]⟩
  have hmem : (sumW w g m / (m:ℝ)^(deg p g) - coef g m * fact p g) /
      (coef g k * fact p g) + 1 ∈ s := by
    rcases hk with rfl | rfl
    · exact hm.1
    · exact hm.2
  rw [← hc, fact, ← quotient_eq _ _ _ _ _ (mul_pos (coef_pos hg m) hf).ne',
    sub_add_cancel] at hmem
  simp only [Set.mem_preimage]
  convert hmem using 1
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end Pic
