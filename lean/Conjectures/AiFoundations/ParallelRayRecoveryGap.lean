import Mathlib

theorem Conjectures.AiFoundations.ParallelRayRecoveryGap : (by
  classical
  exact ∀ (δ L : ℝ), 0 ≤ δ → 0 ≤ L →
    let fit := fun (f : ℝ → ℝ → ℝ) =>
      ∀ t : ℝ, 0 ≤ t → |f t 1 - t| ≤ L*(1+δ*t) ∧ |f t (-1) + t| ≤ L*(1+δ*t)
    let pin := fun f : ℝ → ℝ → ℝ => |f 0 0-1| ≤ L ∧ |f 0 0+1| ≤ L
    let lip := fun f : ℝ → ℝ → ℝ => ∃ K : ℝ, 0 ≤ K ∧
      ∀ x y u v : ℝ, |f x u - f y v| ≤ K*(|x-y|+|u-v|)
    (∀ (f : ℝ → ℝ → ℝ), fit f → ∀ t : ℝ, 0 ≤ t →
      2*((1-δ*L)*t-L) ≤ f t 1 - f t (-1)) ∧
    (∀ H : Prop, ((∃ f, fit f ∧ (H → pin f) ∧
      Continuous (fun z : ℝ × ℝ => f z.1 z.2)) ↔ (H → 1 ≤ L)) ∧
      ((∃ f, fit f ∧ (H → pin f) ∧ lip f) ↔ (H → 1 ≤ L) ∧ 1 ≤ δ*L))) := by
  classical
  intro δ L hδ hL
  dsimp only
  have hgap : ∀ (f : ℝ → ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ t → |f t 1 - t| ≤ L * (1 + δ * t) ∧ |f t (-1) + t| ≤ L * (1 + δ * t)) →
      ∀ t : ℝ, 0 ≤ t → 2 * ((1 - δ * L) * t - L) ≤ f t 1 - f t (-1) := by
    intro f hfit t ht
    have h1 := (abs_le.mp (hfit t ht).1).1
    have h2 := (abs_le.mp (hfit t ht).2).2
    linarith
  refine ⟨hgap, fun H => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · rintro ⟨f, _, hpin, _⟩ hH
    have h1 := (abs_le.mp (hpin hH).1).1
    have h2 := (abs_le.mp (hpin hH).2).2
    linarith
  · intro hHL
    refine ⟨fun t u => t * u, ?_, ?_, continuous_fst.mul continuous_snd⟩
    · intro t ht
      have h0 : 0 ≤ L * (1 + δ * t) := by positivity
      exact ⟨by simp [h0], by simp [h0]⟩
    · intro hH
      have h1 := hHL hH
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  · rintro ⟨f, hfit, hpin, K, hK, hlip⟩
    refine ⟨fun hH => ?_, ?_⟩
    · have h1 := (abs_le.mp (hpin hH).1).1
      have h2 := (abs_le.mp (hpin hH).2).2
      linarith
    · by_contra hlt
      have hlt' : δ * L < 1 := lt_of_not_ge hlt
      have hd : 0 < 1 - δ * L := by linarith
      let t : ℝ := (K + L + 1) / (1 - δ * L)
      have ht : 0 ≤ t := div_nonneg (by linarith) hd.le
      have hlo := hgap f hfit t ht
      have hhi : f t 1 - f t (-1) ≤ K * (|t - t| + |1 - (-1)|) :=
        (le_abs_self _).trans (hlip t t 1 (-1))
      have h2K : f t 1 - f t (-1) ≤ 2 * K := by
        have : |t - t| + |1 - (-1)| = (2 : ℝ) := by norm_num
        rw [this] at hhi; linarith
      have hmul : (1 - δ * L) * t = K + L + 1 := mul_div_cancel₀ _ hd.ne'
      linarith
  · rintro ⟨hHL, hδL⟩
    refine ⟨fun _ _ => 0, ?_, ?_, 0, le_rfl, fun _ _ _ _ => by simp⟩
    · intro t ht
      have hle : t ≤ L * (1 + δ * t) := by nlinarith only [hL, ht, hδL]
      exact ⟨by simp [abs_of_nonneg ht, hle], by simp [abs_of_nonneg ht, hle]⟩
    · intro hH
      have h1 := hHL hH
      exact ⟨by norm_num; linarith, by norm_num; linarith⟩
