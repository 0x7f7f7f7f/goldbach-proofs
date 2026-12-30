import Mathlib

theorem Conjectures.LanglandsBridges.DanusPluckerPivotChart : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] (p : I → I → R) (a b : I),
      IsUnit (p a b) → (∀ i, p i i = 0) → (∀ i j, p i j = -p j i) →
      (∀ i j, p a b * p i j = p a i * p b j - p a j * p b i) →
      ∃! w : I → R × R, w a = (1,0) ∧ w b = (0,p a b) ∧
        ∀ i j, p i j = (w i).1 * (w j).2 - (w j).1 * (w i).2) := by
  intro R I _ p a b hu h0 hs hp
  obtain ⟨c, hc⟩ := hu.exists_left_inv
  have hab : c * p a b = 1 := hc
  refine ⟨fun i => (c * p i b, p a i), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [hab, h0]
  · simp [h0]
  · intro i j
    have h1 := hp i j
    have h2 := hs b j
    have h3 := hs b i
    change p i j = c * p i b * p a j - c * p j b * p a i
    rw [h2, h3] at h1
    linear_combination (-(p i j)) * hab + c * h1
  · rintro w ⟨ha, hb, hw⟩
    funext i
    have h1 := hw a i
    have h2 := hw i b
    rw [ha] at h1
    rw [hb] at h2
    apply Prod.ext
    · change (w i).1 = c * p i b
      simp only at h2
      linear_combination (-(w i).1) * hab - c * h2
    · change (w i).2 = p a i
      simp only at h1
      linear_combination -h1
