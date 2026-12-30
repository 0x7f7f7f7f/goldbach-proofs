import Mathlib

theorem Conjectures.LanglandsBridges.DanusLocalIwasawaSupport : (by
  classical
  exact
    ∀ (G : Type) [Group G] (P J H : Subgroup G),
      (∀ x ∈ H, ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val) →
      (∀ j ∈ J, ∀ x ∈ H, j*x*j⁻¹ ∈ H) →
      let S := {x : G | ∃ p : ↥P, ∃ j : ↥J, x = p.val * j.val}
      let D := {x : G | ∃ a : ↥J, ∃ h : ↥H, ∃ b : ↥J, x = a.val * h.val * b.val}
      (∀ g ∈ D, ∃ p : ↥P, p.val⁻¹ * g ∈ J) ∧
      (∀ g ∈ D, ∀ x : G, x * g ∈ S ↔ x ∈ S) ∧
      (∀ g ∈ D, ∀ j ∈ J, j * g⁻¹ ∈ S)) := by
  intro G _ P J H hI hN S D
  have hD : ∀ g ∈ D, ∃ h ∈ H, ∃ b ∈ J, g = h * b := by
    rintro g ⟨a, h, b, rfl⟩
    exact ⟨a.val * h.val * a.val⁻¹, hN _ a.2 _ h.2, a.val * b.val, J.mul_mem a.2 b.2, by group⟩
  have hDS : ∀ g ∈ D, g ∈ S := by
    intro g hg
    obtain ⟨h, hh, b, hb, rfl⟩ := hD g hg
    obtain ⟨p, j, rfl⟩ := hI h hh
    exact ⟨p, ⟨j.val * b, J.mul_mem j.2 hb⟩, by simp [mul_assoc]⟩
  have hDinv : ∀ g ∈ D, g⁻¹ ∈ D := by
    rintro g ⟨a, h, b, rfl⟩
    exact ⟨b⁻¹, h⁻¹, a⁻¹, by simp [mul_assoc]⟩
  have hmul : ∀ g ∈ D, ∀ x ∈ S, x * g ∈ S := by
    rintro g hg x ⟨p, j, rfl⟩
    obtain ⟨h, hh, b, hb, rfl⟩ := hD g hg
    obtain ⟨q, k, e⟩ := hI _ (hN _ j.2 h hh)
    refine ⟨p * q, ⟨k.val * j.val * b, J.mul_mem (J.mul_mem k.2 j.2) hb⟩, ?_⟩
    calc p.val * j.val * (h * b) = p.val * (j.val * h * j.val⁻¹) * (j.val * b) := by group
      _ = _ := by rw [e]; simp [mul_assoc]
  refine ⟨fun g hg => ?_, fun g hg x => ⟨fun h => ?_, hmul g hg x⟩, fun g hg j hj => ?_⟩
  · obtain ⟨p, j, rfl⟩ := hDS g hg
    exact ⟨p, by simp⟩
  · simpa using hmul _ (hDinv g hg) _ h
  · exact hmul _ (hDinv g hg) j ⟨1, ⟨j, hj⟩, by simp⟩
