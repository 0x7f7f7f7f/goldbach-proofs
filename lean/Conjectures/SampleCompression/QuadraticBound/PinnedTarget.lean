import Conjectures.SampleCompression.QuadraticBound.Compactness

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

namespace SampleCompression.Pinned
open Classical

abbrev Cube (n : ℕ) := Fin n → Bool

def shattered {X : Type} (H : Set (X → Bool)) (S : Finset X) :=
  ∀ lab : X → Bool, ∃ h ∈ H, ∀ x ∈ S, h x = lab x
def vc {X : Type} (H : Set (X → Bool)) (d : ℕ) :=
  (∀ S, shattered H S → S.card ≤ d) ∧ ∃ S, shattered H S ∧ S.card = d

def tcs6541 : Prop := ∃ C ≥ 1, ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ), H.Nonempty → 1 ≤ d → vc H d →
  ∃ k b, k+b ≤ C*d ∧ ∃ (compress : Finset (X × Bool) → Finset (X × Bool) × Cube b)
    (decode : Finset (X × Bool) × Cube b → X → Bool), ∀ S,
    (∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2) → (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
      ∀ z ∈ S, decode (compress S) z.1 = z.2

def quadratic6541 : Prop := ∃ C ≥ 1, ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ), H.Nonempty → 1 ≤ d → vc H d →
  ∃ k b, k+b ≤ C*d^2 ∧ ∃ (compress : Finset (X × Bool) → Finset (X × Bool) × Cube b)
    (decode : Finset (X × Bool) × Cube b → X → Bool), ∀ S,
    (∃ h ∈ H, ∀ z ∈ S, h z.1 = z.2) → (compress S).1 ⊆ S ∧ (compress S).1.card ≤ k ∧
      ∀ z ∈ S, decode (compress S) z.1 = z.2

def goal (budget : ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ (X : Type) (H : Set (X → Bool)) (d : ℕ),
    H.Nonempty → 1 ≤ d → Compactness.VC H d →
      ∃ k b : ℕ, k + b ≤ budget C d ∧ Compactness.Compressible H k b

theorem exact_linear_type : tcs6541 = goal (fun C d => C*d) := rfl

theorem exact_quadratic_type : quadratic6541 = goal (fun C d => C*d^2) := rfl

theorem quadratic_if_linear (h : tcs6541) : quadratic6541 := by
  rw [exact_linear_type] at h
  rw [exact_quadratic_type]
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C, hc, ?_⟩
  intro X H d hh hd hv
  obtain ⟨k,b,hkb,scheme⟩ := h X H d hh hd hv
  have hs : d ≤ d^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right d hd
  exact ⟨k,b,hkb.trans (Nat.mul_le_mul_left C hs),scheme⟩

example : True := by
  fail_if_success have : tcs6541 = quadratic6541 := by rfl
  trivial

end SampleCompression.Pinned
