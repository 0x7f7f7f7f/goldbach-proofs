import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Submodule.Range

theorem Conjectures.LanglandsBridges.DanusOmittedVertexCycles : (by
  classical
  exact
    ∀ (k A B : Type) [Field k] [AddCommGroup A] [Module k A]
      [AddCommGroup B] [Module k B] (d : Module.End k A) (e : Module.End k B)
      (p : A →ₗ[k] B),
      d^2 = 0 → e^2 = 0 → Function.Surjective p → p.comp d = e.comp p →
      (∀ x, p x = 0 → d x = 0 → ∃ y, p y = 0 ∧ d y = x) →
      (∀ b, e b = 0 → ∃ a, d a = 0 ∧ p a = b) ∧
      ∀ a, d a = 0 → (p a ∈ LinearMap.range e ↔ a ∈ LinearMap.range d)) := by
  classical
  intro k A B _ _ _ _ _ d e p hd2 _he2 hsurj hcomm hacyc
  have hdd : ∀ a : A, d (d a) = 0 := by
    intro a
    have h := LinearMap.congr_fun hd2 a
    rw [sq] at h
    exact h
  have hpd : ∀ a : A, p (d a) = e (p a) := fun a => LinearMap.congr_fun hcomm a
  constructor
  · intro b hb
    obtain ⟨a0, ha0⟩ := hsurj b
    have hpda0 : p (d a0) = 0 := by rw [hpd a0, ha0, hb]
    obtain ⟨y, hpy, hdy⟩ := hacyc (d a0) hpda0 (hdd a0)
    refine ⟨a0 - y, ?_, ?_⟩
    · rw [map_sub, hdy, sub_self]
    · rw [map_sub, ha0, hpy, sub_zero]
  · intro a hda
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨a0, ha0⟩ := hsurj b
      have hpdiff : p (a - d a0) = 0 := by
        rw [map_sub, hpd a0, ha0, hb, sub_self]
      have hddiff : d (a - d a0) = 0 := by
        rw [map_sub, hda, hdd a0, sub_zero]
      obtain ⟨y, _, hdy⟩ := hacyc (a - d a0) hpdiff hddiff
      refine ⟨a0 + y, ?_⟩
      rw [map_add, hdy, add_sub_cancel]
    · rintro ⟨x, rfl⟩
      exact ⟨p x, (hpd x).symm⟩
