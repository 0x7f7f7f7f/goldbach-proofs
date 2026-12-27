import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillPointwiseOps :
    (∀ (d e : Conjectures.Bsd.MegaC14C15.Bill) {r : Conjectures.Bsd.SeedC03.RP} (v : Conjectures.Bsd.SeedC03.Abs r), (0 : Conjectures.Bsd.MegaC14C15.Bill) v = 0 ∧ (d + e) v = d v + e v ∧ (d - e) v = d v - e v ∧ (d ⊔ e) v = d v ⊔ e v ∧ (d ⊓ e) v = d v ⊓ e v ∧ (-d) v = -(d v) ∧ (∀ t : ℝ, (t • d) v = t * d v) ∧ (∀ n : ℕ, (n • d) v = (n : ℝ) * d v) ∧ (∀ k : ℤ, (k • d) v = (k : ℝ) * d v) ∧ (d ≤ e ↔ ∀ {q : Conjectures.Bsd.SeedC03.RP} (u : Conjectures.Bsd.SeedC03.Abs q), d u ≤ e u)) := by
  intro d e r v
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun t => ?_, fun n => ?_,
    fun k => ?_, ⟨fun h {q} u => h u, fun h {q} u => h u⟩⟩
  · show t • d v = t * d v
    exact smul_eq_mul t (d v)
  · show n • d v = (n : ℝ) * d v
    simp
  · show k • d v = (k : ℝ) * d v
    simp
