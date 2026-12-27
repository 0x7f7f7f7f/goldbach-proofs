import Mathlib
import Conjectures.Bsd.ClosureLowerWaveBV1

open Conjectures.Bsd
open Conjectures.Bsd.MegaC14C15
open scoped Quaternion

theorem Conjectures.Bsd.WavebMixBillOverClosure :
    (∀ (g : Conjectures.Bsd.SeedC03.Ground) (d e : Conjectures.Bsd.MegaC14C15.Bill), d.Over g → e.Over g → (d + e).Over g ∧ (d - e).Over g ∧ (-d).Over g ∧ (d ⊔ e).Over g ∧ (d ⊓ e).Over g ∧ (∀ t : ℝ, (t • d).Over g) ∧ (0 : Conjectures.Bsd.MegaC14C15.Bill).Over g) := by
  intro g d e hd he
  refine ⟨fun {q} u u' h => ?_, fun {q} u u' h => ?_,
    fun {q} u u' h => ?_, fun {q} u u' h => ?_,
    fun {q} u u' h => ?_, fun t {q} u u' h => ?_,
    fun {q} u u' h => rfl⟩
  · show d u + e u = d u' + e u'
    rw [hd h, he h]
  · show d u - e u = d u' - e u'
    rw [hd h, he h]
  · show -(d u) = -(d u')
    rw [hd h]
  · show d u ⊔ e u = d u' ⊔ e u'
    rw [hd h, he h]
  · show d u ⊓ e u = d u' ⊓ e u'
    rw [hd h, he h]
  · show t • d u = t • d u'
    rw [hd h]
