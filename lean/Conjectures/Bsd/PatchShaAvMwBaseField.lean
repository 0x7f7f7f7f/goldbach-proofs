import Mathlib
import Conjectures.Bsd.ClosurePatchShaFaithful

theorem Conjectures.Bsd.PatchShaAvMwBaseField : (Conjectures.Bsd.PatchShaFaithful.ShaAVMordellWeilTheorem → ∀ (k : Type) [Field k] [NumberField k] (A : Conjectures.Bsd.PatchShaFaithful.SAV.AbVar k), letI := A.pointAddCommGroup k; Module.Finite ℤ (A.Point k)) := by
  intro h k _ _ A
  exact h A k
